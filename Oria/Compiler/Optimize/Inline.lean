module

public import Oria.IR.Program.Closed
import Oria.IR.Cont.Substitution
import Oria.Compiler.Optimize.Cont

namespace Oria.Optimize.Inline

open Oria.IR Oria.IR.Cont Oria.IR.Cont.Subst

/-- Bound duplication using the number of operations and control nodes. Lean's LCNF
inliner handles Lean declarations, whose scopes and exits differ from Cont's typed
telescopes and separate failure continuation. The splice below uses Cont substitution
and the shared scope kernel to preserve both kinds of binders. -/
private def opCost {Γ : List ObjTy} {g : Grade} {a : ObjTy} : Op Γ g a → Option Nat
  | .copy _ | .unary .. | .binary .. | .divRem .. => some 1
  | .construct (fields := fields) .. => some (1 + fields.length)
  | .memory (.scoreRead _) _ => some 2
  | .memory (.nbt (.inspectRef ..)) _ | .memory (.nbt (.inspectValue ..)) _ => some 3
  | .call .. | .execute .. | .checkpoint _ | .command _ | .memory .. => none

mutual
  private def cost {Γ : List ObjTy} {r : ObjTy} {js : List (List ObjTy)} :
      Comp Γ r js → Option Nat
    | .ret _ | .fail | .jump .. => some 0
    | .letOp op next => return (← opCost op) + (← cost next)
    | .invoke op next failed => return (← opCost op) + 1 + (← cost next) + (← cost failed)
    | .branch _ yes no | .letJoin yes no => return 1 + (← cost yes) + (← cost no)
    | .switch _ arms => return 1 + (← armCost arms)

  private def armCost {Γ : List ObjTy} {a r : ObjTy} {js : List (List ObjTy)} :
      Arms Γ a r js → Option Nat
    | .nil => some 0
    | .default body => cost body
    | .cons _ body rest => return 1 + (← cost body) + (← armCost rest)
end

private structure Candidate (sig : Signature) where
  body : Def sig
  cost : Nat

private abbrev Candidates := Lean.NameMap ((sig : Signature) × Candidate sig)

private def candidates (source : Oria.Program.ClosedProgram) : Candidates :=
  source.members.foldl (init := {}) fun candidates member => Id.run do
    let grade := member.signature.grade
    let readOnly : Grade := ⟨Req.none, Eff.memoryRead ||| Eff.scoreboardRead ||| Eff.failure⟩
    unless grade.Below readOnly && member.dependencies.functions.isEmpty do
      return candidates
    let some cost := cost member.body.computation | return candidates
    -- Scalar NBT reads can expand into native macro helpers. Give read-only bodies
    -- a tighter limit than arithmetic and comparisons alone.
    unless cost ≤ (if grade.Below .failure then 24 else 12) do return candidates
    return candidates.insert member.source ⟨member.signature, ⟨member.body, cost + 1⟩⟩

/-- The original definitions are used throughout the pass. A separate budget for
each caller bounds cumulative growth even when it has many eligible call sites. -/
private def choose {sig : Signature} (candidates : Candidates) (ref : DeclRef sig) :
    StateM Nat (Option (Def sig)) := do
  let .named name := ref.key
  let some ⟨declared, candidate⟩ := candidates.find? name | return none
  if same : declared = sig then
    let remaining ← get
    if candidate.cost ≤ remaining then
      set (remaining - candidate.cost)
      return some (same ▸ candidate.body)
  return none

private structure Exits (capture : List ObjTy) (a : ObjTy) (js : List (List ObjTy)) where
  normal : Scope.Var Unit js (a :: capture)
  failure : Option (Scope.Var Unit js capture) := none

private def Exits.weaken {capture : List ObjTy} {a : ObjTy} {js : List (List ObjTy)}
    (exits : Exits capture a js) (params : List ObjTy) : Exits capture a (params :: js) :=
  ⟨exits.normal.weaken params, exits.failure.map (·.weaken params)⟩

private abbrev Joins (capture : List ObjTy) (source target : List (List ObjTy)) :=
  Args (fun params => Scope.Var Unit target (params ++ capture)) source

mutual
  /-- Instantiate callee parameters with the already-evaluated operands. Callee joins
  carry the caller's captured atoms so every exit can reach its original continuation. -/
  private def splice {Γ Δ capture : List ObjTy} {a r : ObjTy} {js ks : List (List ObjTy)}
      (exits : Exits capture a ks) (locals : Subst Γ Δ) (captured : Args (Atom Δ) capture)
      (joins : Joins capture js ks) : Comp Γ a js → Comp Δ r ks
    | .ret value => .jump exits.normal (.cons (atom locals value) captured)
    | .fail => match exits.failure with
      | none => .fail
      | some target => .jump target captured
    | .jump target args =>
        let target := target.lookup (f := fun params => Scope.Var Unit ks (params ++ capture)) joins
        .jump target ((args.map (atom locals)).append captured)
    | .letOp (a := a) op next =>
        .letOp (op.map (atom locals))
          (splice exits (lift locals [a]) (captured.map (·.weaken a)) joins next)
    | .invoke (a := a) op next failed =>
        .invoke (op.map (atom locals))
          (splice exits (lift locals [a]) (captured.map (·.weaken a)) joins next)
          (splice exits locals captured joins failed)
    | .branch value yes no => .branch (atom locals value)
        (splice exits locals captured joins yes) (splice exits locals captured joins no)
    | .switch value arms =>
        .switch (atom locals value) (spliceArms exits locals captured joins arms)
    | .letJoin (params := params) body next =>
        let (paramsValues, captureValues) := (identity (params ++ capture)).split
        .letJoin (splice exits paramsValues captureValues joins body)
          (splice (exits.weaken (params ++ capture)) locals captured
            (.cons .head (joins.map (·.weaken (params ++ capture)))) next)

  private def spliceArms {Γ Δ capture : List ObjTy} {t a r : ObjTy} {js ks : List (List ObjTy)}
      (exits : Exits capture a ks) (locals : Subst Γ Δ) (captured : Args (Atom Δ) capture)
      (joins : Joins capture js ks) : Arms Γ t a js → Arms Δ t r ks
    | .nil => .nil
    | .default body => .default (splice exits locals captured joins body)
    | .cons (fields := fields) ref body rest =>
        .cons ref (splice exits (lift locals fields) (captured.map (·.weakenMany fields)) joins body)
          (spliceArms exits locals captured joins rest)
end

private def attach {Γ : List ObjTy} {r : ObjTy} {js : List (List ObjTy)} {sig : Signature}
    (callee : Def sig) (args : Args (Atom Γ) sig.args) (next : Comp (sig.result :: Γ) r js)
    (failed : Option (Comp Γ r ((sig.result :: Γ) :: js)) := none) : Comp Γ r js :=
  .letJoin next (match failed with
    | none => splice ⟨.head, none⟩ args (identity Γ) .nil callee.computation
    | some failed => .letJoin failed
        (splice ⟨Scope.Var.head.weaken Γ, some .head⟩ args (identity Γ) .nil callee.computation))

mutual
  private def rewrite {Γ : List ObjTy} {r : ObjTy} {js ks : List (List ObjTy)}
      (candidates : Candidates) (ρ : Scope.Renaming Unit Unit js ks) :
      Comp Γ r js → StateM Nat (Comp Γ r ks)
    | .ret value => pure (.ret value)
    | .fail => pure .fail
    | .jump target args => pure (.jump (ρ target) args)
    | .letOp (.call ref args) next => do
        let callee ← choose candidates ref
        let next ← rewrite candidates ρ next
        match callee with
        | some callee => pure (attach callee args next)
        | none => pure (.letOp (.call ref args) next)
    | .letOp op next => .letOp op <$> rewrite candidates ρ next
    | .invoke (.call (sig := sig) ref args) next failed => do
        let callee ← choose candidates ref
        let next ← rewrite candidates ρ next
        match callee with
        | none => .invoke (.call ref args) next <$> rewrite candidates ρ failed
        | some callee =>
            let failed ← match failed with
              | .fail => pure none
              | failed => some <$> rewrite candidates (ρ.weaken (sig.result :: Γ)) failed
            pure (attach callee args next failed)
    | .invoke op next failed =>
        .invoke op <$> rewrite candidates ρ next <*> rewrite candidates ρ failed
    | .branch value yes no =>
        .branch value <$> rewrite candidates ρ yes <*> rewrite candidates ρ no
    | .switch value arms => .switch value <$> rewriteArms candidates ρ arms
    | .letJoin (params := params) body next =>
        .letJoin <$> rewrite candidates ρ body <*> rewrite candidates (ρ.lift params) next

  private def rewriteArms {Γ : List ObjTy} {a r : ObjTy} {js ks : List (List ObjTy)}
      (candidates : Candidates) (ρ : Scope.Renaming Unit Unit js ks) :
      Arms Γ a r js → StateM Nat (Arms Γ a r ks)
    | .nil => pure .nil
    | .default body => .default <$> rewrite candidates ρ body
    | .cons ref body rest => .cons ref <$> rewrite candidates ρ body <*> rewriteArms candidates ρ rest
end

/-- Inline bounded synchronous leaf computations before representation lowering.
The compiled program remains the source of declaration identities and provenance. -/
public def run (source : Oria.Program.ClosedProgram) :
    (position : Fin source.members.size) → Def source.members[position].signature :=
  let candidates := candidates source
  fun position =>
    let member := source.members[position]
    if member.dependencies.functions.any (fun dep =>
      let .named name := dep.ref.key
      (candidates.find? name).isSome) then
      let (body, remaining) := (rewrite candidates (.id Unit []) member.body.computation).run 64
      if remaining < 64 then Optimize.Cont.run (Def.build fun _ => body) else member.body
    else member.body

end Oria.Optimize.Inline

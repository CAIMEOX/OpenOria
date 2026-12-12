module

public import Oria.Verification.Datapack
public meta import Oria.Verification.Datapack
public meta import Oria.Meta.Datapack.Eval
public meta import Oria.Meta.McFunction
public meta import Lean.Elab.Tactic

namespace Oria.Verification.Datapack

open Lean Meta Elab Term Tactic
open Oria.Datapack

private meta def roleTerm : Registration → Expr
  | .entry p _ => mkApp (mkConst ``Role.entry) (toExpr p.render)
  | .task p _ _ => mkApp (mkConst ``Role.task) (toExpr p.render)
  | .hook .load .. => mkConst ``Role.onLoad
  | .hook .tick .. => mkConst ``Role.onTick

/-- Materialize the source WPs for a closed pack. The coverage proof checks the
finite role/name/grade inventory, including order and duplicate registrations.
An explicit `by ...` can supply a project-specific inventory equality proof. -/
syntax "entry_plan% " ident (" covering " term)? : term

elab_rules : term
| `(entry_plan% $pack:ident $[covering $cert]?) => do
  let name ← realizeGlobalConstNoOverloadWithInfo pack
  let info ← getConstInfo name
  unless info.levelParams.isEmpty && (← isDefEq info.type (mkConst ``Spec)) do
    throwErrorAt pack "expected a closed Datapack.Spec"
  let spec ← Oria.Datapack.Eval.spec (mkConst name)
  if let .error reason := spec.check then throwErrorAt pack "{reason}"
  let env ← getEnv
  let es ← spec.registrations.mapM fun reg => do
    let .named decl := reg.reference.ref.key
    let some entry := McFunctionRegistry.find? env decl
      | throwErrorAt pack "registered function {decl} has no mcfunction definition"
    unless entry.elaborated.isSome && entry.signature == reg.reference.sig do
      throwErrorAt pack "registered function {decl} has no definition with the requested signature"
    unless env.contains (decl ++ `defined) do
      throwErrorAt pack "the definition witness for {decl} is private; import all of its defining module in the verification module"
    mkAppM ``source #[roleTerm reg, mkConst entry.refName, mkConst (decl ++ `defined)]
  let entries ← exprToSyntax (← mkListLit (mkConst ``Source) es.toList)
  let proof ← match cert with
    | none => `(by first | rfl | native_decide)
    | some term => pure term
  elabTerm (← `((⟨$entries, $proof⟩ : Plan $pack))) (some (mkApp (mkConst ``Plan) (mkConst name)))

private meta def goalName (role : Expr) (index : Nat) : MetaM Name := do
  let role ← whnf role
  let label := match_expr role with
    | Role.entry p => "entry_" ++ (getStringValue? p).getD "path"
    | Role.task p => "task_" ++ (getStringValue? p).getD "path"
    | Role.onLoad => "load"
    | Role.onTick => "tick"
    | _ => "registration"
  return Name.mkSimple (label ++ "_" ++ toString index)

/-- Split all or a selected group of obligations into labeled source WPs. Indices
are zero-based positions in the selected sequence; aliases get independent goals. -/
elab "entry_cases" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOf ``Plan.Preserves || target.isAppOf ``Plan.PreservesWhere ||
      target.isAppOf ``Conditions do
    throwError "entry_cases expects datapack preservation obligations"
  let mut tail := goal
  let mut roots := #[]
  while true do
    let ty ← withTransparency .all <| whnf (← tail.getType)
    if ty.isConstOf ``True then break
    let_expr And first _ := ty | throwError "cannot reduce the registered source list{indentExpr ty}"
    let_expr Source.condition _ e model depth inv := first
      | throwError "expected the next source condition"
    let some src ← withTransparency .all <| whnfUntil e ``source
      | throwError "cannot open this registered source"
    let_expr source _ _ _ role ref _ _ linked := src | throwError "invalid source"
    let [root, rest] ← withTransparency .all <| tail.applyConst ``And.intro
      | throwError "cannot split the registered source list"
    let equation ← mkAppM ``source_condition #[role, ref, linked, model, depth, inv]
    let [body] ← withTransparency .all <| root.apply (← mkAppM ``Iff.mpr #[equation])
      | throwError "cannot open the source condition"
    body.setTag (← goalName role roots.size)
    roots := roots.push body
    tail := rest
  tail.assign (mkConst ``True.intro)
  replaceMainGoal roots.toList
  evalTactic (← `(tactic| all_goals try simp only [bodyWP_region, bodyWP_result]))

end Oria.Verification.Datapack

module

public import Oria.Verification
public meta import Lean.Elab.Tactic

namespace Oria.Verification

public section

/-- Apply the source bind rule and simplify the administrative grade around the
computation being verified. The remaining goal is the first computation's WP. -/
macro "prog_bind" : tactic => `(tactic|
  (try simp only [denote_castGrade, denote_cast, denote_weaken]
   apply bind_wp
   try simp only [denote_castGrade, denote_cast, denote_weaken]))

private meta def binderTerm : Lean.TSyntax ``Lean.binderIdent → Lean.MacroM Lean.Term
  | `(Lean.binderIdent| $id:ident) => pure id
  | _ => `(_)

/-- Enter a bind continuation and transport the listed observation facts into its
new lexical context. Each transported fact keeps its name. -/
syntax "prog_intro " Lean.binderIdent Lean.binderIdent Lean.binderIdent (" carrying " "[" ident,* "]")? : tactic

macro_rules
  | `(tactic| prog_intro $c $x $seen) => do
      let ct ← binderTerm c
      let xt ← binderTerm x
      let st ← binderTerm seen
      `(tactic| (intro $ct $xt _ $st; try simp only [denote_castGrade, denote_cast, denote_weaken]))
  | `(tactic| prog_intro $c $x $seen carrying [$fs:ident,*]) => do
      let ct ← binderTerm c
      let xt ← binderTerm x
      let st ← binderTerm seen
      let steps ← fs.getElems.mapM fun h => do
        let fact : Lean.Term := ⟨h.raw⟩
        `(tactic| replace $h := observe_extends scopeExtension $fact)
      `(tactic| (
        intro $ct $xt scopeExtension $st
        $steps:tactic*
        try simp only [denote_castGrade, denote_cast, denote_weaken]))

/-- Bind a pure staged expression whose observation is proved by the given term,
entering its continuation and transporting any listed observation facts. -/
syntax "prog_let " Lean.binderIdent Lean.binderIdent Lean.binderIdent " := " term (" carrying " "[" ident,* "]")? : tactic

macro_rules
  | `(tactic| prog_let $c $x $seen := $obs) => `(tactic|
      (prog_bind
       erw [denote_pure, ($obs), satisfies_value]
       prog_intro $c $x $seen))
  | `(tactic| prog_let $c $x $seen := $obs carrying [$fs:ident,*]) => `(tactic|
      (prog_bind
       erw [denote_pure, ($obs), satisfies_value]
       prog_intro $c $x $seen carrying [$fs,*]))

/-- Bind a native I32 division whose operand observations and quotient are known,
entering its continuation and transporting any listed observation facts. -/
syntax "prog_div " Lean.binderIdent Lean.binderIdent Lean.binderIdent " := " term ", " term ", " term (" carrying " "[" ident,* "]")? : tactic

macro_rules
  | `(tactic| prog_div $c $q $seen := $hx, $hy, $hq) => `(tactic|
      (prog_bind
       try dsimp only [HDiv.hDiv]
       erw [denote_div $hx $hy]
       rw [satisfies_division, ($hq)]
       prog_intro $c $q $seen))
  | `(tactic| prog_div $c $q $seen := $hx, $hy, $hq carrying [$fs:ident,*]) => `(tactic|
      (prog_bind
       try dsimp only [HDiv.hDiv]
       erw [denote_div $hx $hy]
       rw [satisfies_division, ($hq)]
       prog_intro $c $q $seen carrying [$fs,*]))

/-- Bind a native I32 remainder whose operand observations and remainder are known,
entering its continuation and transporting any listed observation facts. -/
syntax "prog_mod " Lean.binderIdent Lean.binderIdent Lean.binderIdent " := " term ", " term ", " term (" carrying " "[" ident,* "]")? : tactic

macro_rules
  | `(tactic| prog_mod $c $q $seen := $hx, $hy, $hq) => `(tactic|
      (prog_bind
       try dsimp only [HMod.hMod]
       erw [denote_mod $hx $hy]
       rw [satisfies_modulo, ($hq)]
       prog_intro $c $q $seen))
  | `(tactic| prog_mod $c $q $seen := $hx, $hy, $hq carrying [$fs:ident,*]) => `(tactic|
      (prog_bind
       try dsimp only [HMod.hMod]
       erw [denote_mod $hx $hy]
       rw [satisfies_modulo, ($hq)]
       prog_intro $c $q $seen carrying [$fs,*]))

/-- Step past a pure Unit statement, entering its continuation and transporting any
listed observation facts. -/
syntax "prog_skip " Lean.binderIdent (" carrying " "[" ident,* "]")? : tactic

macro_rules
  | `(tactic| prog_skip $c) => `(tactic|
      (try simp only [Bool.false_eq_true, ↓reduceIte]
       erw [denote_pure, observe_unit, satisfies_value]
       prog_intro $c _ _))
  | `(tactic| prog_skip $c carrying [$fs:ident,*]) => `(tactic|
      (try simp only [Bool.false_eq_true, ↓reduceIte]
       erw [denote_pure, observe_unit, satisfies_value]
       prog_intro $c _ _ carrying [$fs,*]))

end
end Oria.Verification

module

import Oria
import Oria.Datapack
import Oria.Verification.EntryPoints
import Oria.Verification.Score
meta import Oria
meta import Oria.Datapack
meta import Oria.Verification.Tactics

namespace Oria.Proofs.DatapackVerification

open Oria.Verification Oria.Verification.Datapack

private def count := Score.scalar "count" 1

@[mcfunction]
private def skip : Prog .pure Unit := Prog.pure Val.unit

@[mcfunction]
private def changeAndFail := (count.write 0 (I32.lit 1)).bind fun _ => (Prog.fail : Prog .failure Unit)

@[mcfunction]
private def pause := Task.yield

@[mcfunction]
private def anywhere {_r : Region} : Prog .pure Unit := Prog.pure Val.unit

private def pack := Oria.Datapack.build {ns := "proof"} do
  Oria.Datapack.score count
  Oria.Datapack.onLoad skip.ref
  Oria.Datapack.entry "change" changeAndFail.ref
  Oria.Datapack.entry "again" changeAndFail.ref
  Oria.Datapack.onTick skip.ref
  Oria.Datapack.task "pause" pause.ref
  Oria.Datapack.entry "region" anywhere.ref

private def plan := entry_plan% pack
private def safe (s : Store Unit) : Prop := s.score count 0 = 1
private def peer (s t : Store Unit) := t.score count 0 = s.score count 0
private def model := Store.model (atSuspension safe peer)

private theorem failed_state (ctx : Context (Store Unit)) (s : Store Unit) :
    Satisfies (denote model ctx changeAndFail) (boundary safe) s := by
  unfold changeAndFail
  prog_bind
  apply writeScore_wp (observe_i32 ctx 1)
  prog_intro k _ _
  rw [denote_fail, satisfies_failure]
  change (s.setScore count 0 1).score count 0 = 1
  simp

private theorem checked : plan.Preserves model safe := by
  entry_cases
  case load_0 => intros; simpa [skip, boundary, post]
  case entry_change_1 => exact fun s _ ctx _ => failed_state ctx s
  case entry_again_2 => exact fun s _ ctx _ => failed_state ctx s
  case tick_3 => intros; simpa [skip, boundary, post]
  case task_pause_4 =>
    intro s hs ctx _
    apply yield_wp
    · exact ⟨s, (Store.model_resume _ _ _ _).mpr ⟨hs, rfl⟩⟩
    · intro t move
      have eq := ((Store.model_resume _ _ _ _).mp move).2
      exact eq.trans hs
  case entry_region_5 => intros; simpa [anywhere, boundary, post]

example (xs : List Source) (registered : ∀ e ∈ xs, e ∈ plan.sources) (s : Store Unit) (hs : safe s) :
    sequence model 1024 xs safe s := plan.sequence_preserves checked xs registered s hs

-- Even an unconstrained postcondition cannot hide an invalid state at a park.
example (ctx : Context (Store Unit)) (s : Store Unit) (bad : ¬safe s) :
    ¬Satisfies (denote model ctx Task.yield) (boundary (fun _ => True)) s := by
  intro h
  exact bad ((suspension_conditions (I := safe) (R := peer) true (Store.model_resume _ true)
    (ctx := ctx) (Q := boundary (fun _ => True))).mp h).1

private def empty : Oria.Datapack.Spec := {settings.ns := "empty"}
private def noEntries := entry_plan% empty
example : noEntries.Preserves model safe := by entry_cases

private def missing := Oria.Datapack.build {ns := "missing"} do
  Oria.Datapack.entry (g := .pure) "unlinked" (.named `Unlinked.body)

/-- error: registered function Unlinked.body has no mcfunction definition -/
#guard_msgs(error, substring := true) in
#check entry_plan% missing

end Oria.Proofs.DatapackVerification

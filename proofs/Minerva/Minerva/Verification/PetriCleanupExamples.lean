import Minerva.Verification.PetriCleanup
import Mathlib.Tactic.FinCases

/-! Concrete rows for one outstanding output obligation, with nonzero scratch. -/

namespace Minerva.Verification.PetriCleanup.Examples

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet
open Minerva.Integration.PetriCleanup

private def row (a b c d e f g h i j k l : Std.U64) : Slice Std.U64 :=
  ⟨[a, b, c, d, e, f, g, h, i, j, k, l], by simp; scalar_tac⟩

private def layout : Fin 12 ≃ Place Unit where
  toFun p := match p.val with
    | 0 => .starting
    | 1 => .running
    | 2 => .cleaning
    | 3 => .retained
    | 4 => .completed
    | 5 => .live
    | 6 => .revoked
    | 7 => .unreaped
    | 8 => .reaped
    | 9 => .lost
    | 10 => .pending ()
    | _ => .settled ()
  invFun
    | .starting => 0
    | .running => 1
    | .cleaning => 2
    | .retained => 3
    | .completed => 4
    | .live => 5
    | .revoked => 6
    | .unreaped => 7
    | .reaped => 8
    | .lost => 9
    | .pending _ => 10
    | .settled _ => 11
  left_inv := by intro p; fin_cases p <;> rfl
  right_inv := by
    intro p
    cases p with
    | pending r | settled r => cases r; rfl
    | _ => rfl

private def scratch := row 99#u64 98#u64 97#u64 96#u64 95#u64 94#u64 93#u64 92#u64 91#u64 90#u64 89#u64 88#u64
private def revoked := row 1#u64 0#u64 0#u64 0#u64 0#u64 0#u64 1#u64 1#u64 0#u64 0#u64 0#u64 0#u64
private def pending := row 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 1#u64 0#u64 1#u64 0#u64 1#u64 0#u64
private def ready := row 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 1#u64 0#u64 1#u64 0#u64 0#u64 1#u64

private def releasePre := row 1#u64 0#u64 0#u64 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64
private def releasePost := row 0#u64 1#u64 0#u64 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64
private def signalRow := row 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 0#u64
private def completePre := row 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 0#u64 0#u64 1#u64 0#u64 0#u64 1#u64
private def completePost := row 0#u64 0#u64 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 1#u64 0#u64 0#u64 1#u64

private theorem release_rows (a b c d e f g h i j k l : Std.U64) :
    RowsAgree (row a b c d e f g h i j k l) releasePre releasePost scratch layout .release := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> intro p <;> change Fin 12 at p <;> fin_cases p <;> rfl

private theorem signal_rows (a b c d e f g h i j k l : Std.U64) :
    RowsAgree (row a b c d e f g h i j k l) signalRow signalRow scratch layout .signal := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> intro p <;> change Fin 12 at p <;> fin_cases p <;> rfl

private theorem complete_rows (a b c d e f g h i j k l : Std.U64) :
    RowsAgree (row a b c d e f g h i j k l) completePre completePost scratch layout .complete := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> intro p <;> change Fin 12 at p <;> fin_cases p <;> rfl

theorem generated_revoked_release_refused :
    firing.prepare revoked releasePre releasePost 0#u64 scratch = ok (.Err .Disabled, scratch) := by
  apply revoked_release_refused (release_rows _ _ _ _ _ _ _ _ _ _ _ _)
  · exact ⟨rfl, rfl, rfl, fun r => by cases r; rfl⟩
  · decide

theorem generated_reaped_signal_refused :
    firing.prepare pending signalRow signalRow 1#u64 scratch = ok (.Err .Disabled, scratch) :=
  consumed_signal_refused (signal_rows _ _ _ _ _ _ _ _ _ _ _ _) rfl

theorem generated_pending_output_refused :
    firing.prepare pending completePre completePost 1#u64 scratch = ok (.Err .Disabled, scratch) := by
  apply pending_completion_refused (complete_rows _ _ _ _ _ _ _ _ _ _ _ _)
    (r := ())
  · exact ⟨rfl, rfl, rfl, fun r => by cases r; rfl⟩
  · decide

theorem generated_complete_candidate :
    ∃ candidate, firing.prepare ready completePre completePost 1#u64 scratch =
      ok (.Ok (), candidate) ∧ Conserved (read layout candidate) ∧
      read layout candidate .completed = 1 ∧ read layout candidate .unreaped = 0 := by
  have conserved : Conserved (read layout ready) :=
    ⟨rfl, rfl, rfl, fun r => by cases r; rfl⟩
  have enabled : Enabled net (read layout ready) .complete :=
    (complete_enabled_iff _).mpr ⟨by decide, by decide, fun r => by cases r; decide⟩
  have rows : RowsAgree ready completePre completePost scratch layout .complete :=
    complete_rows _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨candidate, returned, conserved⟩ :=
    prepare_exists (remaining := 1#u64) rows conserved enabled (by decide)
  obtain ⟨_, _, admitted, equation⟩ := prepare_realizes rows returned
  refine ⟨candidate, returned, conserved, ?_, ?_⟩
  · exact (congrFun equation .completed).trans rfl
  · exact (congrFun equation .unreaped).trans rfl

end Minerva.Verification.PetriCleanup.Examples

/-- info: 'Minerva.Verification.PetriCleanup.Examples.generated_revoked_release_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.Examples.generated_revoked_release_refused

/-- info: 'Minerva.Verification.PetriCleanup.Examples.generated_reaped_signal_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.Examples.generated_reaped_signal_refused

/-- info: 'Minerva.Verification.PetriCleanup.Examples.generated_pending_output_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.Examples.generated_pending_output_refused

/-- info: 'Minerva.Verification.PetriCleanup.Examples.generated_complete_candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.Examples.generated_complete_candidate

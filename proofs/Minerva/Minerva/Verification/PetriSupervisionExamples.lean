import Minerva.Verification.PetriSupervision
import Mathlib.Tactic.FinCases

/-! One startup prerequisite and one cleanup obligation share a 17-coordinate owner. -/

namespace Minerva.Verification.PetriSupervision.Examples

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet
open Minerva.Integration.PetriSupervision

private def row (a b c d e f g h i j k l m n o p q : Std.U64) : Slice Std.U64 :=
  ⟨[a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q], by simp; scalar_tac⟩

private def layout : Fin 17 ≃ Place Unit Unit where
  toFun p := match p.val with
    | 0 => .inl (.pending ())
    | 1 => .inl (.ready ())
    | 2 => .inl .undecided
    | 3 => .inl .released
    | 4 => .inl .cancelled
    | 5 => .inr .starting
    | 6 => .inr .running
    | 7 => .inr .cleaning
    | 8 => .inr .retained
    | 9 => .inr .completed
    | 10 => .inr .live
    | 11 => .inr .revoked
    | 12 => .inr .unreaped
    | 13 => .inr .reaped
    | 14 => .inr .lost
    | 15 => .inr (.pending ())
    | _ => .inr (.settled ())
  invFun
    | .inl (.pending _) => 0
    | .inl (.ready _) => 1
    | .inl .undecided => 2
    | .inl .released => 3
    | .inl .cancelled => 4
    | .inr .starting => 5
    | .inr .running => 6
    | .inr .cleaning => 7
    | .inr .retained => 8
    | .inr .completed => 9
    | .inr .live => 10
    | .inr .revoked => 11
    | .inr .unreaped => 12
    | .inr .reaped => 13
    | .inr .lost => 14
    | .inr (.pending _) => 15
    | .inr (.settled _) => 16
  left_inv := by intro p; fin_cases p <;> rfl
  right_inv := by
    rintro (p | p)
    · cases p with
      | pending r | ready r => cases r; rfl
      | _ => rfl
    · cases p with
      | pending r | settled r => cases r; rfl
      | _ => rfl

private def scratch := row 99#u64 98#u64 97#u64 96#u64 95#u64 94#u64 93#u64 92#u64 91#u64 90#u64 89#u64 88#u64 87#u64 86#u64 85#u64 84#u64 83#u64
private def ready := row 0#u64 1#u64 1#u64 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 0#u64 1#u64 0#u64 1#u64 0#u64 0#u64 0#u64 0#u64
private def revoked := row 0#u64 1#u64 1#u64 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 0#u64 0#u64 1#u64 1#u64 0#u64 0#u64 0#u64 0#u64
private def cancelled := row 0#u64 1#u64 0#u64 0#u64 1#u64 0#u64 0#u64 1#u64 0#u64 0#u64 1#u64 0#u64 1#u64 0#u64 0#u64 1#u64 0#u64
private def missing := row 1#u64 0#u64 1#u64 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 0#u64 1#u64 0#u64 1#u64 0#u64 0#u64 0#u64 0#u64
private def releasePre := row 0#u64 1#u64 1#u64 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64
private def releasePost := row 0#u64 0#u64 0#u64 1#u64 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 1#u64 0#u64 0#u64 0#u64 0#u64 0#u64 0#u64

private theorem release_rows (a b c d e f g h i j k l m n o p q : Std.U64) :
    RowsAgree (row a b c d e f g h i j k l m n o p q) releasePre releasePost scratch layout (.inr .release) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> intro p <;> change Fin 17 at p <;> fin_cases p <;> rfl

theorem generated_revocation_overrides_ready :
    firing.prepare revoked releasePre releasePost 0#u64 scratch = ok (.Err .Disabled, scratch) := by
  apply revoked_release_refused (release_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  · exact ⟨⟨rfl, fun r => by cases r; rfl⟩, ⟨rfl, rfl, rfl, fun r => by cases r; rfl⟩⟩
  · decide

theorem generated_late_readiness_cannot_release :
    firing.prepare cancelled releasePre releasePost 1#u64 scratch = ok (.Err .Disabled, scratch) := by
  apply decided_release_refused (release_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  · exact ⟨⟨rfl, fun r => by cases r; rfl⟩, ⟨rfl, rfl, rfl, fun r => by cases r; rfl⟩⟩
  · decide

theorem generated_live_owner_needs_readiness :
    firing.prepare missing releasePre releasePost 1#u64 scratch = ok (.Err .Disabled, scratch) := by
  apply prepare_disabled (release_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  intro enabled
  have ready := ((release_enabled_iff _).mp enabled).2.1 ()
  contradiction

theorem generated_release_advances_both :
    ∃ candidate, firing.prepare ready releasePre releasePost 1#u64 scratch =
      ok (.Ok (), candidate) ∧ Conserved (read layout candidate) ∧
      admission (read layout candidate) .released = 1 ∧
      cleanup (read layout candidate) .running = 1 ∧
      admission (read layout candidate) .undecided = 0 ∧
      cleanup (read layout candidate) .starting = 0 := by
  have conserved : Conserved (read layout ready) :=
    ⟨⟨rfl, fun r => by cases r; rfl⟩, ⟨rfl, rfl, rfl, fun r => by cases r; rfl⟩⟩
  have enabled : Enabled net (read layout ready) (.inr .release) :=
    (release_enabled_iff _).mpr
      ⟨by decide, (fun r => by cases r; decide), by decide, by decide⟩
  have rows : RowsAgree ready releasePre releasePost scratch layout (.inr .release) :=
    release_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨candidate, returned, conserved⟩ :=
    prepare_exists (remaining := 1#u64) rows conserved enabled (by decide)
  obtain ⟨_, _, admitted, equation⟩ := prepare_realizes rows returned
  refine ⟨candidate, returned, conserved, ?_, ?_, ?_, ?_⟩
  · exact (congrFun equation (.inl .released)).trans rfl
  · exact (congrFun equation (.inr .running)).trans rfl
  · exact (congrFun equation (.inl .undecided)).trans rfl
  · exact (congrFun equation (.inr .starting)).trans rfl

end Minerva.Verification.PetriSupervision.Examples

/-- info: 'Minerva.Verification.PetriSupervision.Examples.generated_revocation_overrides_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriSupervision.Examples.generated_revocation_overrides_ready

/-- info: 'Minerva.Verification.PetriSupervision.Examples.generated_late_readiness_cannot_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriSupervision.Examples.generated_late_readiness_cannot_release

/-- info: 'Minerva.Verification.PetriSupervision.Examples.generated_live_owner_needs_readiness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriSupervision.Examples.generated_live_owner_needs_readiness

/-- info: 'Minerva.Verification.PetriSupervision.Examples.generated_release_advances_both' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriSupervision.Examples.generated_release_advances_both

/- Contracts for the extracted explorer over its enumerated relation.

   Complete runs supply closed tables, invariant coverage, and acceptance of
   every reachable state without an enumerated step. Violation and stuck traces
   supply enumerated paths to the reported refusal. Incomplete runs certify
   nothing. Callback totality, designation totality, equality soundness,
   translation adequacy, and the collection models remain premises.
   Intended-relation agreement is a separate adapter obligation. -/
import Kripke.Search

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva
open MinervaOrder.Spine

namespace Kripke

variable {M I F S A E V R : Type}
variable (MI : kripke.Model M S A E) (II : kripke.Invariant I S V) (model : M) (invariant : I)
variable (FI : kripke.Final F S R) (terminal : F)

theorem check_total (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) :
    ∃ o, kripke.search.check MI II FI model invariant terminal limits = ok o := by
  obtain ⟨o, ho, _⟩ := check MI II model invariant FI terminal T sound answers limits
  exact ⟨o, ho⟩

theorem complete_table (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (stats : kripke.Statistics)
    (h : kripke.search.check MI II FI model invariant terminal limits = ok (.Complete stats)) :
    ∃ nodes, ClosedTable MI model nodes ∧ AllHold II invariant nodes := by
  obtain ⟨o, ho, hp⟩ := check MI II model invariant FI terminal T sound answers limits
  rw [ho] at h
  cases Result.ok.inj h
  obtain ⟨nodes, closed, hold, _⟩ := hp
  exact ⟨nodes, closed, hold⟩

/-- The retained table covers enumerated reachability from every root. -/
theorem complete_sound (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (stats : kripke.Statistics)
    (h : kripke.search.check MI II FI model invariant terminal limits = ok (.Complete stats)) :
    ∀ s, Reachable MI model s → Holds II invariant s := by
  obtain ⟨nodes, closed, hold⟩ :=
    complete_table MI II model invariant FI terminal T sound answers limits stats h
  exact fun s hs => hold.stored II invariant (reachable_stored MI model closed.roots closed.rows s hs)

theorem violation_sound (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (v : V) (trace : kripke.Trace S A)
    (stats : kripke.Statistics)
    (h : kripke.search.check MI II FI model invariant terminal limits =
      ok (.Violation v trace stats)) :
    TraceSound MI II model invariant v trace := by
  obtain ⟨o, ho, hp⟩ := check MI II model invariant FI terminal T sound answers limits
  rw [ho] at h
  cases Result.ok.inj h
  exact hp

/-- Complete coverage places the invariant in each root's interior. -/
theorem complete_interior (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (stats : kripke.Statistics)
    (h : kripke.search.check MI II FI model invariant terminal limits = ok (.Complete stats)) :
    ∀ r, Root MI model r → (enumerated MI model).interior (Holds II invariant) r :=
  fun r hr _ hreach =>
    complete_sound MI II model invariant FI terminal T sound answers limits stats h _
      ⟨r, hr, hreach⟩

/-- Trace labels preserve the enumerated path to the refused state. -/
theorem violation_path (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (v : V) (trace : kripke.Trace S A)
    (stats : kripke.Statistics)
    (h : kripke.search.check MI II FI model invariant terminal limits =
      ok (.Violation v trace stats)) :
    Root MI model trace.initial ∧
      (enumerated MI model).Path (trace.steps.val.map (·.action)) trace.initial
        (lastState trace.initial trace.steps.val) ∧
      II.holds invariant (lastState trace.initial trace.steps.val) = ok (.Err v) :=
  let hs := violation_sound MI II model invariant FI terminal T sound answers limits v trace stats h
  ⟨hs.root, Follows.path _ _ _ hs.follows, hs.violates⟩

/-- A complete run accepts every reachable state without an enumerated step. -/
theorem complete_final (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (stats : kripke.Statistics)
    (h : kripke.search.check MI II FI model invariant terminal limits = ok (.Complete stats)) :
    ∀ s, Reachable MI model s → (enumerated MI model).Terminal s → Accepts FI terminal s := by
  obtain ⟨o, ho, hp⟩ := check MI II model invariant FI terminal T sound answers limits
  rw [ho] at h
  cases Result.ok.inj h
  obtain ⟨nodes, closed, _, settled⟩ := hp
  exact fun s hs => settled.stored MI FI model terminal
    (reachable_stored MI model closed.roots closed.rows s hs)

/-- Deadlock freedom at every root: "terminal implies accepted" holds in the
root's interior, over the enumerated system. -/
theorem complete_deadlock_free (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (stats : kripke.Statistics)
    (h : kripke.search.check MI II FI model invariant terminal limits = ok (.Complete stats)) :
    ∀ r, Root MI model r →
      (enumerated MI model).interior
        (fun s => (enumerated MI model).Terminal s → Accepts FI terminal s) r :=
  fun r hr _ hreach =>
    complete_final MI II model invariant FI terminal T sound answers limits stats h _
      ⟨r, hr, hreach⟩

theorem stuck_sound (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (r : R) (trace : kripke.Trace S A)
    (stats : kripke.Statistics)
    (h : kripke.search.check MI II FI model invariant terminal limits =
      ok (.Stuck r trace stats)) :
    StuckSound MI FI model terminal r trace := by
  obtain ⟨o, ho, hp⟩ := check MI II model invariant FI terminal T sound answers limits
  rw [ho] at h
  cases Result.ok.inj h
  exact hp

/-- A stuck trace is an enumerated path from a root to an exhausted row that the
designation refuses. -/
theorem stuck_path (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (r : R) (trace : kripke.Trace S A)
    (stats : kripke.Statistics)
    (h : kripke.search.check MI II FI model invariant terminal limits =
      ok (.Stuck r trace stats)) :
    Root MI model trace.initial ∧
      (enumerated MI model).Path (trace.steps.val.map (·.action)) trace.initial
        (lastState trace.initial trace.steps.val) ∧
      Exhausted MI model (lastState trace.initial trace.steps.val) ∧
      FI.accepts terminal (lastState trace.initial trace.steps.val) = ok (.Err r) :=
  let hs := stuck_sound MI II model invariant FI terminal T sound answers limits r trace stats h
  ⟨hs.root, Follows.path _ _ _ hs.follows, hs.exhausted, hs.refuses⟩

/-- The extraction root is the shipped search. -/
theorem root_eq (limits : kripke.Limits) :
    kripke.kripke_check_extraction_root MI II FI model invariant terminal limits =
      kripke.search.check MI II FI model invariant terminal limits := rfl

theorem root_complete_sound (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (stats : kripke.Statistics)
    (h : kripke.kripke_check_extraction_root MI II FI model invariant terminal limits =
      ok (.Complete stats)) :
    ∀ s, Reachable MI model s → Holds II invariant s :=
  complete_sound MI II model invariant FI terminal T sound answers limits stats h

theorem root_complete_table (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (stats : kripke.Statistics)
    (h : kripke.kripke_check_extraction_root MI II FI model invariant terminal limits =
      ok (.Complete stats)) :
    ∃ nodes, ClosedTable MI model nodes ∧ AllHold II invariant nodes :=
  complete_table MI II model invariant FI terminal T sound answers limits stats h

theorem root_violation_sound (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (v : V) (trace : kripke.Trace S A)
    (stats : kripke.Statistics)
    (h : kripke.kripke_check_extraction_root MI II FI model invariant terminal limits =
      ok (.Violation v trace stats)) :
    TraceSound MI II model invariant v trace :=
  violation_sound MI II model invariant FI terminal T sound answers limits v trace stats h

theorem root_complete_final (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (stats : kripke.Statistics)
    (h : kripke.kripke_check_extraction_root MI II FI model invariant terminal limits =
      ok (.Complete stats)) :
    ∀ s, Reachable MI model s → (enumerated MI model).Terminal s → Accepts FI terminal s :=
  complete_final MI II model invariant FI terminal T sound answers limits stats h

theorem root_complete_deadlock_free (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (stats : kripke.Statistics)
    (h : kripke.kripke_check_extraction_root MI II FI model invariant terminal limits =
      ok (.Complete stats)) :
    ∀ r, Root MI model r →
      (enumerated MI model).interior
        (fun s => (enumerated MI model).Terminal s → Accepts FI terminal s) r :=
  complete_deadlock_free MI II model invariant FI terminal T sound answers limits stats h

theorem root_stuck_sound (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (r : R) (trace : kripke.Trace S A)
    (stats : kripke.Statistics)
    (h : kripke.kripke_check_extraction_root MI II FI model invariant terminal limits =
      ok (.Stuck r trace stats)) :
    StuckSound MI FI model terminal r trace :=
  stuck_sound MI II model invariant FI terminal T sound answers limits r trace stats h

theorem root_stuck_path (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) (r : R) (trace : kripke.Trace S A)
    (stats : kripke.Statistics)
    (h : kripke.kripke_check_extraction_root MI II FI model invariant terminal limits =
      ok (.Stuck r trace stats)) :
    Root MI model trace.initial ∧
      (enumerated MI model).Path (trace.steps.val.map (·.action)) trace.initial
        (lastState trace.initial trace.steps.val) ∧
      Exhausted MI model (lastState trace.initial trace.steps.val) ∧
      FI.accepts terminal (lastState trace.initial trace.steps.val) = ok (.Err r) :=
  stuck_path MI II model invariant FI terminal T sound answers limits r trace stats h

end Kripke

/-- info: 'Kripke.check_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.check_total

/-- info: 'Kripke.complete_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.complete_sound

/-- info: 'Kripke.violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.violation_sound

/-- info: 'Kripke.complete_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.complete_interior

/-- info: 'Kripke.violation_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.violation_path

/-- info: 'Kripke.complete_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.complete_final

/-- info: 'Kripke.complete_deadlock_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.complete_deadlock_free

/-- info: 'Kripke.stuck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.stuck_sound

/-- info: 'Kripke.stuck_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.stuck_path

/-- info: 'Kripke.root_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.root_eq

/-- info: 'Kripke.root_complete_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.root_complete_sound

/-- info: 'Kripke.root_violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.root_violation_sound

/-- info: 'Kripke.complete_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.complete_table

/-- info: 'Kripke.root_complete_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.root_complete_table

/-- info: 'Kripke.root_complete_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.root_complete_final

/-- info: 'Kripke.root_complete_deadlock_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.root_complete_deadlock_free

/-- info: 'Kripke.root_stuck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.root_stuck_sound

/-- info: 'Kripke.root_stuck_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.root_stuck_path

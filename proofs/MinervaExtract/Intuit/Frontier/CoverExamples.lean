import Intuit.Frontier.RuntimeCover
import Mathlib.Tactic.IntervalCases

/-! Cover controls distinguish positive inclusion, source eligibility, and sealed values. -/

namespace Intuit.Frontier.CoverExamples

open Aeneas Aeneas.Std Result intuit Cover
open MinervaOrder.Intuitionistic.Finite CNF

private def rows (closed : Bool) : rows.Rows :=
  ⟨⟨[⟨2#usize, closed⟩, ⟨2#usize, false⟩, ⟨2#usize, false⟩, ⟨2#usize, false⟩], by scalar_tac⟩,
    ⟨[some 1#usize, some 2#usize], by scalar_tac⟩⟩

private def fork (closed : Bool) : presentation.Presentation :=
  ⟨⟨rows closed, ⟨4#usize,
    ⟨[true, true, true, false, false, true, false, false,
      false, false, true, false, false, false, false, true], by scalar_tac⟩⟩⟩,
    1#usize, ⟨[false, true, true, false], by scalar_tac⟩⟩

private theorem rows_valid (closed : Bool) : Intuit.Rows.Valid (rows closed) := by
  refine ⟨?_, rfl, ?_⟩
  · intro index inside
    change index < 4 at inside
    interval_cases index <;> cases closed <;> unfold Intuit.Rows.PrefixAt <;> decide
  · intro index inside
    change index < 2 at inside
    interval_cases index <;> simp [Intuit.Rows.TargetAt, rows]

theorem fork_valid (closed : Bool) : Presentation.Valid (fork closed) := by
  refine ⟨rows_valid closed, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · intro source target
    fin_cases source <;> fin_cases target <;> cases closed <;> decide
  · refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
    · intro source sourceInside
      change source < 4 at sourceInside
      constructor
      · interval_cases source <;> cases closed <;> decide
      · intro middle middleInside target targetInside
        change source < 4 at sourceInside
        change middle < 4 at middleInside
        change target < 4 at targetInside
        unfold Intuit.Frame.TransitiveAt
        interval_cases source <;> interval_cases middle <;> interval_cases target <;> cases closed <;> decide
    · intro source sourceInside target targetInside atom atomInside
      change source < 4 at sourceInside
      change target < 4 at targetInside
      change atom < 1 at atomInside
      unfold Intuit.Model.PersistentAt
      interval_cases source <;> interval_cases target <;> interval_cases atom <;> cases closed <;> decide

theorem one_representative_covers_three_pending_sources :
    check (fork false) ⟨0, by decide⟩ [⟨0, by decide⟩] = true ∧
      ∀ source : Fin 3, Encoding.Pending (fork false) ⟨0, by decide⟩
        ⟨source.val, by change source.val < 4; omega⟩ := by
  constructor
  · decide
  · intro source
    fin_cases source <;> unfold Encoding.Pending <;> decide

theorem reversed_inclusion_is_rejected :
    Covers (fork false) ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
      ¬Covers (fork false) ⟨1, by decide⟩ ⟨0, by decide⟩ ∧
      check (fork false) ⟨0, by decide⟩ [⟨1, by decide⟩] = false := by
  unfold Covers Encoding.Extends
  decide

theorem omitted_and_unreachable_representatives_are_rejected :
    check (fork false) ⟨0, by decide⟩ [] = false ∧
      check (fork false) ⟨0, by decide⟩ [⟨3, by decide⟩] = false := by decide

theorem exhausted_representatives_are_rejected :
    Covers (fork true) ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
      check (fork true) ⟨0, by decide⟩ [⟨0, by decide⟩] = false := by
  unfold Covers Encoding.Extends
  decide

theorem duplicate_representatives_preserve_coverage :
    check (fork false) ⟨0, by decide⟩ [⟨0, by decide⟩, ⟨0, by decide⟩] = true := by decide

private def emptyFork : presentation.Presentation :=
  { fork false with atoms := 0#usize, values := ⟨[], by simp⟩ }

theorem empty_vocabulary_still_requires_coverage :
    check emptyFork ⟨0, by decide⟩ [] = false ∧
      check emptyFork ⟨0, by decide⟩ [⟨1, by decide⟩] = true := by decide

private def bottom : formula.Formula := ⟨1#usize, ⟨[.Bottom], by scalar_tac⟩⟩

private def bottomSubject : Intuit.Query.Subject (Presentation.rawModel (fork false)) bottom 0#usize := by
  refine ⟨rfl, ?_, by decide, by decide⟩
  intro index
  fin_cases index
  trivial

theorem covered_bottom_is_universally_negated :
    (exploration (fork_valid false)).Forces ⟨0, by decide⟩ (Evaluation.rootFormula bottomSubject).neg := by
  have cover : Checked (fork false) ⟨0, by decide⟩ [⟨0, by decide⟩] :=
    (check_iff _ _ _).mp (by decide)
  apply (Cover.negation_iff (fork_valid false) bottomSubject cover).mpr
  constructor
  · intro representative _member
    apply (Encoding.pending_unsat_iff bottomSubject representative).mpr
    intro values _compatible
    rfl
  · intro source _sealed
    rfl

private def notAtom : formula.Formula :=
  ⟨1#usize, ⟨[.Atom 0#usize, .Bottom, .Imp 0#usize 1#usize], by scalar_tac⟩⟩

private def subject : Intuit.Query.Subject (Presentation.rawModel (fork false)) notAtom 0#usize := by
  refine ⟨rfl, ?_, by decide, by decide⟩
  change Intuit.Formula.Valid 1 notAtom.nodes
  intro index
  fin_cases index <;> simp [notAtom, Intuit.Formula.NodeValid]

theorem stronger_assumptions_can_hide_a_counterexample :
    Unsatisfiable (Encoding.pendingCNF subject ⟨1, by decide⟩) ∧
      ¬Unsatisfiable (Encoding.pendingCNF subject ⟨0, by decide⟩) := by
  constructor
  · rw [Encoding.pending_unsat_iff]
    intro values compatible
    have positive := compatible ⟨0, by decide⟩ rfl
    change (!values ⟨0, by decide⟩ || false) = false
    simp [positive]
  · rw [Encoding.pending_unsat_iff]
    intro absent
    have impossible := absent (fun _ => false) (by unfold Encoding.Extends; decide)
    change true = false at impossible
    cases impossible

theorem strict_replay_need_not_survive_more_assumptions :
    CNF.Rup.check [[.pos 0], [.neg 0]] (fun _ => none) [⟨[], [1, 2]⟩] = true ∧
      CNF.Rup.check [[.pos 0], [.neg 0]] (fun index => if index = 0 then some true else none)
        [⟨[], [1, 2]⟩] = false := by decide

private def sealed : presentation.Presentation :=
  ⟨⟨⟨⟨[⟨0#usize, true⟩], by scalar_tac⟩, ⟨[], by simp⟩⟩,
    ⟨1#usize, ⟨[true], by scalar_tac⟩⟩⟩, 1#usize, ⟨[false], by scalar_tac⟩⟩

private def sealedSubject : Intuit.Query.Subject (Presentation.rawModel sealed) notAtom 0#usize := by
  refine ⟨rfl, ?_, by decide, by decide⟩
  change Intuit.Formula.Valid 1 notAtom.nodes
  intro index
  fin_cases index <;> simp [notAtom, Intuit.Formula.NodeValid]

theorem empty_pending_cover_does_not_discharge_sealed_sources :
    check sealed ⟨0, by decide⟩ [] = true ∧ ¬Cover.Obligations sealedSubject [] := by
  refine ⟨by decide, ?_⟩
  intro obligations
  have impossible := obligations.2 ⟨0, by decide⟩ (by unfold Encoding.Sealed; decide)
  change true = false at impossible
  cases impossible

example (P _other : presentation.Presentation) (root _otherRoot : Encoding.World P)
    (representatives _otherRepresentatives : List (Encoding.World P))
    (_checked : Checked P root representatives) : True := by
  fail_if_success
    have wrong : Checked P _otherRoot representatives := _checked
  fail_if_success
    have wrong : Checked P root _otherRepresentatives := _checked
  fail_if_success
    have wrong := Checked.pending (P := _other) _checked
  trivial

end Intuit.Frontier.CoverExamples

/-- info: 'Intuit.Frontier.CoverExamples.fork_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CoverExamples.fork_valid

/-- info: 'Intuit.Frontier.CoverExamples.one_representative_covers_three_pending_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CoverExamples.one_representative_covers_three_pending_sources

/-- info: 'Intuit.Frontier.CoverExamples.reversed_inclusion_is_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CoverExamples.reversed_inclusion_is_rejected

/-- info: 'Intuit.Frontier.CoverExamples.omitted_and_unreachable_representatives_are_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CoverExamples.omitted_and_unreachable_representatives_are_rejected

/-- info: 'Intuit.Frontier.CoverExamples.exhausted_representatives_are_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CoverExamples.exhausted_representatives_are_rejected

/-- info: 'Intuit.Frontier.CoverExamples.duplicate_representatives_preserve_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CoverExamples.duplicate_representatives_preserve_coverage

/-- info: 'Intuit.Frontier.CoverExamples.empty_vocabulary_still_requires_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CoverExamples.empty_vocabulary_still_requires_coverage

/-- info: 'Intuit.Frontier.CoverExamples.covered_bottom_is_universally_negated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CoverExamples.covered_bottom_is_universally_negated

/-- info: 'Intuit.Frontier.CoverExamples.stronger_assumptions_can_hide_a_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CoverExamples.stronger_assumptions_can_hide_a_counterexample

/-- info: 'Intuit.Frontier.CoverExamples.strict_replay_need_not_survive_more_assumptions' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.CoverExamples.strict_replay_need_not_survive_more_assumptions

/-- info: 'Intuit.Frontier.CoverExamples.empty_pending_cover_does_not_discharge_sealed_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.CoverExamples.empty_pending_cover_does_not_discharge_sealed_sources

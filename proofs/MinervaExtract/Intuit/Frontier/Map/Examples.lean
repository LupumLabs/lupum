import Intuit.Frontier.Map.Public
import Mathlib.Tactic.IntervalCases

/-! Actual public acceptance and contract controls for a later representative. -/

namespace Intuit.Frontier.Map.Examples

open Aeneas Aeneas.Std Result intuit

private def branch : presentation.Presentation :=
  ⟨⟨⟨⟨[⟨2#usize, true⟩, ⟨2#usize, false⟩, ⟨2#usize, false⟩], by scalar_tac⟩,
      ⟨[some 1#usize, some 2#usize], by scalar_tac⟩⟩,
    ⟨3#usize, ⟨[true, true, true, false, true, false, false, false, true], by scalar_tac⟩⟩⟩,
    1#usize, ⟨[false, true, false], by scalar_tac⟩⟩

private theorem rows_valid : Intuit.Rows.Valid branch.reachability.rows := by
  refine ⟨?_, rfl, ?_⟩
  · intro index inside
    change index < 3 at inside
    interval_cases index <;> unfold Intuit.Rows.PrefixAt <;> decide
  · intro index inside
    change index < 2 at inside
    interval_cases index <;> unfold Intuit.Rows.TargetAt <;> decide

private theorem valid : Presentation.Valid branch := by
  refine ⟨rows_valid, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · intro source target
    fin_cases source <;> fin_cases target <;> decide
  · refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
    · intro source inside
      change source < 3 at inside
      constructor
      · interval_cases source <;> decide
      · intro middle middleInside target targetInside
        change middle < 3 at middleInside
        change target < 3 at targetInside
        unfold Intuit.Frame.TransitiveAt
        interval_cases source <;> interval_cases middle <;> interval_cases target <;> decide
    · intro source inside target targetInside atom atomInside
      change source < 3 at inside
      change target < 3 at targetInside
      change atom < 1 at atomInside
      unfold Intuit.Model.PersistentAt
      interval_cases source <;> interval_cases target <;> interval_cases atom <;> decide

private def mapping : Table := ⟨[none, some 2#usize, some 2#usize], by scalar_tac⟩
private def limits : error.Limits := ⟨3#usize, 1#usize, 0#usize, 9#usize, 5#usize⟩

private theorem admitted : Admitted branch ⟨0, by decide⟩ mapping := by
  refine ⟨rfl, ?_⟩
  intro source
  fin_cases source <;> simp [Entry, mapping, Encoding.Pending, Cover.Covers, Encoding.Extends,
    branch, Intuit.Frame.access, Intuit.Rows.header, Encoding.known, Intuit.Model.value]

private theorem ready : Ready branch 0#usize mapping limits :=
  ⟨⟨by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    admitted, by decide⟩

theorem later_representative_public_acceptance :
    ∃ cover, intuit_cover_extraction_root branch 0#usize mapping limits = ok (.Ok cover) ∧
      cover.observation = branch ∧ cover.world = 0#usize ∧ cover.mapping = mapping ∧
      cover.work.val = 5 ∧ Cover.Checked branch ⟨0, by decide⟩ (representatives branch mapping) := by
  obtain ⟨cover, returned⟩ := (public_accepts branch valid 0#usize mapping limits).mpr ready
  obtain ⟨observation, root, sameMap, _, charged⟩ := public_returned valid returned
  exact ⟨cover, returned, observation, root, sameMap, charged, checked admitted⟩

theorem one_short_cannot_publish :
    ¬∃ cover, intuit_cover_extraction_root branch 0#usize mapping { limits with work := 4#usize } =
      ok (.Ok cover) := by
  rw [public_accepts branch valid]
  rintro ⟨_, _, enough⟩
  have five : work branch 0 3 = 5 := by decide
  change work branch 0 3 ≤ 4 at enough
  omega

theorem identity_is_admitted :
    Admitted branch ⟨0, by decide⟩ ⟨[none, some 1#usize, some 2#usize], by scalar_tac⟩ := by
  refine ⟨rfl, ?_⟩
  intro source
  fin_cases source <;> simp [Entry, Encoding.Pending, Cover.Covers, Encoding.Extends,
    branch, Intuit.Frame.access, Intuit.Rows.header, Encoding.known, Intuit.Model.value]

theorem missing_and_reversed_maps_are_rejected :
    ¬Admitted branch ⟨0, by decide⟩ ⟨[none, none, some 2#usize], by scalar_tac⟩ ∧
    ¬Admitted branch ⟨0, by decide⟩ ⟨[none, some 1#usize, some 1#usize], by scalar_tac⟩ := by
  constructor
  · intro h
    have invalid := h.2 ⟨1, by decide⟩
    change ¬Encoding.Pending branch ⟨0, by decide⟩ ⟨1, by decide⟩ at invalid
    exact invalid (by unfold Encoding.Pending; decide)
  · intro h
    have invalid := h.2 ⟨2, by decide⟩
    obtain ⟨inside, _, _, _, subset⟩ := invalid
    exact Bool.false_ne_true (subset ⟨0, by decide⟩ rfl)

theorem cover_evidence_cannot_change_subject : True := by
  have certificate := admitted
  fail_if_success
    have : Admitted branch ⟨1, by decide⟩ mapping := certificate
  fail_if_success
    have : Admitted { branch with values := ⟨[false, false, true], by scalar_tac⟩ }
      ⟨0, by decide⟩ mapping := certificate
  fail_if_success
    have : Admitted branch ⟨0, by decide⟩ ⟨[none, some 1#usize, some 1#usize], by scalar_tac⟩ := certificate
  trivial

end Intuit.Frontier.Map.Examples

/-- info: 'Intuit.Frontier.Map.Examples.later_representative_public_acceptance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.Examples.later_representative_public_acceptance

/-- info: 'Intuit.Frontier.Map.Examples.one_short_cannot_publish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.Examples.one_short_cannot_publish

/-- info: 'Intuit.Frontier.Map.Examples.identity_is_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.Examples.identity_is_admitted

/-- info: 'Intuit.Frontier.Map.Examples.missing_and_reversed_maps_are_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.Examples.missing_and_reversed_maps_are_rejected

/-- info: 'Intuit.Frontier.Map.Examples.cover_evidence_cannot_change_subject' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.Examples.cover_evidence_cannot_change_subject

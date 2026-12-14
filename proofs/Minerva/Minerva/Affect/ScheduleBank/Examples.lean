import Minerva.Affect.ScheduleBank.Host

/-! Closed logical banks distinguish future support from current answers and coarse summaries. -/

namespace Minerva.Affect.ScheduleBank.Examples

open CategoryTheory MinervaOrder.FutureEvidence

private def late (horizon : Nat) : Bank Bool := [⟨horizon + 1, true⟩]

private def delayedInner : Bank Bool := [⟨8, true⟩]

private def delayedOuter : Bank (Bank Bool) := [⟨3, delayedInner⟩]

private def nonpureInner : Bank Bool := [⟨4, false⟩, ⟨8, true⟩]

private def nonpureOuter : Bank (Bank Bool) := [⟨3, nonpureInner⟩]

private def duplicateBank : Bank Bool := [⟨1, false⟩, ⟨1, true⟩, ⟨2, true⟩]

private def unsortedBank : Bank Bool := [⟨8, true⟩, ⟨4, false⟩]

private def falseBank : Bank Bool := [⟨6, false⟩]

private def emptyVector : Fin 0 → Bool := fun index => Fin.elim0 index

private def emptyVectorBank : Bank (Fin 0 → Bool) := [⟨5, emptyVector⟩]

private def leftHot : Fin 2 → Bool := fun index => decide (index.val = 0)

private def rightHot : Fin 2 → Bool := fun index => decide (index.val = 1)

private def correlated : Bank (Fin 2 → Bool) := [⟨4, leftHot⟩, ⟨8, rightHot⟩]

private abbrev Packet :=
  (descriptor : Nat) × (ordinal : Fin (descriptor + 2)) ×
    ((Fin (ordinal.val + 1) → Bool) × Bool)

private def packetZero : Packet := ⟨1, ⟨0, by decide⟩, (fun _ => false), true⟩

private def packetTwo : Packet :=
  ⟨1, ⟨2, by decide⟩, (fun index => decide (index.val = 0 ∨ index.val = 2)), false⟩

private def replacement : Packet :=
  ⟨1, ⟨2, by decide⟩, (fun index => decide (index.val = 1)), false⟩

private def packetBank : Bank Packet := [⟨1, packetZero⟩, ⟨2, packetTwo⟩]

private def replacementBank : Bank Packet := [⟨1, packetZero⟩, ⟨2, replacement⟩]

private theorem packet_distinct : packetZero ≠ packetTwo := by
  intro equal
  have ordinals := congrArg (fun packet : Packet => packet.2.1.val) equal
  cases ordinals

private theorem replacement_distinct : packetTwo ≠ replacement := by
  intro equal
  have coordinate := congrArg (fun packet : Packet => packet.2.2.1 ⟨0, by omega⟩) equal
  cases coordinate

/-- A query horizon can miss a retained occurrence available immediately afterward. -/
theorem arbitrary_horizon_does_not_bound_future (horizon : Nat) :
    Bank.query (late horizon) horizon = [] ∧
    Bank.query (late horizon) (horizon + 1) = [true] ∧
    Bank.observe id (late horizon) = true ∧
    (∃ endpoint, horizon ≤ endpoint ∧ true ∈ Bank.query (late horizon) endpoint) ∧
    ((late horizon).behavior horizon).app (𝟙 horizon) = ∅ ∧
    ((late horizon).behavior horizon).restrict (homOfLE (Nat.le_succ horizon)) =
      (late horizon).behavior (horizon + 1) ∧
    ∃ endpoint, ∃ arrow : horizon ⟶ endpoint,
      ∃ value ∈ ((late horizon).behavior horizon).app arrow, value = true := by
  classical
  refine ⟨?_, ?_, rfl, ⟨horizon + 1, by omega, ?_⟩, ?_, ?_, ?_⟩
  · simp [late, Bank.query]
  · simp [late, Bank.query]
  · simp [late, Bank.query]
  · rw [Bank.behavior_app]
    simp [late, Bank.query]
    rfl
  · exact Bank.behavior_restrict (late horizon) (homOfLE (Nat.le_succ horizon))
  · simpa using (Bank.observe_host_true (late horizon) id horizon).mp rfl

/-- Nested queries retain the selected inner bank and use both absolute release bounds. -/
theorem nested_join_respects_both_release_times :
    Bank.query delayedOuter 3 = [delayedInner] ∧
    Bank.query (Bank.flatten delayedOuter) 7 = [] ∧
    Bank.query (Bank.flatten delayedOuter) 8 = [true] ∧
    Bank.query (Bank.flatten nonpureOuter) 3 = [] ∧
    Bank.query (Bank.flatten nonpureOuter) 4 = [false] ∧
    Bank.query (Bank.flatten nonpureOuter) 8 = [false, true] ∧
    Bank.query (Bank.flatten nonpureOuter) 8 =
      (Bank.query nonpureOuter 8).flatMap (fun inner => Bank.query inner 8) ∧
    (Bank.flatten nonpureOuter).behavior 0 = (nonpureOuter.nestedBehavior 0).join ∧
    ((nonpureOuter.nestedBehavior 0).join).app (homOfLE (show 0 ≤ 8 by omega)) =
      ({false, true} : Finset Bool) := by
  classical
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Bank.query_flatten nonpureOuter 8,
    Bank.behavior_flatten nonpureOuter 0, ?_⟩
  rw [← Bank.behavior_flatten, Bank.behavior_app]
  rw [show Bank.query (Bank.flatten nonpureOuter) 8 = [false, true] from rfl]
  ext value
  simp

/-- Occurrence order and duplicates remain visible before taking idempotent support. -/
theorem duplicates_and_order_survive_query :
    Bank.query duplicateBank 1 = [false, true] ∧
    Bank.query duplicateBank 2 = [false, true, true] ∧
    Bank.query (Bank.map Bool.not duplicateBank) 2 = [true, false, false] ∧
    (Bank.query duplicateBank 2).length = 3 ∧
    (duplicateBank.behavior 0).app (homOfLE (show 0 ≤ 2 by omega)) =
      ({false, true} : Finset Bool) ∧
    ((duplicateBank.behavior 0).app (homOfLE (show 0 ≤ 2 by omega))).card = 2 ∧
    Bank.query unsortedBank 4 = [false] ∧ Bank.query unsortedBank 8 = [true, false] := by
  classical
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Bank.behavior_app, show Bank.query duplicateBank 2 = [false, true, true] from rfl]
    ext value
    simp
  · rw [Bank.behavior_app, show Bank.query duplicateBank 2 = [false, true, true] from rfl]
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_idem]
    exact Finset.card_pair_eq_two_iff.mpr (by intro equal; cases equal)

/-- A false outcome and no outcome have different support despite equal truth observations. -/
theorem false_evidence_differs_from_no_evidence :
    Bank.query falseBank 6 = [false] ∧
    Bank.query ([] : Bank Bool) 6 = [] ∧
    Bank.observe id falseBank = false ∧
    Bank.observe id ([] : Bank Bool) = false ∧
    Bank.observe (fun _ => true) falseBank = true ∧
    (falseBank.behavior 0).app (homOfLE (show 0 ≤ 6 by omega)) = ({false} : Finset Bool) ∧
    (Bank.behavior ([] : Bank Bool) 0).app (homOfLE (show 0 ≤ 6 by omega)) = ∅ ∧
    ∀ endpoint, ∀ arrow : 0 ⟶ endpoint, (Bank.behavior ([] : Bank Bool) 0).app arrow = ∅ := by
  classical
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [Bank.behavior_app, show Bank.query falseBank 6 = [false] from rfl]
    ext value
    simp
  · rw [Bank.behavior_app]
    rfl
  · exact (Bank.observe_no_evidence ([] : Bank Bool) 0).mp rfl

/-- An empty vector is a retained value, distinct from an empty result bank. -/
theorem empty_vector_is_an_actual_outcome :
    Bank.query emptyVectorBank 5 = [emptyVector] ∧
    (Bank.query emptyVectorBank 5).length = 1 ∧
    Bank.query ([] : Bank (Fin 0 → Bool)) 5 = [] ∧
    Bank.observe (fun _ => true) emptyVectorBank = true ∧
    Bank.observe (fun _ => true) ([] : Bank (Fin 0 → Bool)) = false ∧
    ((emptyVectorBank.behavior 0).app (homOfLE (show 0 ≤ 5 by omega))).card = 1 ∧
    ∀ vector : Fin 0 → Bool, vector = emptyVector := by
  classical
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Bank.behavior_app, show Bank.query emptyVectorBank 5 = [emptyVector] from rfl]
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
    exact Finset.card_singleton emptyVector
  · intro vector
    funext index
    exact Fin.elim0 index

/-- Separate coordinate summaries do not construct a correlated all-true outcome. -/
theorem coordinate_summaries_do_not_destroy_correlations :
    Bank.query correlated 8 = [leftHot, rightHot] ∧
    Bank.observe (fun vector => vector 0) correlated = true ∧
    Bank.observe (fun vector => vector 1) correlated = true ∧
    Bank.observe (fun vector => vector 0 && vector 1) correlated = false ∧
    (¬∃ endpoint, 0 ≤ endpoint ∧ ∃ vector ∈ Bank.query correlated endpoint,
      (vector 0 && vector 1) = true) ∧
    ¬∃ endpoint, ∃ arrow : 0 ⟶ endpoint,
      ∃ vector ∈ (correlated.behavior 0).app arrow, (vector 0 && vector 1) = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact (Bank.observe_false correlated (fun vector => vector 0 && vector 1) 0).mp rfl
  · exact (Bank.observe_host_false correlated (fun vector => vector 0 && vector 1) 0).mp rfl

/-- The actual ordinal, ordered child coordinates and independent data survive equal descriptors. -/
theorem actual_ordinals_retain_their_payload_widths :
    Bank.query packetBank 2 = [packetZero, packetTwo] ∧
    packetZero.1 = packetTwo.1 ∧
    packetZero.2.1.val + 1 = 1 ∧ packetTwo.2.1.val + 1 = 3 ∧
    packetTwo.2.2.1 0 = true ∧ packetTwo.2.2.1 1 = false ∧ packetTwo.2.2.1 2 = true ∧
    packetZero.2.2.2 = true ∧ packetTwo.2.2.2 = false ∧
    packetZero ≠ packetTwo ∧
    packetTwo ∈ (packetBank.behavior 0).app (homOfLE (show 0 ≤ 2 by omega)) := by
  classical
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, packet_distinct, ?_⟩
  apply (congrArg (fun support : Finset Packet => packetTwo ∈ support)
    (Bank.behavior_app packetBank (homOfLE (show 0 ≤ 2 by omega)))).mpr
  exact (@List.mem_toFinset Packet (fun a b => Classical.propDecidable (a = b)) _ _).mpr
    (show packetTwo ∈ Bank.query packetBank 2 from
      List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))

/-- A deliberately supplied replacement is valid but does not equal the retained original packet. -/
theorem whole_packet_association_is_not_shape_equality :
    Bank.query (Bank.map (fun packet : Packet => packet.1) packetBank) 2 = [1, 1] ∧
    Bank.query (Bank.map (fun packet : Packet => packet.2.1.val) packetBank) 2 = [0, 2] ∧
    (Bank.query packetBank 2)[1]? = some packetTwo ∧
    (Bank.query packetBank 2)[1]? ≠ some replacement ∧
    packetTwo.1 = replacement.1 ∧ packetTwo.2.1.val = replacement.2.1.val ∧
    Bank.query replacementBank 2 = [packetZero, replacement] ∧
    (Bank.map (fun packet : Packet => packet.2.1.val) packetBank).behavior 0 =
      (packetBank.behavior 0).map (Bank.valueMap (fun packet : Packet => packet.2.1.val)) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl,
    Bank.behavior_map (fun packet : Packet => packet.2.1.val) packetBank 0⟩
  intro equal
  exact replacement_distinct (Option.some.inj equal)

end Minerva.Affect.ScheduleBank.Examples

/-- info: 'Minerva.Affect.ScheduleBank.Examples.arbitrary_horizon_does_not_bound_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Examples.arbitrary_horizon_does_not_bound_future

/-- info: 'Minerva.Affect.ScheduleBank.Examples.nested_join_respects_both_release_times' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Examples.nested_join_respects_both_release_times

/-- info: 'Minerva.Affect.ScheduleBank.Examples.duplicates_and_order_survive_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Examples.duplicates_and_order_survive_query

/-- info: 'Minerva.Affect.ScheduleBank.Examples.false_evidence_differs_from_no_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Examples.false_evidence_differs_from_no_evidence

/-- info: 'Minerva.Affect.ScheduleBank.Examples.empty_vector_is_an_actual_outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Examples.empty_vector_is_an_actual_outcome

/-- info: 'Minerva.Affect.ScheduleBank.Examples.coordinate_summaries_do_not_destroy_correlations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Examples.coordinate_summaries_do_not_destroy_correlations

/-- info: 'Minerva.Affect.ScheduleBank.Examples.actual_ordinals_retain_their_payload_widths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Examples.actual_ordinals_retain_their_payload_widths

/-- info: 'Minerva.Affect.ScheduleBank.Examples.whole_packet_association_is_not_shape_equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Examples.whole_packet_association_is_not_shape_equality

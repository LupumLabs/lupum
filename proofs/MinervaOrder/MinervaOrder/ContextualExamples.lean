import MinervaOrder.ContextualProbes

namespace MinervaOrder.CommunicationHistory.Contextual.Examples

def shared : Fin 3 → Fin 1 := fun _ => 0

def pending : Context (Fin 0) (Fin 1) (Fin 1) := probe 0

def masked : Context (Fin 1) (Fin 1) (Fin 1) where
  outputSubject _ := 0
  inputSubject _ := 0

theorem pending_distinguishes :
    record shared pending [0, 1, 2] ≠ record shared pending [1, 0, 2] := by decide

theorem equal_heads_compress :
    IdleEquivalent shared [0, 1, 2] [0, 2, 1] := by
  apply (idle_iff_channels shared _ _ (by decide) (by decide) (by decide)).mpr
  funext name
  fin_cases name
  rfl

theorem context_partner_masks :
    record shared masked [0, 1, 2] = record shared masked [1, 0, 2] := by decide

theorem distinct_subjects_compress :
    IdleEquivalent (id : Fin 3 → Fin 3) [0, 1, 2] [2, 1, 0] := by
  exact distinct_channels_compress id Function.injective_id _ _ (by decide) (by decide) (by decide)

theorem duplicate_event_invalid :
    (assembly shared pending).replay [0, 0] (assembly shared pending).initial = none := by decide

theorem unmatched_input_is_not_seeded :
    (assembly shared pending).initialLedger = ∅ := by decide

theorem alias_query_changes_first_offer :
    channelHead (isolate (0 : Fin 3) 1) [0, 1, 2] 0 = some 0 ∧
      channelHead (isolate (0 : Fin 3) 1) [1, 0, 2] 0 = some 1 := by decide

theorem aliasing_distinguished_subjects_is_unlawful :
    ¬(NameConstraints.World.realized (id : Fin 3 → Fin 3)).Refines
      (NameConstraints.World.realized (isolate (0 : Fin 3) 1)) := by
  intro lawful
  exact lawful.2 (show (0 : Fin 3) ≠ 1 by decide) (by decide)

theorem empty_ledger_is_valid :
    wordDecoder (NameConstraints.World.discrete (Fin 3)) id 0 [] = some ∅ := by
  have response := (word_decoder_exact (NameConstraints.World.discrete (Fin 3))).1
    ([] : List (Fin 3)) (id : Fin 3 → Fin 3) 0 (discrete_realization id)
  exact response.trans (by decide)

theorem six_permutations_require_three_bits
    (summarize : List (Fin 3) → Fin (2 ^ 2))
    (decode : (subject : Fin 3 → Fin 3) → (name : Fin 3) → Fin (2 ^ 2) →
      Option (Ledger (assembly subject (probe name)))) :
    ¬ExactProbeDecoder (NameConstraints.World.discrete (Fin 3)) summarize decode := by
  intro faithful
  have impossible := summary_capacity summarize decode faithful [0, 1, 2] (by decide)
  norm_num [Nat.factorial] at impossible

end MinervaOrder.CommunicationHistory.Contextual.Examples

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.Examples.pending_distinguishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.Examples.pending_distinguishes

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.Examples.equal_heads_compress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.Examples.equal_heads_compress

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.Examples.context_partner_masks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.Examples.context_partner_masks

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.Examples.distinct_subjects_compress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.Examples.distinct_subjects_compress

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.Examples.duplicate_event_invalid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.Examples.duplicate_event_invalid

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.Examples.unmatched_input_is_not_seeded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.Examples.unmatched_input_is_not_seeded

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.Examples.alias_query_changes_first_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.Examples.alias_query_changes_first_offer

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.Examples.aliasing_distinguished_subjects_is_unlawful' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.Examples.aliasing_distinguished_subjects_is_unlawful

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.Examples.six_permutations_require_three_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.Examples.six_permutations_require_three_bits

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.Examples.empty_ledger_is_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.Examples.empty_ledger_is_valid

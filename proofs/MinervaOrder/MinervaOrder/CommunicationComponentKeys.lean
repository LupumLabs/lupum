import MinervaOrder.CommunicationComponents
import MinervaOrder.CommunicationPairLedger

/-!
# Exact single-channel component keys

The full ledger and missing-Pair lifetime orientations identify a component
within one fixed configuration. A semantic key does not realize a supplied
ledger or certify an arbitrary assignment of orientations.
-/

namespace MinervaOrder.CommunicationHistory.CompleteRun

variable {O I B Name : Type*}
variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I] [Fintype B]
variable {C : Configuration O I B Name}

omit [Fintype B] in
theorem component_rigid_comparison (anchor other : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (component : SameComponent anchor other) {first second : B}
    (rigid : C.RigidPair first second) :
    anchor.word.idxOf first < anchor.word.idxOf second ↔
      other.word.idxOf first < other.word.idxOf second := by
  have order := (anchor.component_invariants other channel component).1
  by_cases identical : first = second
  · simp [identical]
  have anchor_ne := CanonicalWords.idxOf_ne_of_ne (anchor.support first) (anchor.support second) identical
  have other_ne := CanonicalWords.idxOf_ne_of_ne (other.support first) (other.support second) identical
  constructor
  · intro before
    have := order first second (Or.inr ⟨before, Or.inl rigid⟩)
    omega
  · intro before
    by_contra reversed
    have reverse_rigid : C.RigidPair second first := by
      unfold Configuration.RigidPair at rigid ⊢
      tauto
    have := order second first (Or.inr ⟨by omega, Or.inl reverse_rigid⟩)
    omega

theorem component_lifetime_orientation (anchor other : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (component : SameComponent anchor other) (first second : O ⊕ I) :
    anchor.deathTime first ≤ (anchor.birthTime second : WithTop ℕ) ↔
      other.deathTime first ≤ (other.birthTime second : WithTop ℕ) := by
  cases died : C.endpointDeath first with
  | none => simp [deathTime, died]
  | some consumer =>
    cases born : C.endpointBirth second with
    | none => simp [deathTime, birthTime, died, born]
    | some birth =>
      by_cases identical : consumer = birth
      · simp [deathTime, birthTime, died, born, identical]
      have used := (C.endpointDeath_eq_some first consumer).mp died
      have communication : C.selected consumer ≠ none := by
        intro silent
        cases first <;> simp [Configuration.ConsumesEndpoint, silent] at used
      have non_neutral : ¬C.Neutral birth := fun neutral => neutral.2 second born
      have rigid : C.RigidPair birth consumer :=
        ⟨non_neutral, fun neutral => communication neutral.1,
          fun kinds => communication kinds.2.1, fun kinds => communication kinds.2.1⟩
      have compared := anchor.component_rigid_comparison other channel component rigid
      simpa [deathTime, birthTime, died, born, Nat.not_lt] using not_congr compared

def SameMissingOrientations (anchor other : CompleteRun C) : Prop :=
  ∀ o i, C.MissingPair anchor.ledger o i →
    (anchor.deathTime (.inl o) ≤ (anchor.birthTime (.inr i) : WithTop ℕ) ↔
      other.deathTime (.inl o) ≤ (other.birthTime (.inr i) : WithTop ℕ))

theorem component_missing_orientations (anchor other : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (component : SameComponent anchor other) : SameMissingOrientations anchor other :=
  fun o i _ => anchor.component_lifetime_orientation other channel component (.inl o) (.inr i)

private theorem cross_orientations (anchor other : CompleteRun C)
    (same : anchor.ledger = other.ledger) (keys : SameMissingOrientations anchor other)
    (o : O) (i : I) (channel : C.outputSubject o = C.inputSubject i) :
    (anchor.deathTime (.inl o) ≤ (anchor.birthTime (.inr i) : WithTop ℕ) ↔
      other.deathTime (.inl o) ≤ (other.birthTime (.inr i) : WithTop ℕ)) ∧
    (anchor.deathTime (.inr i) ≤ (anchor.birthTime (.inl o) : WithTop ℕ) ↔
      other.deathTime (.inr i) ≤ (other.birthTime (.inl o) : WithTop ℕ)) := by
  by_cases missing : C.MissingPair anchor.ledger o i
  · have other_missing : C.MissingPair other.ledger o i := same ▸ missing
    have left := (anchor.missingPair_iff_nonoverlap o i channel).mp missing
    have right := (other.missingPair_iff_nonoverlap o i channel).mp other_missing
    have exclusive_left := anchor.nonoverlap_exclusive o i
    have exclusive_right := other.nonoverlap_exclusive o i
    have forward := keys o i missing
    exact ⟨forward, by tauto⟩
  · have other_present : ¬C.MissingPair other.ledger o i := same ▸ missing
    rw [anchor.missingPair_iff_nonoverlap o i channel] at missing
    rw [other.missingPair_iff_nonoverlap o i channel] at other_present
    tauto

private theorem output_birth_order (run : CompleteRun C) {o : O} {i : I} {first second : B}
    (output_birth : C.outputBirth o = some first) (input_birth : C.inputBirth i = some second)
    (distinct : first ≠ second) (channel : C.outputSubject o = C.inputSubject i) :
    run.word.idxOf first < run.word.idxOf second ↔
      Fact.offer (.pair o i) (some second) ∈ run.ledger ∨
      run.deathTime (.inl o) ≤ (run.birthTime (.inr i) : WithTop ℕ) := by
  have births_o : run.birthTime (.inl o) = run.word.idxOf first + 1 := by
    simp [birthTime, Configuration.endpointBirth, output_birth]
  have births_i : run.birthTime (.inr i) = run.word.idxOf second + 1 := by
    simp [birthTime, Configuration.endpointBirth, input_birth]
  have unique := CanonicalWords.idxOf_ne_of_ne (run.support first) (run.support second) distinct
  have output_alive := run.birth_before_death (.inl o)
  have input_alive := run.birth_before_death (.inr i)
  constructor
  · intro before
    by_cases absent : run.deathTime (.inl o) ≤ (run.birthTime (.inr i) : WithTop ℕ)
    · exact Or.inr absent
    · left
      apply (run.pair_event_offer o i second).mpr
      refine ⟨channel, ?_, ?_⟩
      · rw [births_o, births_i, max_eq_right (by omega)]
      · rw [← births_i]
        exact lt_min (lt_of_not_ge absent) input_alive
  · rintro (offered | absent)
    · have born := (run.pair_event_offer o i second).mp offered |>.2.1
      rw [births_o, births_i] at born
      omega
    · have before := output_alive.trans_le absent
      rw [births_o, births_i] at before
      have before : run.word.idxOf first + 1 < run.word.idxOf second + 1 := by exact_mod_cast before
      omega

private theorem output_consumer_order (run : CompleteRun C) {o : O} {i : I} {first second : B}
    (output_death : C.endpointDeath (.inl o) = some first)
    (input_death : C.endpointDeath (.inr i) = some second)
    (distinct : first ≠ second) (channel : C.outputSubject o = C.inputSubject i) :
    run.word.idxOf first < run.word.idxOf second ↔
      Fact.lost (.pair o i) first ∈ run.ledger ∨
      run.deathTime (.inl o) ≤ (run.birthTime (.inr i) : WithTop ℕ) := by
  have deaths_o : run.deathTime (.inl o) = ((run.word.idxOf first + 1 : ℕ) : WithTop ℕ) := by
    simp [deathTime, output_death]
  have deaths_i : run.deathTime (.inr i) = ((run.word.idxOf second + 1 : ℕ) : WithTop ℕ) := by
    simp [deathTime, input_death]
  have unique := CanonicalWords.idxOf_ne_of_ne (run.support first) (run.support second) distinct
  have output_alive := run.birth_before_death (.inl o)
  have input_alive := run.birth_before_death (.inr i)
  have unconsumed : .pair o i ∉ C.consumed first := by
    intro consumed
    have used : C.ConsumesEndpoint first (.inr i) := by
      cases selected : C.selected first with
      | none => simp [Configuration.consumed, selected] at consumed
      | some pair =>
        have indices : o = pair.1 ∧ i = pair.2 := by
          simpa [Configuration.consumed, selected] using consumed
        simp [Configuration.ConsumesEndpoint, selected, indices.2]
    have death := (C.endpointDeath_eq_some (.inr i) first).mpr used
    exact distinct (Option.some.inj (death.symm.trans input_death))
  constructor
  · intro before
    by_cases absent : run.deathTime (.inl o) ≤ (run.birthTime (.inr i) : WithTop ℕ)
    · exact Or.inr absent
    · left
      apply (run.pair_loss o i first).mpr
      have output_born : run.birthTime (.inl o) ≤ run.word.idxOf first := by
        rw [deaths_o] at output_alive
        have : run.birthTime (.inl o) < run.word.idxOf first + 1 := by exact_mod_cast output_alive
        omega
      have input_born : run.birthTime (.inr i) ≤ run.word.idxOf first := by
        have alive := lt_of_not_ge absent
        rw [deaths_o] at alive
        have : run.birthTime (.inr i) < run.word.idxOf first + 1 := by exact_mod_cast alive
        omega
      refine ⟨channel, max_le output_born input_born, ?_, unconsumed⟩
      rw [deaths_o, deaths_i, min_eq_left (by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt before))]
  · rintro (lost | absent)
    · have died := (run.pair_loss o i first).mp lost |>.2.2.1
      have before := min_le_right (run.deathTime (.inl o)) (run.deathTime (.inr i))
      rw [died, deaths_i] at before
      have before : run.word.idxOf first + 1 ≤ run.word.idxOf second + 1 := by exact_mod_cast before
      omega
    · have before := absent.trans_lt input_alive
      rw [deaths_o, deaths_i] at before
      have before : run.word.idxOf first + 1 < run.word.idxOf second + 1 := by exact_mod_cast before
      omega

private theorem activation_consumer_comparison (anchor other : CompleteRun C)
    (same : anchor.ledger = other.ledger) (keys : SameMissingOrientations anchor other)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    {activation consumer : B} {endpoint : O ⊕ I} {o : O} {i : I}
    (born : C.endpointBirth endpoint = some activation) (selected : C.selected consumer = some (o, i)) :
    anchor.word.idxOf activation < anchor.word.idxOf consumer ↔
      other.word.idxOf activation < other.word.idxOf consumer := by
  cases endpoint with
  | inl output =>
    have died : C.endpointDeath (.inr i) = some consumer :=
      (C.endpointDeath_eq_some _ _).mpr (by simp [Configuration.ConsumesEndpoint, selected])
    have compared := (anchor.cross_orientations other same keys output i (channel output i)).2
    simpa [deathTime, birthTime, died, born, not_le] using not_congr compared
  | inr input =>
    have died : C.endpointDeath (.inl o) = some consumer :=
      (C.endpointDeath_eq_some _ _).mpr (by simp [Configuration.ConsumesEndpoint, selected])
    have compared := (anchor.cross_orientations other same keys o input (channel o input)).1
    simpa [deathTime, birthTime, died, born, not_le] using not_congr compared

omit [DecidableEq O] [DecidableEq I] [DecidableEq Name] [Fintype B] in
private theorem rigid_silent_births {first second : B}
    (silent_first : C.selected first = none) (silent_second : C.selected second = none)
    (rigid : C.RigidPair first second) :
    (∃ o i, C.outputBirth o = some first ∧ C.inputBirth i = some second) ∨
    (∃ o i, C.outputBirth o = some second ∧ C.inputBirth i = some first) := by
  have first_birth : ∃ e, C.endpointBirth e = some first := by
    by_contra absent
    exact rigid.1 ⟨silent_first, by simpa using absent⟩
  have second_birth : ∃ e, C.endpointBirth e = some second := by
    by_contra absent
    exact rigid.2.1 ⟨silent_second, by simpa using absent⟩
  obtain ⟨e, born_e⟩ := first_birth
  obtain ⟨f, born_f⟩ := second_birth
  by_contra absent
  have forward o i : ¬(C.outputBirth o = some first ∧ C.inputBirth i = some second) :=
    fun births => absent (Or.inl ⟨o, i, births⟩)
  have backward o i : ¬(C.outputBirth o = some second ∧ C.inputBirth i = some first) :=
    fun births => absent (Or.inr ⟨o, i, births⟩)
  cases e with
  | inl o =>
    cases f with
    | inl p =>
      exact rigid.2.2.1
        ⟨⟨silent_first, ⟨o, born_e⟩, fun i born => backward p i ⟨born_f, born⟩⟩,
          ⟨silent_second, ⟨p, born_f⟩, fun i born => forward o i ⟨born_e, born⟩⟩⟩
    | inr i => exact forward o i ⟨born_e, born_f⟩
  | inr i =>
    cases f with
    | inl o => exact backward o i ⟨born_f, born_e⟩
    | inr j =>
      exact rigid.2.2.2
        ⟨⟨silent_first, ⟨i, born_e⟩, fun o born => forward o j ⟨born, born_f⟩⟩,
          ⟨silent_second, ⟨j, born_f⟩, fun o born => backward o i ⟨born, born_e⟩⟩⟩

private theorem rigid_comparison_of_keys (anchor other : CompleteRun C)
    (same : anchor.ledger = other.ledger) (keys : SameMissingOrientations anchor other)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    {first second : B} (rigid : C.RigidPair first second) :
    anchor.word.idxOf first < anchor.word.idxOf second ↔
      other.word.idxOf first < other.word.idxOf second := by
  by_cases identical : first = second
  · simp [identical]
  have anchor_ne := CanonicalWords.idxOf_ne_of_ne (anchor.support first) (anchor.support second) identical
  have other_ne := CanonicalWords.idxOf_ne_of_ne (other.support first) (other.support second) identical
  cases first_selected : C.selected first with
  | none =>
    cases second_selected : C.selected second with
    | none =>
      rcases rigid_silent_births first_selected second_selected rigid with
        ⟨o, i, output, input⟩ | ⟨o, i, output, input⟩
      · rw [anchor.output_birth_order output input identical (channel o i),
          other.output_birth_order output input identical (channel o i), same,
          (anchor.cross_orientations other same keys o i (channel o i)).1]
      · have compared : anchor.word.idxOf second < anchor.word.idxOf first ↔
            other.word.idxOf second < other.word.idxOf first := by
          rw [anchor.output_birth_order output input (Ne.symm identical) (channel o i),
            other.output_birth_order output input (Ne.symm identical) (channel o i), same,
            (anchor.cross_orientations other same keys o i (channel o i)).1]
        omega
    | some pair =>
      have born : ∃ e, C.endpointBirth e = some first := by
        by_contra absent
        exact rigid.1 ⟨first_selected, by simpa using absent⟩
      obtain ⟨e, born⟩ := born
      exact anchor.activation_consumer_comparison other same keys channel born second_selected
  | some pair =>
    cases second_selected : C.selected second with
    | none =>
      have born : ∃ e, C.endpointBirth e = some second := by
        by_contra absent
        exact rigid.2.1 ⟨second_selected, by simpa using absent⟩
      obtain ⟨e, born⟩ := born
      have compared := anchor.activation_consumer_comparison other same keys channel born first_selected
      omega
    | some second_pair =>
      have output : C.endpointDeath (.inl pair.1) = some first :=
        (C.endpointDeath_eq_some _ _).mpr (by simp [Configuration.ConsumesEndpoint, first_selected])
      have input : C.endpointDeath (.inr second_pair.2) = some second :=
        (C.endpointDeath_eq_some _ _).mpr (by simp [Configuration.ConsumesEndpoint, second_selected])
      rw [anchor.output_consumer_order output input identical (channel pair.1 second_pair.2),
        other.output_consumer_order output input identical (channel pair.1 second_pair.2), same,
        (anchor.cross_orientations other same keys pair.1 second_pair.2 (channel pair.1 second_pair.2)).1]

theorem component_iff_missing_orientations (anchor other : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) (same : anchor.ledger = other.ledger) :
    SameComponent anchor other ↔ SameMissingOrientations anchor other := by
  constructor
  · exact anchor.component_missing_orientations other channel
  · intro keys
    apply (anchor.component_iff_respects other channel).mpr
    intro first second edge
    rcases edge with physical | ⟨before, rigid | head⟩
    · exact Nat.le_of_lt (other.before (.single physical))
    · exact Nat.le_of_lt ((anchor.rigid_comparison_of_keys other same keys channel rigid).mp before)
    · by_contra reversed
      have reversed := Nat.lt_of_not_ge reversed
      have other_head : C.SupportHead other.ledger first second := same ▸ head
      obtain ⟨consumer, rigid_before, rigid_after, before_consumer, after_consumer⟩ :=
        other.support_head_barrier other_head reversed channel
      have anchor_before := (anchor.rigid_comparison_of_keys other same keys channel rigid_before).mpr before_consumer
      have anchor_after := (anchor.rigid_comparison_of_keys other same keys channel rigid_after).mpr after_consumer
      omega

theorem component_iff_ledger_and_orientations (anchor other : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    SameComponent anchor other ↔ anchor.ledger = other.ledger ∧ SameMissingOrientations anchor other := by
  constructor
  · intro component
    exact ⟨(anchor.component_invariants other channel component).2,
      anchor.component_missing_orientations other channel component⟩
  · rintro ⟨same, keys⟩
    exact (anchor.component_iff_missing_orientations other channel same).mpr keys

end MinervaOrder.CommunicationHistory.CompleteRun

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_rigid_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_rigid_comparison
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_lifetime_orientation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_lifetime_orientation
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_missing_orientations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_missing_orientations

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_iff_missing_orientations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_iff_missing_orientations

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_iff_ledger_and_orientations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_iff_ledger_and_orientations

import MinervaOrder.CommunicationLedger

/-!
# Pair ledgers without lifetime separation

Pair availability is one interval even when Sites repeatedly lose support.
Missing Pairs retain one exclusive nonoverlap direction, including atomic
consume/birth equality.
-/

namespace MinervaOrder.CommunicationHistory

private theorem interval_offer_exact {start t : ℕ} {stop : WithTop ℕ} :
    ((start ≤ t + 1 ∧ ((t + 1 : ℕ) : WithTop ℕ) < stop) ∧
      ¬(start ≤ t ∧ (t : WithTop ℕ) < stop)) ↔
      start = t + 1 ∧ ((t + 1 : ℕ) : WithTop ℕ) < stop := by
  constructor
  · rintro ⟨⟨birth, death⟩, absent⟩
    have earlier : (t : WithTop ℕ) < stop := lt_trans (by exact_mod_cast Nat.lt_succ_self t) death
    have : ¬start ≤ t := fun h => absent ⟨h, earlier⟩
    exact ⟨by omega, death⟩
  · rintro ⟨rfl, death⟩
    exact ⟨⟨le_rfl, death⟩, fun h => (Nat.not_succ_le_self t) h.1⟩

private theorem interval_loss_exact {start t : ℕ} {stop : WithTop ℕ} :
    ((start ≤ t ∧ (t : WithTop ℕ) < stop) ∧
      ¬(start ≤ t + 1 ∧ ((t + 1 : ℕ) : WithTop ℕ) < stop)) ↔
      start ≤ t ∧ stop = ((t + 1 : ℕ) : WithTop ℕ) := by
  cases stop with
  | top =>
    constructor
    · rintro ⟨⟨birth, _⟩, absent⟩
      exact False.elim (absent ⟨by omega, WithTop.coe_lt_top (t + 1)⟩)
    · rintro ⟨_, impossible⟩
      exact False.elim (WithTop.top_ne_coe impossible)
  | coe stop =>
    change ((start ≤ t ∧ WithTop.some t < WithTop.some stop) ∧
      ¬(start ≤ t + 1 ∧ WithTop.some (t + 1) < WithTop.some stop)) ↔
      start ≤ t ∧ WithTop.some stop = WithTop.some (t + 1)
    simp only [WithTop.coe_lt_coe, WithTop.coe_eq_coe]
    omega

variable {O I B Name : Type*}
variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I] [Fintype B]

namespace Configuration

variable (C : Configuration O I B Name)

def MissingPair (ledger : Ledger C) (o : O) (i : I) : Prop :=
  ∀ stamp, Fact.offer (.pair o i) stamp ∉ ledger

instance (ledger : Ledger C) (o : O) (i : I) : Decidable (C.MissingPair ledger o i) :=
  inferInstanceAs (Decidable (∀ _ : Option B, _))

end Configuration

namespace CompleteRun
variable {C : Configuration O I B Name} (run : CompleteRun C)

theorem pair_seed_offer (o : O) (i : I) :
    .offer (.pair o i) none ∈ run.ledger ↔ C.outputSubject o = C.inputSubject i ∧
      max (run.birthTime (.inl o)) (run.birthTime (.inr i)) = 0 := by
  rw [run.ledger_seed_offer, C.mem_available]
  change C.pairAvailable (run.done 0) o i ↔ _
  rw [run.pair_available_iff]
  have output := run.birth_before_death (.inl o)
  have input := run.birth_before_death (.inr i)
  constructor
  · exact fun h => ⟨h.1, Nat.eq_zero_of_le_zero h.2.1⟩
  · rintro ⟨same, empty⟩
    have births := max_eq_iff.mp empty
    have both : run.birthTime (.inl o) = 0 ∧ run.birthTime (.inr i) = 0 := by omega
    exact ⟨same, by omega, lt_min (both.1 ▸ output) (both.2 ▸ input)⟩

theorem pair_event_offer (o : O) (i : I) (b : B) :
    .offer (.pair o i) (some b) ∈ run.ledger ↔ C.outputSubject o = C.inputSubject i ∧
      max (run.birthTime (.inl o)) (run.birthTime (.inr i)) = run.word.idxOf b + 1 ∧
      ((run.word.idxOf b + 1 : ℕ) : WithTop ℕ) <
        min (run.deathTime (.inl o)) (run.deathTime (.inr i)) := by
  rw [run.ledger_event_offer]
  simp only [C.mem_available, Configuration.Available, run.pair_available_iff]
  by_cases same : C.outputSubject o = C.inputSubject i
  · simp only [same, true_and]
    exact interval_offer_exact
  · simp [same]

theorem pair_loss (o : O) (i : I) (b : B) :
    .lost (.pair o i) b ∈ run.ledger ↔ C.outputSubject o = C.inputSubject i ∧
      max (run.birthTime (.inl o)) (run.birthTime (.inr i)) ≤ run.word.idxOf b ∧
      min (run.deathTime (.inl o)) (run.deathTime (.inr i)) =
        ((run.word.idxOf b + 1 : ℕ) : WithTop ℕ) ∧ .pair o i ∉ C.consumed b := by
  rw [run.ledger_loss]
  simp only [C.mem_available, Configuration.Available, run.pair_available_iff]
  by_cases same : C.outputSubject o = C.inputSubject i
  · simp only [same, true_and]
    rw [← and_assoc, interval_loss_exact, and_assoc]
  · simp [same]

theorem pair_offered_iff (o : O) (i : I) :
    (∃ stamp, .offer (.pair o i) stamp ∈ run.ledger) ↔
      C.outputSubject o = C.inputSubject i ∧
      ((max (run.birthTime (.inl o)) (run.birthTime (.inr i)) : ℕ) : WithTop ℕ) <
        min (run.deathTime (.inl o)) (run.deathTime (.inr i)) := by
  constructor
  · rintro ⟨stamp, offered⟩
    cases stamp with
    | none =>
      obtain ⟨same, births⟩ := (run.pair_seed_offer o i).mp offered
      have output := run.birth_before_death (.inl o)
      have input := run.birth_before_death (.inr i)
      have both : run.birthTime (.inl o) = 0 ∧ run.birthTime (.inr i) = 0 := by omega
      exact ⟨same, by simpa only [births] using lt_min (both.1 ▸ output) (both.2 ▸ input)⟩
    | some event =>
      obtain ⟨same, born, alive⟩ := (run.pair_event_offer o i event).mp offered
      exact ⟨same, by simpa only [born] using alive⟩
  · rintro ⟨same, overlap⟩
    by_cases seed : max (run.birthTime (.inl o)) (run.birthTime (.inr i)) = 0
    · exact ⟨none, (run.pair_seed_offer o i).mpr ⟨same, seed⟩⟩
    · obtain ⟨t, time⟩ := Nat.exists_eq_succ_of_ne_zero seed
      have bound : t < run.word.length := by
        have output := run.birthTime_le_length (.inl o)
        have input := run.birthTime_le_length (.inr i)
        omega
      let event := run.word[t]
      have at_event : run.word[t]? = some event := List.getElem?_eq_getElem bound
      have position := run.event_position at_event
      exact ⟨some event, (run.pair_event_offer o i event).mpr
        ⟨same, by omega, by simpa only [time, position] using overlap⟩⟩

theorem missingPair_iff_nonoverlap (o : O) (i : I)
    (same : C.outputSubject o = C.inputSubject i) :
    C.MissingPair run.ledger o i ↔
      run.deathTime (.inl o) ≤ (run.birthTime (.inr i) : WithTop ℕ) ∨
      run.deathTime (.inr i) ≤ (run.birthTime (.inl o) : WithTop ℕ) := by
  have output := run.birth_before_death (.inl o)
  have input := run.birth_before_death (.inr i)
  have offered := run.pair_offered_iff o i
  simp only [same, true_and] at offered
  simp only [Configuration.MissingPair, ← not_exists]
  rw [offered]
  have cast_max : ((max (run.birthTime (.inl o)) (run.birthTime (.inr i)) : ℕ) : WithTop ℕ) =
      max (run.birthTime (.inl o) : WithTop ℕ) (run.birthTime (.inr i) : WithTop ℕ) := by
    rcases le_total (run.birthTime (.inl o)) (run.birthTime (.inr i)) with before | after
    · rw [max_eq_right before, max_eq_right (by exact_mod_cast before)]
    · rw [max_eq_left after, max_eq_left (by exact_mod_cast after)]
  rw [cast_max, max_lt_iff, lt_min_iff, lt_min_iff]
  simp only [output, input, true_and, and_true, not_and_or, not_lt]
  exact or_comm

theorem nonoverlap_exclusive (o : O) (i : I) :
    ¬(run.deathTime (.inl o) ≤ (run.birthTime (.inr i) : WithTop ℕ) ∧
      run.deathTime (.inr i) ≤ (run.birthTime (.inl o) : WithTop ℕ)) := by
  rintro ⟨forward, backward⟩
  exact (not_lt_of_ge backward) ((run.birth_before_death (.inl o)).trans_le forward |>.trans
    (run.birth_before_death (.inr i)))

end CompleteRun
end MinervaOrder.CommunicationHistory

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.pair_seed_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.pair_seed_offer

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.pair_event_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.pair_event_offer

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.pair_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.pair_loss

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.pair_offered_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.pair_offered_iff

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.missingPair_iff_nonoverlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.missingPair_iff_nonoverlap

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.nonoverlap_exclusive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.nonoverlap_exclusive

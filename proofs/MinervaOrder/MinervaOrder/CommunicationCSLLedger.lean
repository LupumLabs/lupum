import MinervaOrder.CommunicationCSL
import MinervaOrder.CommunicationPairLedger

/-!
# Exact ledger formulas under separated lifetimes

Every supported opportunity has one nonempty availability interval. Its birth
adds its unique Offer; its finite death adds a Lost unless selected consumption
accounts for the disappearance. The formulas cover the complete accumulated set.
-/

namespace MinervaOrder.CommunicationHistory

private theorem interval_seed {start : ℕ} {stop : WithTop ℕ}
    (nonempty : (start : WithTop ℕ) < stop) :
    (start ≤ 0 ∧ (0 : WithTop ℕ) < stop) ↔ start = 0 := by
  constructor
  · exact fun h => Nat.eq_zero_of_le_zero h.1
  · rintro rfl
    exact ⟨le_rfl, nonempty⟩

private theorem interval_offer {start t : ℕ} {stop : WithTop ℕ}
    (nonempty : (start : WithTop ℕ) < stop) :
    ((start ≤ t + 1 ∧ ((t + 1 : ℕ) : WithTop ℕ) < stop) ∧
      ¬(start ≤ t ∧ (t : WithTop ℕ) < stop)) ↔ start = t + 1 := by
  constructor
  · rintro ⟨⟨birth, death⟩, absent⟩
    have earlier : (t : WithTop ℕ) < stop := lt_trans (by exact_mod_cast Nat.lt_succ_self t) death
    have : ¬start ≤ t := fun h => absent ⟨h, earlier⟩
    omega
  · rintro rfl
    exact ⟨⟨le_rfl, nonempty⟩, fun h => (Nat.not_succ_le_self t) h.1⟩

private theorem interval_loss {start t : ℕ} {stop : WithTop ℕ}
    (nonempty : (start : WithTop ℕ) < stop) :
    ((start ≤ t ∧ (t : WithTop ℕ) < stop) ∧
      ¬(start ≤ t + 1 ∧ ((t + 1 : ℕ) : WithTop ℕ) < stop)) ↔
        stop = ((t + 1 : ℕ) : WithTop ℕ) := by
  cases stop with
  | top =>
    constructor
    · rintro ⟨⟨birth, _⟩, absent⟩
      exact False.elim (absent ⟨by omega, WithTop.coe_lt_top (t + 1)⟩)
    · intro impossible
      exact False.elim (WithTop.top_ne_coe impossible)
  | coe stop =>
    have before : start < stop := WithTop.coe_lt_coe.mp nonempty
    change ((start ≤ t ∧ WithTop.some t < WithTop.some stop) ∧
      ¬(start ≤ t + 1 ∧ WithTop.some (t + 1) < WithTop.some stop)) ↔
        WithTop.some stop = WithTop.some (t + 1)
    simp only [WithTop.coe_lt_coe, WithTop.coe_eq_coe]
    omega

variable {O I B Name : Type*}
variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I] [Fintype B]

namespace CompleteRun

variable {C : Configuration O I B Name} (run : CompleteRun C)

private theorem pair_interval_nonempty (separated : C.CSL) {o : O} {i : I}
    (same : C.outputSubject o = C.inputSubject i) :
    ((max (run.birthTime (.inl o)) (run.birthTime (.inr i)) : ℕ) : WithTop ℕ) <
      min (run.deathTime (.inl o)) (run.deathTime (.inr i)) :=
  ((run.pair_available_iff _ o i).mp (run.pair_coexists separated o i same)).2.2

theorem csl_pair_offered (separated : C.CSL) {o : O} {i : I}
    (same : C.outputSubject o = C.inputSubject i) :
    ∃ stamp, Fact.offer (.pair o i) stamp ∈ run.ledger :=
  (run.pair_offered_iff o i).mpr ⟨same, run.pair_interval_nonempty separated same⟩

theorem csl_pair_seed_offer (_separated : C.CSL) (o : O) (i : I) :
    .offer (.pair o i) none ∈ run.ledger ↔ C.outputSubject o = C.inputSubject i ∧
      max (run.birthTime (.inl o)) (run.birthTime (.inr i)) = 0 :=
  run.pair_seed_offer o i

theorem csl_pair_event_offer (separated : C.CSL) (o : O) (i : I) (b : B) :
    .offer (.pair o i) (some b) ∈ run.ledger ↔ C.outputSubject o = C.inputSubject i ∧
      max (run.birthTime (.inl o)) (run.birthTime (.inr i)) = run.word.idxOf b + 1 := by
  rw [run.pair_event_offer]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨same, born⟩
    exact ⟨same, born, by simpa only [born] using run.pair_interval_nonempty separated same⟩

theorem csl_pair_loss (separated : C.CSL) (o : O) (i : I) (b : B) :
    .lost (.pair o i) b ∈ run.ledger ↔ C.outputSubject o = C.inputSubject i ∧
      min (run.deathTime (.inl o)) (run.deathTime (.inr i)) =
        ((run.word.idxOf b + 1 : ℕ) : WithTop ℕ) ∧ .pair o i ∉ C.consumed b := by
  rw [run.pair_loss]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · rintro ⟨same, died, unconsumed⟩
    have nonempty := run.pair_interval_nonempty separated same
    rw [died] at nonempty
    have born : max (run.birthTime (.inl o)) (run.birthTime (.inr i)) ≤ run.word.idxOf b := by
      have before : max (run.birthTime (.inl o)) (run.birthTime (.inr i)) < run.word.idxOf b + 1 :=
        by exact_mod_cast nonempty
      omega
    exact ⟨same, born, died, unconsumed⟩

theorem csl_site_seed_offer (separated : C.CSL) (e : O ⊕ I)
    (supported : (C.partners e).Nonempty) :
    .offer (.site e) none ∈ run.ledger ↔ run.siteBirthTime e supported = 0 := by
  rw [run.ledger_seed_offer, C.mem_available]
  change C.Available (run.done 0) (.site e) ↔ _
  rw [run.site_available_iff separated e supported]
  exact interval_seed (run.site_birth_before_death separated e supported)

theorem csl_site_event_offer (separated : C.CSL) (e : O ⊕ I)
    (supported : (C.partners e).Nonempty) (b : B) :
    .offer (.site e) (some b) ∈ run.ledger ↔
      run.siteBirthTime e supported = run.word.idxOf b + 1 := by
  rw [run.ledger_event_offer]
  simp only [C.mem_available, run.site_available_iff separated e supported]
  exact interval_offer (run.site_birth_before_death separated e supported)

theorem csl_site_loss (separated : C.CSL) (e : O ⊕ I)
    (supported : (C.partners e).Nonempty) (b : B) :
    .lost (.site e) b ∈ run.ledger ↔
      run.siteDeathTime e supported = ((run.word.idxOf b + 1 : ℕ) : WithTop ℕ) ∧
      ¬C.ConsumesEndpoint b e := by
  rw [run.ledger_loss]
  simp only [C.mem_available, run.site_available_iff separated e supported, C.consumed_site_iff]
  rw [← and_assoc, interval_loss (run.site_birth_before_death separated e supported)]

theorem no_consumed_site_loss (separated : C.CSL) (e : O ⊕ I)
    {d : B} (death : C.endpointDeath e = some d) (b : B) :
    .lost (.site e) b ∉ run.ledger := by
  have consumed := (C.endpointDeath_eq_some e d).mp death
  obtain ⟨f, partner, _⟩ := C.consumed_partner consumed
  have supported : (C.partners e).Nonempty := ⟨f, (C.mem_partners e f).mpr partner⟩
  intro lost
  obtain ⟨at_death, unconsumed⟩ := (run.csl_site_loss separated e supported b).mp lost
  rw [run.siteDeathTime_of_consumed e supported death] at at_death
  simp only [deathTime, death, Option.elim_some] at at_death
  change WithTop.some (run.word.idxOf d + 1) = WithTop.some (run.word.idxOf b + 1) at at_death
  have positions : run.word.idxOf d + 1 = run.word.idxOf b + 1 :=
    WithTop.coe_injective at_death
  have same := (List.idxOf_inj (run.support d)).mp (Nat.add_right_cancel positions)
  exact unconsumed (same ▸ consumed)

theorem no_selected_pair_loss (separated : C.CSL) {o : O} {i : I} {d : B}
    (selected : C.selected d = some (o, i)) (b : B) :
    .lost (.pair o i) b ∉ run.ledger := by
  have output : C.endpointDeath (.inl o) = some d :=
    (C.endpointDeath_eq_some _ d).mpr (by simp [Configuration.ConsumesEndpoint, selected])
  have input : C.endpointDeath (.inr i) = some d :=
    (C.endpointDeath_eq_some _ d).mpr (by simp [Configuration.ConsumesEndpoint, selected])
  intro lost
  obtain ⟨_, at_death, unconsumed⟩ := (run.csl_pair_loss separated o i b).mp lost
  simp only [deathTime, output, input, Option.elim_some, min_self] at at_death
  change WithTop.some (run.word.idxOf d + 1) = WithTop.some (run.word.idxOf b + 1) at at_death
  have positions : run.word.idxOf d + 1 = run.word.idxOf b + 1 :=
    WithTop.coe_injective at_death
  have same := (List.idxOf_inj (run.support d)).mp (Nat.add_right_cancel positions)
  subst b
  exact unconsumed (by simp [Configuration.consumed, selected])

theorem persistent_site_loss (separated : C.CSL) (e : O ⊕ I)
    (supported : (C.partners e).Nonempty) (persistent : C.endpointDeath e = none) (b : B) :
    .lost (.site e) b ∈ run.ledger ↔
      (C.partners e).sup' supported run.deathTime =
        ((run.word.idxOf b + 1 : ℕ) : WithTop ℕ) := by
  have unconsumed := (C.endpointDeath_eq_none e).mp persistent b
  simp [run.csl_site_loss separated e supported, siteDeathTime, deathTime, persistent, unconsumed]

theorem no_persistently_supported_site_loss (separated : C.CSL) (e f : O ⊕ I)
    (partner : C.Partners e f) (persistent : C.endpointDeath e = none)
    (support_persists : C.endpointDeath f = none) (b : B) :
    .lost (.site e) b ∉ run.ledger := by
  have member := (C.mem_partners e f).mpr partner
  have supported : (C.partners e).Nonempty := ⟨f, member⟩
  have bound := Finset.le_sup' run.deathTime member
  have last : (C.partners e).sup' supported run.deathTime = ⊤ := by
    apply le_antisymm le_top
    simpa only [deathTime, support_persists, Option.elim_none] using bound
  rw [run.persistent_site_loss separated e supported persistent b, last]
  exact WithTop.top_ne_coe

omit [Fintype B] in
theorem no_unsupported_site_fact (e : O ⊕ I) (empty : C.partners e = ∅) :
    (∀ stamp, .offer (.site e) stamp ∉ run.ledger) ∧
      ∀ b, .lost (.site e) b ∉ run.ledger := by
  have absent : ∀ done, .site e ∉ C.available done := by
    intro done
    simpa only [C.mem_available] using C.site_unavailable_of_no_partners empty done
  constructor
  · intro stamp
    cases stamp with
    | none => simp [run.ledger_seed_offer, absent]
    | some b => simp [run.ledger_event_offer, absent]
  · intro b
    simp [run.ledger_loss, absent]

def extremalFact : Fact C → Prop
  | .offer (.pair o i) stamp =>
      C.outputSubject o = C.inputSubject i ∧
      max (run.birthTime (.inl o)) (run.birthTime (.inr i)) =
        stamp.elim 0 (fun b => run.word.idxOf b + 1)
  | .lost (.pair o i) b =>
      C.outputSubject o = C.inputSubject i ∧
      min (run.deathTime (.inl o)) (run.deathTime (.inr i)) =
        ((run.word.idxOf b + 1 : ℕ) : WithTop ℕ) ∧ .pair o i ∉ C.consumed b
  | .offer (.site e) stamp =>
      if supported : (C.partners e).Nonempty then
        run.siteBirthTime e supported = stamp.elim 0 (fun b => run.word.idxOf b + 1)
      else False
  | .lost (.site e) b =>
      if supported : (C.partners e).Nonempty then
        run.siteDeathTime e supported = ((run.word.idxOf b + 1 : ℕ) : WithTop ℕ) ∧
          ¬C.ConsumesEndpoint b e
      else False

instance (fact : Fact C) : Decidable (run.extremalFact fact) := by
  cases fact with
  | offer u stamp => cases u <;> unfold extremalFact <;> infer_instance
  | lost u b => cases u <;> unfold extremalFact <;> infer_instance

theorem mem_ledger_iff_extremalFact (separated : C.CSL) (fact : Fact C) :
    fact ∈ run.ledger ↔ run.extremalFact fact := by
  cases fact with
  | offer u stamp =>
    cases u with
    | pair o i =>
      cases stamp
      · exact run.csl_pair_seed_offer separated o i
      · exact run.csl_pair_event_offer separated o i _
    | site e =>
      by_cases supported : (C.partners e).Nonempty
      · cases stamp
        · simpa only [extremalFact, dif_pos supported, Option.elim_none] using
            run.csl_site_seed_offer separated e supported
        · simpa only [extremalFact, dif_pos supported, Option.elim_some] using
            run.csl_site_event_offer separated e supported _
      · have empty := Finset.not_nonempty_iff_eq_empty.mp supported
        simp [extremalFact, supported, (run.no_unsupported_site_fact e empty).1 stamp]
  | lost u b =>
    cases u with
    | pair o i => exact run.csl_pair_loss separated o i b
    | site e =>
      by_cases supported : (C.partners e).Nonempty
      · simpa only [extremalFact, dif_pos supported] using run.csl_site_loss separated e supported b
      · have empty := Finset.not_nonempty_iff_eq_empty.mp supported
        simp [extremalFact, supported, (run.no_unsupported_site_fact e empty).2 b]

theorem ledger_eq_iff_extremalFacts (separated : C.CSL) (candidate : Ledger C) :
    candidate = run.ledger ↔ ∀ fact, fact ∈ candidate ↔ run.extremalFact fact := by
  simp only [← run.mem_ledger_iff_extremalFact separated, Finset.ext_iff]

end CompleteRun

end MinervaOrder.CommunicationHistory

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.csl_pair_seed_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.csl_pair_seed_offer

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.csl_pair_event_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.csl_pair_event_offer

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.csl_pair_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.csl_pair_loss

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.csl_site_seed_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.csl_site_seed_offer

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.csl_site_event_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.csl_site_event_offer

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.csl_site_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.csl_site_loss

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.no_consumed_site_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.no_consumed_site_loss

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.no_selected_pair_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.no_selected_pair_loss

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.persistent_site_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.persistent_site_loss

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.no_persistently_supported_site_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.no_persistently_supported_site_loss

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.no_unsupported_site_fact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.no_unsupported_site_fact

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.mem_ledger_iff_extremalFact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.mem_ledger_iff_extremalFact

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.ledger_eq_iff_extremalFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.ledger_eq_iff_extremalFacts

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.csl_pair_offered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.csl_pair_offered

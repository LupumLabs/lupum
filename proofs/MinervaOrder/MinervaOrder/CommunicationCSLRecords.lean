import MinervaOrder.CommunicationCSLLedger

/-!
# Boundary identities of complete separated records

CSL fixes which carriers have Offers and Losses. Only their boundary identities
vary between complete runs. Each supported carrier has one fact of each
permitted kind, so preserving a complete record cannot leave additional facts.
-/

namespace MinervaOrder.CommunicationHistory

variable {O I B Name : Type*}
variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I]

namespace CompleteRun

variable {C : Configuration O I B Name} (run : CompleteRun C)

def offerTime (stamp : Option B) : ℕ := stamp.elim 0 (fun b => run.word.idxOf b + 1)

theorem offerTime_injective : Function.Injective run.offerTime := by
  intro a b same
  cases a with
  | none => cases b <;> simp [offerTime] at same ⊢
  | some a =>
    cases b with
    | none => simp [offerTime] at same
    | some b =>
      have positions : run.word.idxOf a = run.word.idxOf b := by simpa [offerTime] using same
      exact congrArg some ((List.idxOf_inj (run.support a)).mp positions)

theorem birthTime_eq_offerTime (e : O ⊕ I) :
    run.birthTime e = run.offerTime (C.endpointBirth e) := rfl

variable [Fintype B]

theorem deathTime_eq_boundary (e : O ⊕ I) (b : B) :
    run.deathTime e = ((run.word.idxOf b + 1 : ℕ) : WithTop ℕ) ↔
      C.endpointDeath e = some b := by
  cases death : C.endpointDeath e with
  | none =>
    simp only [deathTime, death, Option.elim_none, reduceCtorEq, iff_false]
    exact WithTop.top_ne_coe
  | some d =>
    simp only [deathTime, death, Option.elim_some]
    change WithTop.some (run.word.idxOf d + 1) = WithTop.some (run.word.idxOf b + 1) ↔ _
    simp only [WithTop.coe_eq_coe, Nat.add_right_cancel_iff, Option.some.injEq]
    exact List.idxOf_inj (run.support d)

theorem csl_pair_offer (separated : C.CSL) (o : O) (i : I) (stamp : Option B) :
    .offer (.pair o i) stamp ∈ run.ledger ↔ C.outputSubject o = C.inputSubject i ∧
      max (run.birthTime (.inl o)) (run.birthTime (.inr i)) = run.offerTime stamp := by
  cases stamp
  · exact run.csl_pair_seed_offer separated o i
  · exact run.csl_pair_event_offer separated o i _

theorem csl_site_offer (separated : C.CSL) (e : O ⊕ I)
    (supported : (C.partners e).Nonempty) (stamp : Option B) :
    .offer (.site e) stamp ∈ run.ledger ↔ run.siteBirthTime e supported = run.offerTime stamp := by
  cases stamp
  · exact run.csl_site_seed_offer separated e supported
  · exact run.csl_site_event_offer separated e supported _

theorem delayed_site_offer (separated : C.CSL) (e : O ⊕ I)
    (supported : (C.partners e).Nonempty) {stamp : Option B}
    (offered : .offer (.site e) stamp ∈ run.ledger) (delayed : C.endpointBirth e ≠ stamp) :
    run.birthTime e < run.offerTime stamp ∧
      (C.partners e).inf' supported run.birthTime = run.offerTime stamp := by
  have start := (run.csl_site_offer separated e supported stamp).mp offered
  have different : run.birthTime e ≠ run.offerTime stamp :=
    fun equal => delayed (run.offerTime_injective equal)
  have bound : run.birthTime e ≤ run.offerTime stamp := le_max_left _ _ |>.trans start.le
  have partner := max_choice (run.birthTime e) ((C.partners e).inf' supported run.birthTime)
  exact ⟨lt_of_le_of_ne bound different,
    partner.resolve_left (fun own => different (own.symm.trans start)) |>.symm.trans start⟩

theorem pair_offer_exists_iff (separated : C.CSL) (o : O) (i : I) :
    (∃ stamp, .offer (.pair o i) stamp ∈ run.ledger) ↔
      C.outputSubject o = C.inputSubject i := by
  constructor
  · rintro ⟨stamp, offered⟩
    exact ((run.csl_pair_offer separated o i stamp).mp offered).1
  · intro same
    rcases le_total (run.birthTime (.inl o)) (run.birthTime (.inr i)) with h | h
    · exact ⟨C.endpointBirth (.inr i), (run.csl_pair_offer separated o i _).mpr
        ⟨same, max_eq_right h⟩⟩
    · exact ⟨C.endpointBirth (.inl o), (run.csl_pair_offer separated o i _).mpr
        ⟨same, max_eq_left h⟩⟩

theorem site_offer_exists_iff (separated : C.CSL) (e : O ⊕ I) :
    (∃ stamp, .offer (.site e) stamp ∈ run.ledger) ↔ (C.partners e).Nonempty := by
  constructor
  · rintro ⟨stamp, offered⟩
    by_contra empty
    exact (run.no_unsupported_site_fact e (Finset.not_nonempty_iff_eq_empty.mp empty)).1 stamp offered
  · intro supported
    obtain ⟨f, hf, first⟩ := Finset.exists_mem_eq_inf' supported run.birthTime
    rcases le_total (run.birthTime e) (run.birthTime f) with h | h
    · refine ⟨C.endpointBirth f, (run.csl_site_offer separated e supported _).mpr ?_⟩
      rw [siteBirthTime, first, max_eq_right h]
      rfl
    · refine ⟨C.endpointBirth e, (run.csl_site_offer separated e supported _).mpr ?_⟩
      rw [siteBirthTime, first, max_eq_left h]
      rfl

theorem offer_unique (separated : C.CSL) (u : Opportunity C) {a b : Option B}
    (left : .offer u a ∈ run.ledger) (right : .offer u b ∈ run.ledger) : a = b := by
  apply run.offerTime_injective
  cases u with
  | pair o i =>
    exact ((run.csl_pair_offer separated o i a).mp left).2.symm.trans
      ((run.csl_pair_offer separated o i b).mp right).2
  | site e =>
    have supported := (run.site_offer_exists_iff separated e).mp ⟨a, left⟩
    exact ((run.csl_site_offer separated e supported a).mp left).symm.trans
      ((run.csl_site_offer separated e supported b).mp right)

theorem loss_unique (separated : C.CSL) (u : Opportunity C) {a b : B}
    (left : .lost u a ∈ run.ledger) (right : .lost u b ∈ run.ledger) : a = b := by
  have times : WithTop.some (run.word.idxOf a + 1) = WithTop.some (run.word.idxOf b + 1) := by
    cases u with
    | pair o i =>
      exact ((run.csl_pair_loss separated o i a).mp left).2.1.symm.trans
        ((run.csl_pair_loss separated o i b).mp right).2.1
    | site e =>
      have supported : (C.partners e).Nonempty := by
        by_contra empty
        exact (run.no_unsupported_site_fact e (Finset.not_nonempty_iff_eq_empty.mp empty)).2 a left
      exact ((run.csl_site_loss separated e supported a).mp left).1.symm.trans
        ((run.csl_site_loss separated e supported b).mp right).1
  exact (List.idxOf_inj (run.support a)).mp (Nat.add_right_cancel (WithTop.coe_injective times))

private theorem finite_death_boundary (e : O ⊕ I) (finite : run.deathTime e ≠ ⊤) :
    ∃ b, run.deathTime e = ((run.word.idxOf b + 1 : ℕ) : WithTop ℕ) := by
  cases death : C.endpointDeath e with
  | none => exact (finite (by simp [deathTime, death])).elim
  | some b => exact ⟨b, (run.deathTime_eq_boundary e b).mpr death⟩

theorem pair_loss_exists_iff (separated : C.CSL) (o : O) (i : I) :
    (∃ b, .lost (.pair o i) b ∈ run.ledger) ↔
      C.outputSubject o = C.inputSubject i ∧
      (∀ d, C.selected d ≠ some (o, i)) ∧
      ∃ d, C.endpointDeath (.inl o) = some d ∨ C.endpointDeath (.inr i) = some d := by
  constructor
  · rintro ⟨b, lost⟩
    obtain ⟨same, at_death, _⟩ := (run.csl_pair_loss separated o i b).mp lost
    refine ⟨same, fun d selected => run.no_selected_pair_loss separated selected b lost, b, ?_⟩
    rcases min_choice (run.deathTime (.inl o)) (run.deathTime (.inr i)) with output | input
    · exact Or.inl ((run.deathTime_eq_boundary _ b).mp (output.symm.trans at_death))
    · exact Or.inr ((run.deathTime_eq_boundary _ b).mp (input.symm.trans at_death))
  · rintro ⟨same, unselected, d, finite⟩
    have finite_min : min (run.deathTime (.inl o)) (run.deathTime (.inr i)) ≠ ⊤ := by
      rcases finite with output | input
      · apply ne_top_of_le_ne_top (b := run.deathTime (.inl o)) _ (min_le_left _ _)
        rw [(run.deathTime_eq_boundary _ d).mpr output]
        exact WithTop.coe_ne_top
      · apply ne_top_of_le_ne_top (b := run.deathTime (.inr i)) _ (min_le_right _ _)
        rw [(run.deathTime_eq_boundary _ d).mpr input]
        exact WithTop.coe_ne_top
    have witness : ∃ b, min (run.deathTime (.inl o)) (run.deathTime (.inr i)) =
        ((run.word.idxOf b + 1 : ℕ) : WithTop ℕ) := by
      rcases min_choice (run.deathTime (.inl o)) (run.deathTime (.inr i)) with output | input
      · obtain ⟨b, death⟩ := run.finite_death_boundary (.inl o) (output ▸ finite_min)
        exact ⟨b, output.trans death⟩
      · obtain ⟨b, death⟩ := run.finite_death_boundary (.inr i) (input ▸ finite_min)
        exact ⟨b, input.trans death⟩
    obtain ⟨b, death⟩ := witness
    refine ⟨b, (run.csl_pair_loss separated o i b).mpr ⟨same, death, ?_⟩⟩
    cases selected : C.selected b with
    | none => simp [Configuration.consumed, selected]
    | some pair =>
      obtain ⟨p, j⟩ := pair
      have different := unselected b
      simp only [selected] at different
      simpa [Configuration.consumed, selected, eq_comm] using different

theorem site_loss_exists_iff (separated : C.CSL) (e : O ⊕ I) :
    (∃ b, .lost (.site e) b ∈ run.ledger) ↔
      C.endpointDeath e = none ∧ (C.partners e).Nonempty ∧
      ∀ f ∈ C.partners e, ∃ d, C.endpointDeath f = some d := by
  constructor
  · rintro ⟨b, lost⟩
    have persistent : C.endpointDeath e = none := by
      cases death : C.endpointDeath e with
      | none => rfl
      | some d => exact (run.no_consumed_site_loss separated e death b lost).elim
    have supported : (C.partners e).Nonempty := by
      by_contra empty
      exact (run.no_unsupported_site_fact e (Finset.not_nonempty_iff_eq_empty.mp empty)).2 b lost
    refine ⟨persistent, supported, ?_⟩
    intro f member
    cases death : C.endpointDeath f with
    | none =>
      exact (run.no_persistently_supported_site_loss separated e f
        ((C.mem_partners e f).mp member) persistent death b lost).elim
    | some d => exact ⟨d, rfl⟩
  · rintro ⟨persistent, supported, finite⟩
    obtain ⟨f, member, last⟩ := Finset.exists_mem_eq_sup' supported run.deathTime
    obtain ⟨b, death⟩ := finite f member
    exact ⟨b, (run.persistent_site_loss separated e supported persistent b).mpr
      (last.trans ((run.deathTime_eq_boundary f b).mpr death))⟩

theorem offer_support (separated : C.CSL) (other : CompleteRun C) (u : Opportunity C) :
    (∃ stamp, .offer u stamp ∈ run.ledger) ↔ ∃ stamp, .offer u stamp ∈ other.ledger := by
  cases u with
  | pair o i => rw [run.pair_offer_exists_iff separated, other.pair_offer_exists_iff separated]
  | site e => rw [run.site_offer_exists_iff separated, other.site_offer_exists_iff separated]

theorem loss_support (separated : C.CSL) (other : CompleteRun C) (u : Opportunity C) :
    (∃ b, .lost u b ∈ run.ledger) ↔ ∃ b, .lost u b ∈ other.ledger := by
  cases u with
  | pair o i => rw [run.pair_loss_exists_iff separated, other.pair_loss_exists_iff separated]
  | site e => rw [run.site_loss_exists_iff separated, other.site_loss_exists_iff separated]

theorem ledger_subset_iff_eq (separated : C.CSL) (other : CompleteRun C) :
    run.ledger ⊆ other.ledger ↔ run.ledger = other.ledger := by
  constructor
  · intro subset
    apply Finset.Subset.antisymm subset
    intro fact member
    cases fact with
    | offer u stamp =>
      obtain ⟨original, offered⟩ := (run.offer_support separated other u).mpr ⟨stamp, member⟩
      have same := other.offer_unique separated u (subset offered) member
      exact same ▸ offered
    | lost u b =>
      obtain ⟨original, lost⟩ := (run.loss_support separated other u).mpr ⟨b, member⟩
      have same := other.loss_unique separated u (subset lost) member
      exact same ▸ lost
  · intro equal
    exact equal ▸ Finset.Subset.refl _

end CompleteRun

end MinervaOrder.CommunicationHistory

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.offerTime_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.offerTime_injective

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.birthTime_eq_offerTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.birthTime_eq_offerTime

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.deathTime_eq_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.deathTime_eq_boundary

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.csl_pair_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.csl_pair_offer

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.csl_site_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.csl_site_offer

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.delayed_site_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.delayed_site_offer

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.pair_offer_exists_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.pair_offer_exists_iff

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.site_offer_exists_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.site_offer_exists_iff

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.offer_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.offer_unique

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.loss_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.loss_unique

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.pair_loss_exists_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.pair_loss_exists_iff

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.site_loss_exists_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.site_loss_exists_iff

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.offer_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.offer_support

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.loss_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.loss_support

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.ledger_subset_iff_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.ledger_subset_iff_eq

import MinervaOrder.CommunicationCSLRecords

/-!
# Precedence extracted from separated communication records

Recorded extrema contribute event comparisons. Seed and persistent endpoints
contribute no vertices. A Site offered at its own birth spends an incident Pair
fact already in the ledger, so extraction needs no disjunctive support choice.
-/

namespace MinervaOrder.CommunicationHistory

variable {O I B Name : Type*}
variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I] [Fintype B]

namespace Configuration

variable (C : Configuration O I B Name)

def factOrder : Fact C → B → B → Prop
  | .offer _ none, _, _ => False
  | .offer (.pair o i) (some t), a, b =>
      b = t ∧ (C.endpointBirth (.inl o) = some a ∨ C.endpointBirth (.inr i) = some a)
  | .lost (.pair o i) t, a, b =>
      a = t ∧ (C.endpointDeath (.inl o) = some b ∨ C.endpointDeath (.inr i) = some b)
  | .offer (.site e) (some t), a, b =>
      C.endpointBirth e ≠ some t ∧
        ((b = t ∧ C.endpointBirth e = some a) ∨
          (a = t ∧ ∃ f ∈ C.partners e, C.endpointBirth f = some b))
  | .lost (.site e) t, a, b =>
      b = t ∧ ∃ f ∈ C.partners e, C.endpointDeath f = some a

instance (fact : Fact C) : DecidableRel (C.factOrder fact) := by
  intro a b
  cases fact with
  | offer u stamp => cases stamp <;> cases u <;> unfold factOrder <;> infer_instance
  | lost u t => cases u <;> unfold factOrder <;> infer_instance

def ledgerOrder (ledger : Ledger C) (a b : B) : Prop :=
  a ∈ C.predecessors b ∨ ∃ fact ∈ ledger, C.factOrder fact a b

instance (ledger : Ledger C) : DecidableRel (C.ledgerOrder ledger) := by
  intro a b
  unfold ledgerOrder
  infer_instance

end Configuration

namespace CompleteRun

variable {C : Configuration O I B Name} (run : CompleteRun C)

omit [Fintype B] in
private theorem birth_le_boundary {e : O ⊕ I} {a b : B}
    (birth : C.endpointBirth e = some a) (bound : run.birthTime e ≤ run.offerTime (some b)) :
    run.word.idxOf a ≤ run.word.idxOf b := by
  simpa [birthTime, offerTime, birth] using bound

omit [Fintype B] in
private theorem boundary_le_birth {e : O ⊕ I} {a b : B}
    (birth : C.endpointBirth e = some b) (bound : run.offerTime (some a) ≤ run.birthTime e) :
    run.word.idxOf a ≤ run.word.idxOf b := by
  simpa [birthTime, offerTime, birth] using bound

private theorem death_le_boundary {e : O ⊕ I} {a b : B}
    (death : C.endpointDeath e = some a)
    (bound : run.deathTime e ≤ ((run.word.idxOf b + 1 : ℕ) : WithTop ℕ)) :
    run.word.idxOf a ≤ run.word.idxOf b := by
  rw [(run.deathTime_eq_boundary e a).mpr death] at bound
  have ranks : run.word.idxOf a + 1 ≤ run.word.idxOf b + 1 := WithTop.coe_le_coe.mp bound
  omega

private theorem boundary_le_death {e : O ⊕ I} {a b : B}
    (death : C.endpointDeath e = some b)
    (bound : ((run.word.idxOf a + 1 : ℕ) : WithTop ℕ) ≤ run.deathTime e) :
    run.word.idxOf a ≤ run.word.idxOf b := by
  rw [(run.deathTime_eq_boundary e b).mpr death] at bound
  have ranks : run.word.idxOf a + 1 ≤ run.word.idxOf b + 1 := WithTop.coe_le_coe.mp bound
  omega

theorem respects_factOrder (separated : C.CSL) {fact : Fact C} (member : fact ∈ run.ledger) :
    HistoryFibers.Respects (C.factOrder fact) run.word := by
  intro a b arc
  cases fact with
  | offer u stamp =>
    cases stamp with
    | none => exact arc.elim
    | some t =>
      cases u with
      | pair o i =>
        obtain ⟨rfl, birth⟩ := arc
        have time := ((run.csl_pair_offer separated o i (some b)).mp member).2
        rcases birth with output | input
        · exact run.birth_le_boundary output ((le_max_left _ _).trans time.le)
        · exact run.birth_le_boundary input ((le_max_right _ _).trans time.le)
      | site e =>
        obtain ⟨delayed, arc⟩ := arc
        have supported := (run.site_offer_exists_iff separated e).mp ⟨some t, member⟩
        obtain ⟨own, first⟩ := run.delayed_site_offer separated e supported member delayed
        rcases arc with ⟨rfl, birth⟩ | ⟨rfl, f, partner, birth⟩
        · exact run.birth_le_boundary birth own.le
        · exact run.boundary_le_birth birth (first.symm.le.trans (Finset.inf'_le _ partner))
  | lost u t =>
    cases u with
    | pair o i =>
      obtain ⟨rfl, death⟩ := arc
      have time := ((run.csl_pair_loss separated o i a).mp member).2.1
      rcases death with output | input
      · exact run.boundary_le_death output (time.symm.le.trans (min_le_left _ _))
      · exact run.boundary_le_death input (time.symm.le.trans (min_le_right _ _))
    | site e =>
      obtain ⟨rfl, f, partner, death⟩ := arc
      obtain ⟨persistent, supported, _⟩ := (run.site_loss_exists_iff separated e).mp ⟨b, member⟩
      have time := (run.persistent_site_loss separated e supported persistent b).mp member
      exact run.death_le_boundary death ((Finset.le_sup' _ partner).trans time.le)

theorem respects_ledgerOrder (separated : C.CSL) :
    HistoryFibers.Respects (C.ledgerOrder run.ledger) run.word := by
  intro a b arc
  rcases arc with physical | ⟨fact, member, arc⟩
  · exact (run.before (.single physical)).le
  · exact run.respects_factOrder separated member a b arc

private theorem pair_offer_origin (separated : C.CSL) {o : O} {i : I} {stamp : Option B}
    (offered : .offer (.pair o i) stamp ∈ run.ledger) :
    C.endpointBirth (.inl o) = stamp ∨ C.endpointBirth (.inr i) = stamp := by
  have time := ((run.csl_pair_offer separated o i stamp).mp offered).2
  rcases max_choice (run.birthTime (.inl o)) (run.birthTime (.inr i)) with output | input
  · exact Or.inl (run.offerTime_injective (output.symm.trans time))
  · exact Or.inr (run.offerTime_injective (input.symm.trans time))

theorem pair_offer_of_order (separated : C.CSL) (other : CompleteRun C)
    {o : O} {i : I} {stamp : Option B} (offered : .offer (.pair o i) stamp ∈ run.ledger)
    (order : HistoryFibers.Respects (C.factOrder (.offer (.pair o i) stamp)) other.word) :
    .offer (.pair o i) stamp ∈ other.ledger := by
  obtain ⟨same, time⟩ := (run.csl_pair_offer separated o i stamp).mp offered
  apply (other.csl_pair_offer separated o i stamp).mpr
  refine ⟨same, le_antisymm ?_ ?_⟩
  · have bound (e : O ⊕ I) (incident : e = .inl o ∨ e = .inr i) :
        other.birthTime e ≤ other.offerTime stamp := by
      cases stamp with
      | none =>
        have own_bound : run.birthTime e ≤
            max (run.birthTime (.inl o)) (run.birthTime (.inr i)) := by
          rcases incident with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        have own_zero : run.birthTime e = 0 := Nat.eq_zero_of_le_zero (own_bound.trans time.le)
        have birth := run.offerTime_injective (a₂ := none) own_zero
        simp [birthTime, offerTime, birth]
      | some b =>
        cases birth : C.endpointBirth e with
        | none => simp [birthTime, offerTime, birth]
        | some a =>
          have before : other.word.idxOf a ≤ other.word.idxOf b := by
            apply order a b
            refine ⟨rfl, ?_⟩
            rcases incident with rfl | rfl
            · exact Or.inl birth
            · exact Or.inr birth
          simpa [birthTime, offerTime, birth] using before
    exact max_le (bound (.inl o) (Or.inl rfl)) (bound (.inr i) (Or.inr rfl))
  · rcases run.pair_offer_origin separated offered with output | input
    · simpa only [birthTime, output, offerTime] using
        le_max_left (other.birthTime (.inl o)) (other.birthTime (.inr i))
    · simpa only [birthTime, input, offerTime] using
        le_max_right (other.birthTime (.inl o)) (other.birthTime (.inr i))

theorem pair_loss_of_order (separated : C.CSL) (other : CompleteRun C)
    {o : O} {i : I} {b : B} (lost : .lost (.pair o i) b ∈ run.ledger)
    (order : HistoryFibers.Respects (C.factOrder (.lost (.pair o i) b)) other.word) :
    .lost (.pair o i) b ∈ other.ledger := by
  obtain ⟨same, time, unconsumed⟩ := (run.csl_pair_loss separated o i b).mp lost
  apply (other.csl_pair_loss separated o i b).mpr
  refine ⟨same, le_antisymm ?_ ?_, unconsumed⟩
  · rcases min_choice (run.deathTime (.inl o)) (run.deathTime (.inr i)) with output | input
    · have death := (run.deathTime_eq_boundary _ b).mp (output.symm.trans time)
      rw [← (other.deathTime_eq_boundary _ b).mpr death]
      exact min_le_left _ _
    · have death := (run.deathTime_eq_boundary _ b).mp (input.symm.trans time)
      rw [← (other.deathTime_eq_boundary _ b).mpr death]
      exact min_le_right _ _
  · have bound (e : O ⊕ I) (incident : e = .inl o ∨ e = .inr i) :
        ((other.word.idxOf b + 1 : ℕ) : WithTop ℕ) ≤ other.deathTime e := by
      cases death : C.endpointDeath e with
      | none => simp [deathTime, death]
      | some d =>
        have before : other.word.idxOf b ≤ other.word.idxOf d := by
          apply order b d
          refine ⟨rfl, ?_⟩
          rcases incident with rfl | rfl
          · exact Or.inl death
          · exact Or.inr death
        rw [(other.deathTime_eq_boundary e d).mpr death]
        exact WithTop.coe_le_coe.mpr (Nat.add_le_add_right before 1)
    exact le_min (bound (.inl o) (Or.inl rfl)) (bound (.inr i) (Or.inr rfl))

theorem site_loss_of_order (separated : C.CSL) (other : CompleteRun C)
    {e : O ⊕ I} {b : B} (lost : .lost (.site e) b ∈ run.ledger)
    (order : HistoryFibers.Respects (C.factOrder (.lost (.site e) b)) other.word) :
    .lost (.site e) b ∈ other.ledger := by
  obtain ⟨persistent, supported, finite⟩ := (run.site_loss_exists_iff separated e).mp ⟨b, lost⟩
  have time := (run.persistent_site_loss separated e supported persistent b).mp lost
  apply (other.persistent_site_loss separated e supported persistent b).mpr
  apply le_antisymm
  · apply Finset.sup'_le
    intro f partner
    obtain ⟨d, death⟩ := finite f partner
    have before := order d b ⟨rfl, f, partner, death⟩
    rw [(other.deathTime_eq_boundary f d).mpr death]
    exact WithTop.coe_le_coe.mpr (Nat.add_le_add_right before 1)
  · obtain ⟨f, partner, last⟩ := Finset.exists_mem_eq_sup' supported run.deathTime
    have death := (run.deathTime_eq_boundary f b).mp (last.symm.trans time)
    rw [← (other.deathTime_eq_boundary f b).mpr death]
    exact Finset.le_sup' _ partner

theorem site_offer_of_order (separated : C.CSL) (other : CompleteRun C)
    {e : O ⊕ I} {stamp : Option B} (offered : .offer (.site e) stamp ∈ run.ledger)
    (order : HistoryFibers.Respects (C.ledgerOrder run.ledger) other.word) :
    .offer (.site e) stamp ∈ other.ledger := by
  have supported := (run.site_offer_exists_iff separated e).mp ⟨stamp, offered⟩
  apply (other.csl_site_offer separated e supported stamp).mpr
  by_cases own : C.endpointBirth e = stamp
  · obtain ⟨o, i, incident, pair⟩ := run.site_offer_witness e stamp offered
    have preserved := run.pair_offer_of_order separated other pair
      (fun a b arc => order a b (Or.inr ⟨_, pair, arc⟩))
    obtain ⟨same, time⟩ := (other.csl_pair_offer separated o i stamp).mp preserved
    have partner_bound : (C.partners e).inf' supported other.birthTime ≤ other.offerTime stamp := by
      rcases incident with rfl | rfl
      · exact (Finset.inf'_le _ ((C.mem_partners (.inl o) (.inr i)).mpr same)).trans
          ((le_max_right _ _).trans time.le)
      · exact (Finset.inf'_le _ ((C.mem_partners (.inr i) (.inl o)).mpr same)).trans
          ((le_max_left _ _).trans time.le)
    have birth : other.birthTime e = other.offerTime stamp := by
      rw [other.birthTime_eq_offerTime, own]
    rw [siteBirthTime, birth, max_eq_left partner_bound]
  · obtain ⟨later, first⟩ := run.delayed_site_offer separated e supported offered own
    cases stamp with
    | none => exact (Nat.not_lt_zero _ later).elim
    | some b =>
      have fact_order : HistoryFibers.Respects (C.factOrder (.offer (.site e) (some b))) other.word :=
        fun a d arc => order a d (Or.inr ⟨_, offered, arc⟩)
      have birth_bound : other.birthTime e ≤ other.offerTime (some b) := by
        cases birth : C.endpointBirth e with
        | none => simp [birthTime, offerTime, birth]
        | some a =>
          have before := fact_order a b ⟨own, Or.inl ⟨rfl, birth⟩⟩
          simpa [birthTime, offerTime, birth] using before
      have first_other : (C.partners e).inf' supported other.birthTime = other.offerTime (some b) := by
        apply le_antisymm
        · obtain ⟨f, partner, earliest⟩ := Finset.exists_mem_eq_inf' supported run.birthTime
          have birth : C.endpointBirth f = some b :=
            run.offerTime_injective (earliest.symm.trans first)
          have bound := Finset.inf'_le other.birthTime partner
          simpa only [birthTime, birth, offerTime] using bound
        · apply Finset.le_inf'
          intro f partner
          have after_first := first.symm.le.trans (Finset.inf'_le run.birthTime partner)
          cases birth : C.endpointBirth f with
          | none => simp [birthTime, offerTime, birth] at after_first
          | some d =>
            have before := fact_order b d ⟨own, Or.inr ⟨rfl, f, partner, birth⟩⟩
            simpa [birthTime, offerTime, birth] using before
      rw [siteBirthTime, first_other, max_eq_right birth_bound]

theorem ledger_eq_iff_order (separated : C.CSL) (other : CompleteRun C) :
    other.ledger = run.ledger ↔ HistoryFibers.Respects (C.ledgerOrder run.ledger) other.word := by
  constructor
  · intro equal
    rw [← equal]
    exact other.respects_ledgerOrder separated
  · intro order
    apply Eq.symm
    apply (run.ledger_subset_iff_eq separated other).mp
    intro fact member
    have fact_order : HistoryFibers.Respects (C.factOrder fact) other.word :=
      fun a b arc => order a b (Or.inr ⟨fact, member, arc⟩)
    cases fact with
    | offer u stamp =>
      cases u with
      | pair o i => exact run.pair_offer_of_order separated other member fact_order
      | site e => exact run.site_offer_of_order separated other member order
    | lost u b =>
      cases u with
      | pair o i => exact run.pair_loss_of_order separated other member fact_order
      | site e => exact run.site_loss_of_order separated other member fact_order

theorem exact_order (separated : C.CSL) (word : List B) (support : ∀ b, b ∈ word) :
    C.replay word C.initial = some (word.toFinset, run.ledger) ↔
      word.Nodup ∧ HistoryFibers.Respects (C.ledgerOrder run.ledger) word := by
  constructor
  · intro replayed
    let other : CompleteRun C := ⟨word, support, by simp [replayed]⟩
    have equal : other.ledger = run.ledger := by
      have same := other.replay_ledger
      rw [show other.word = word from rfl, replayed] at same
      exact (Prod.mk.inj (Option.some.inj same)).2.symm
    exact ⟨other.unique, (run.ledger_eq_iff_order separated other).mp equal⟩
  · rintro ⟨unique, order⟩
    have acyclic := C.physicalBefore_irrefl run.word run.support run.legal
    have legal := (C.complete_replay_iff_respects acyclic word support).mpr
      ⟨unique, fun a b physical => order a b (Or.inl physical)⟩
    let other : CompleteRun C := ⟨word, support, legal⟩
    have equal := (run.ledger_eq_iff_order separated other).mpr order
    simpa only [equal] using other.replay_ledger

theorem exact_linearExtensions (separated : C.CSL) (word : List B) (support : ∀ b, b ∈ word) :
    C.replay word C.initial = some (word.toFinset, run.ledger) ↔
      FiberConnectivity.Basic (CanonicalWords.linext (C.ledgerOrder run.ledger) Finset.univ) word := by
  rw [run.exact_order separated word support,
    HistoryFibers.basic_iff_respects _ word support]

theorem ledger_order_connected (separated : C.CSL) (other : CompleteRun C)
    (equal : other.ledger = run.ledger) :
    ∃ n, FiberConnectivity.Path (CanonicalWords.linext (C.ledgerOrder run.ledger) Finset.univ)
      n run.word other.word ∧ n ≤ run.word.length.choose 2 := by
  apply FiberConnectivity.connected _ other.word run.word
  · exact (run.exact_linearExtensions separated run.word run.support).mp run.replay_ledger
  · exact (run.exact_linearExtensions separated other.word other.support).mp
      (by simpa only [equal] using other.replay_ledger)
  · ext b
    simp [run.support, other.support]

theorem ledger_of_order_path (separated : C.CSL) {word : List B} {n : ℕ}
    (path : FiberConnectivity.Path (CanonicalWords.linext (C.ledgerOrder run.ledger) Finset.univ)
      n run.word word) : C.replay word C.initial = some (word.toFinset, run.ledger) := by
  have support b := path.perm.mem_iff.mp (run.support b)
  have initial := (run.exact_linearExtensions separated run.word run.support).mp run.replay_ledger
  exact (run.exact_linearExtensions separated word support).mpr (path.basic_right initial)

theorem order_step_physical (separated : C.CSL) {left right : List B} {n : ℕ}
    (path : FiberConnectivity.Path (CanonicalWords.linext (C.ledgerOrder run.ledger) Finset.univ)
      n run.word left)
    (step : FiberConnectivity.Step (CanonicalWords.linext (C.ledgerOrder run.ledger) Finset.univ)
      left right) : C.PhysicalSwap left right := by
  have leftReplay := run.ledger_of_order_path separated path
  have rightReplay := run.ledger_of_order_path separated (path.tail step)
  exact C.replay_swap_diamond step.1 (by simp [leftReplay]) (by simp [rightReplay])

theorem order_path_physical (separated : C.CSL) {word : List B} {n : ℕ}
    (path : FiberConnectivity.Path (CanonicalWords.linext (C.ledgerOrder run.ledger) Finset.univ)
      n run.word word) : Relation.ReflTransGen C.PhysicalSwap run.word word := by
  generalize start_eq : run.word = start at path ⊢
  induction path with
  | refl => exact .refl
  | tail path step ih =>
    have anchored := run.order_step_physical separated (by simpa only [start_eq] using path) step
    exact (ih start_eq).tail anchored

end CompleteRun

end MinervaOrder.CommunicationHistory

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.respects_factOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.respects_factOrder

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.respects_ledgerOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.respects_ledgerOrder

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.pair_offer_of_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.pair_offer_of_order

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.pair_loss_of_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.pair_loss_of_order

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.site_loss_of_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.site_loss_of_order

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.site_offer_of_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.site_offer_of_order

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.ledger_eq_iff_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.ledger_eq_iff_order

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.exact_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.exact_order

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.exact_linearExtensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.exact_linearExtensions

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.ledger_order_connected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.ledger_order_connected

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.ledger_of_order_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.ledger_of_order_path

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.order_step_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.order_step_physical

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.order_path_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.order_path_physical

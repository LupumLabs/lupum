import MinervaOrder.CommunicationLedger

/-!
# Exact diagnostic exchanges

An event's facts retain its identity. Prefix and suffix accumulation cannot hide
a fresh boundary's contribution. Physical diamonds alone do not imply equality.
-/

namespace MinervaOrder.CommunicationHistory

variable {O I B Name : Type*}

def Fact.boundary {C : Configuration O I B Name} : Fact C → Option B
  | .offer _ boundary => boundary
  | .lost _ boundary => some boundary

variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I]

namespace Configuration

variable (C : Configuration O I B Name)

def boundaryFacts (ledger : Ledger C) (boundary : Option B) : Ledger C :=
  ledger.filter fun fact => fact.boundary = boundary

omit [Fintype O] [Fintype I] in
private theorem boundaryFacts_union (left right : Ledger C) (boundary : Option B) :
    C.boundaryFacts (left ∪ right) boundary =
      C.boundaryFacts left boundary ∪ C.boundaryFacts right boundary := by
  simp [boundaryFacts, Finset.filter_union]

private theorem delta_boundary {done : Finset B} {event : B} {fact : Fact C}
    (member : fact ∈ C.delta done event) : fact.boundary = some event := by
  cases fact with
  | offer u boundary => exact (C.mem_delta_offer done event u boundary).mp member |>.1
  | lost u boundary =>
      exact congrArg some ((C.mem_delta_loss done event u boundary).mp member).1

private theorem boundaryFacts_delta (done : Finset B) (event : B) (boundary : Option B) :
    C.boundaryFacts (C.delta done event) boundary =
      if boundary = some event then C.delta done event else ∅ := by
  ext fact
  by_cases same : boundary = some event
  · subst boundary
    simp only [boundaryFacts, Finset.mem_filter, ite_true]
    exact and_iff_left_of_imp (C.delta_boundary)
  · simp only [boundaryFacts, Finset.mem_filter, if_neg same, Finset.notMem_empty, iff_false,
      not_and]
    exact fun member equal => same (equal.symm.trans (C.delta_boundary member))

private theorem boundaryFacts_initial (event : B) :
    C.boundaryFacts C.initialLedger (some event) = ∅ := by
  ext fact
  cases fact with
  | offer u stamp => cases stamp <;> simp [boundaryFacts, Fact.boundary, C.mem_initial_offer]
  | lost u stamp => simp [boundaryFacts, C.no_initial_loss]

theorem replay_boundary_unchanged {word : List B} {start finish : Finset B × Ledger C}
    (replayed : C.replay word start = some finish) (event : B) (absent : event ∉ word) :
    C.boundaryFacts finish.2 (some event) = C.boundaryFacts start.2 (some event) := by
  induction word generalizing start with
  | nil => exact congrArg (fun q => C.boundaryFacts q.2 (some event)) (Option.some.inj replayed).symm
  | cons first rest ih =>
      by_cases enabled : C.Enabled start.1 first
      · simp only [replay, if_pos enabled] at replayed
        rw [ih replayed (fun member => absent (List.mem_cons_of_mem first member))]
        have distinct : event ≠ first := fun same => absent (by simp [same])
        simp [update, C.boundaryFacts_union, C.boundaryFacts_delta, distinct]
      · simp [replay, enabled] at replayed

theorem replay_boundary_fresh {word : List B} {done : Finset B} {ledger : Ledger C}
    (replayed : C.replay word C.initial = some (done, ledger)) (event : B)
    (absent : event ∉ word) : C.boundaryFacts ledger (some event) = ∅ := by
  rw [C.replay_boundary_unchanged replayed event absent]
  exact C.boundaryFacts_initial event

def exchangeDelta (done : Finset B) (first second : B) : Ledger C :=
  C.delta done first ∪ C.delta (insert first done) second

def LedgerCommutes (done : Finset B) (first second : B) : Prop :=
  C.exchangeDelta done first second = C.exchangeDelta done second first

instance (done : Finset B) (first second : B) : Decidable (C.LedgerCommutes done first second) :=
  inferInstanceAs (Decidable (_ = _))

theorem ledgerCommutes_iff (done : Finset B) {first second : B} (distinct : first ≠ second) :
    C.LedgerCommutes done first second ↔
      C.delta done first = C.delta (insert second done) first ∧
      C.delta (insert first done) second = C.delta done second := by
  constructor
  · intro equal
    have left := congrArg (fun ledger => C.boundaryFacts ledger (some first)) equal
    have right := congrArg (fun ledger => C.boundaryFacts ledger (some second)) equal
    exact ⟨by simpa [exchangeDelta, C.boundaryFacts_union, C.boundaryFacts_delta, distinct] using left,
      by simpa [exchangeDelta, C.boundaryFacts_union, C.boundaryFacts_delta, Ne.symm distinct] using right⟩
  · rintro ⟨left, right⟩
    simp [LedgerCommutes, exchangeDelta, left, right, Finset.union_comm]

theorem replay_exchange {done : Finset B} {first second : B}
    (left : C.Enabled done first) (right : C.Enabled done second) (distinct : first ≠ second)
    (commutes : C.LedgerCommutes done first second) (ledger : Ledger C) (suffix : List B) :
    C.replay (first :: second :: suffix) (done, ledger) =
      C.replay (second :: first :: suffix) (done, ledger) := by
  obtain ⟨after_left, after_right, same⟩ := C.enabled_diamond left right distinct
  simp only [replay, if_pos left, if_pos right, if_pos after_left, if_pos after_right]
  have records : C.update (insert first done) (C.update done ledger first) second =
      C.update (insert second done) (C.update done ledger second) first := by
    simpa only [update, Finset.union_assoc, exchangeDelta] using congrArg (ledger ∪ ·) commutes
  rw [same, records]

theorem replay_exchange_iff {pre suffix : List B} {first second : B}
    {leftState rightState : Finset B × Ledger C}
    (left : C.replay (pre ++ first :: second :: suffix) C.initial = some leftState)
    (right : C.replay (pre ++ second :: first :: suffix) C.initial = some rightState) :
    leftState.2 = rightState.2 ↔ C.LedgerCommutes pre.toFinset first second := by
  rw [C.replay_append] at left right
  cases before : C.replay pre C.initial with
  | none => simp [before] at left
  | some state =>
      obtain ⟨done, ledger⟩ := state
      have done_eq : done = pre.toFinset := by
        simpa only [initial, Finset.empty_union] using C.replay_done before
      subst done
      simp only [before, Option.bind_some] at left right
      have first_enabled : C.Enabled pre.toFinset first := by
        by_contra absent
        simp [replay, absent] at left
      have second_enabled : C.Enabled pre.toFinset second := by
        by_contra absent
        simp [replay, absent] at right
      have after_first : C.Enabled (insert first pre.toFinset) second := by
        by_contra absent
        simp [replay, first_enabled, absent] at left
      have distinct : first ≠ second := by
        intro same
        exact after_first.1 (same ▸ Finset.mem_insert_self first pre.toFinset)
      constructor
      · intro equal
        obtain ⟨_, after_second, _⟩ := C.enabled_diamond first_enabled second_enabled distinct
        simp only [replay, if_pos first_enabled, if_pos second_enabled,
          if_pos after_first, if_pos after_second] at left right
        have absent_first : first ∉ suffix := fun member =>
          (C.replay_fresh left).2 first member (by simp)
        have absent_second : second ∉ suffix := fun member =>
          (C.replay_fresh left).2 second member (by simp)
        have prefix_first := C.replay_boundary_fresh before first
          (fun member => first_enabled.1 (List.mem_toFinset.mpr member))
        have prefix_second := C.replay_boundary_fresh before second
          (fun member => second_enabled.1 (List.mem_toFinset.mpr member))
        apply (C.ledgerCommutes_iff pre.toFinset distinct).mpr
        constructor
        · have same := congrArg (fun h => C.boundaryFacts h (some first)) equal
          rw [C.replay_boundary_unchanged left first absent_first,
            C.replay_boundary_unchanged right first absent_first] at same
          simpa [update, C.boundaryFacts_union, C.boundaryFacts_delta, prefix_first, distinct] using same
        · have same := congrArg (fun h => C.boundaryFacts h (some second)) equal
          rw [C.replay_boundary_unchanged left second absent_second,
            C.replay_boundary_unchanged right second absent_second] at same
          simpa [update, C.boundaryFacts_union, C.boundaryFacts_delta, prefix_second, Ne.symm distinct] using same
      · intro commutes
        have same := C.replay_exchange first_enabled second_enabled distinct commutes ledger suffix
        rw [left, right] at same
        exact congrArg Prod.snd (Option.some.inj same)

def Neutral (event : B) : Prop :=
  C.selected event = none ∧ ∀ endpoint, C.endpointBirth endpoint ≠ some event

instance (event : B) : Decidable (C.Neutral event) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem neutral_available {event : B} (neutral : C.Neutral event) (done : Finset B) :
    C.available (insert event done) = C.available done := by
  have birth_same (birth : Option B) (absent : birth ≠ some event) :
      born (insert event done) birth ↔ born done birth := by
    cases birth with
    | none => rfl
    | some b =>
        have distinct : b ≠ event := fun same => absent (congrArg some same)
        simp [born, distinct]
  have outputs (o : O) : C.activeOutput (insert event done) o ↔ C.activeOutput done o := by
    rw [activeOutput, activeOutput, birth_same (C.outputBirth o) (neutral.2 (.inl o))]
    simp [neutral.1]
  have inputs (i : I) : C.activeInput (insert event done) i ↔ C.activeInput done i := by
    rw [activeInput, activeInput, birth_same (C.inputBirth i) (neutral.2 (.inr i))]
    simp [neutral.1]
  ext opportunity
  cases opportunity with
  | pair o i => simp [Available, pairAvailable, outputs, inputs]
  | site endpoint => cases endpoint <;> simp [Available, pairAvailable, outputs, inputs]

theorem neutral_delta {event : B} (neutral : C.Neutral event) (done : Finset B) :
    C.delta done event = ∅ := by
  simp [delta, C.neutral_available neutral done]

theorem neutral_commutes {event : B} (neutral : C.Neutral event) (done : Finset B) (other : B) :
    C.LedgerCommutes done event other := by
  have equal : C.delta (insert event done) other = C.delta done other := by
    simp [delta, Finset.insert_comm other event, C.neutral_available neutral]
  simp [LedgerCommutes, exchangeDelta, C.neutral_delta neutral, equal]

theorem communications_do_not_commute {done : Finset B} {first second : B}
    {o p : O} {i j : I} (left : C.Enabled done first) (right : C.Enabled done second)
    (distinct : first ≠ second) (selected_left : C.selected first = some (o, i))
    (selected_right : C.selected second = some (p, j)) (same : C.outputSubject o = C.inputSubject j) :
    ¬C.LedgerCommutes done first second := by
  have different_inputs : i ≠ j := by
    intro equal
    subst j
    exact distinct (C.input_once first second o p i selected_left selected_right)
  have available_left : C.pairAvailable done o i := by simpa [selected_left] using left.2.2
  have available_right : C.pairAvailable done p j := by simpa [selected_right] using right.2.2
  have available : Opportunity.pair o j ∈ C.available done :=
    (C.mem_available _ _).mpr ⟨available_left.1, available_right.2.1, same⟩
  have gone_left : Opportunity.pair o j ∉ C.available (insert first done) := by
    intro member
    exact C.consumed_output_inactive _ (Finset.mem_insert_self _ _) selected_left
      ((C.mem_available _ _).mp member).1
  have gone_right : Opportunity.pair o j ∉ C.available (insert second done) := by
    intro member
    exact C.consumed_input_inactive _ (Finset.mem_insert_self _ _) selected_right
      ((C.mem_available _ _).mp member).2.1
  have not_consumed : Opportunity.pair o j ∉ C.consumed first := by
    simp [consumed, selected_left, Ne.symm different_inputs]
  have lost : Fact.lost (.pair o j) first ∈ C.delta done first :=
    (C.mem_delta_loss _ _ _ _).mpr ⟨rfl, available, gone_left, not_consumed⟩
  intro commutes
  rw [(C.ledgerCommutes_iff done distinct).mp commutes |>.1] at lost
  exact gone_right ((C.mem_delta_loss _ _ _ _).mp lost).2.1

end Configuration

end MinervaOrder.CommunicationHistory

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.replay_boundary_unchanged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.replay_boundary_unchanged

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.replay_boundary_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.replay_boundary_fresh

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.ledgerCommutes_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.ledgerCommutes_iff

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.replay_exchange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.replay_exchange

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.replay_exchange_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.replay_exchange_iff

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.neutral_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.neutral_available

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.neutral_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.neutral_delta

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.neutral_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.neutral_commutes

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.communications_do_not_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.communications_do_not_commute

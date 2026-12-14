import MinervaOrder.CommunicationExchange

/-!
# Single-channel exact exchanges

Reachable cuts exclude consumption before birth. Silent activations commute
only within one polarity, with the first-support Site boundary fixed.
-/

namespace MinervaOrder.CommunicationHistory.Configuration

variable {O I B Name : Type*}
variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I]
variable (C : Configuration O I B Name)

private theorem replay_predecessors_closed {word : List B} {done : Finset B} {ledger : Ledger C}
    (replayed : C.replay word C.initial = some (done, ledger)) {before after : B}
    (executed : after ∈ done) (edge : before ∈ C.predecessors after) : before ∈ done := by
  have done_eq : done = word.toFinset := by
    simpa only [initial, Finset.empty_union] using C.replay_done replayed
  subst done
  have legal : (C.replay word C.initial).isSome := by simp [replayed]
  have ordered := (C.replay_isSome_iff word ∅ C.initialLedger).mp legal |>.2.2
  rcases ordered after (List.mem_toFinset.mp executed) before edge with absent | earlier
  · simp at absent
  · apply List.mem_toFinset.mpr
    apply List.idxOf_lt_length_iff.mp
    exact lt_of_lt_of_le earlier List.idxOf_le_length

private theorem replay_physicalBefore_closed {word : List B} {done : Finset B} {ledger : Ledger C}
    (replayed : C.replay word C.initial = some (done, ledger)) {before after : B}
    (edge : C.PhysicalBefore before after) (executed : after ∈ done) : before ∈ done := by
  induction edge with
  | single edge => exact C.replay_predecessors_closed replayed executed edge
  | tail earlier edge ih => exact ih (C.replay_predecessors_closed replayed executed edge)

private theorem fresh_birth_unconsumed {word : List B} {done : Finset B} {ledger : Ledger C}
    (replayed : C.replay word C.initial = some (done, ledger)) {event : B} {endpoint : O ⊕ I}
    (fresh : event ∉ done) (birth : C.endpointBirth endpoint = some event) :
    ∀ consumer ∈ done, ¬C.ConsumesEndpoint consumer endpoint := by
  intro consumer executed consumed
  exact fresh (C.replay_physicalBefore_closed replayed (C.consumed_birth_precedes birth consumed) executed)

private theorem silent_birth_active {word : List B} {done : Finset B} {ledger : Ledger C}
    (replayed : C.replay word C.initial = some (done, ledger)) {event : B} {endpoint : O ⊕ I}
    (fresh : event ∉ done) (birth : C.endpointBirth endpoint = some event)
    (silent : C.selected event = none) : C.activeEndpoint (insert event done) endpoint := by
  rw [C.activeEndpoint_iff]
  refine ⟨by simp [birth, born], ?_⟩
  intro consumer executed consumed
  rcases Finset.mem_insert.mp executed with rfl | executed
  · cases endpoint <;> simp [ConsumesEndpoint, silent] at consumed
  · exact C.fresh_birth_unconsumed replayed fresh birth consumer executed consumed

omit [DecidableEq O] [DecidableEq I] [DecidableEq Name] [Fintype O] [Fintype I] in
private theorem silent_preserves_active {done : Finset B} {event : B} {endpoint : O ⊕ I}
    (silent : C.selected event = none) (active : C.activeEndpoint done endpoint) :
    C.activeEndpoint (insert event done) endpoint := by
  rw [C.activeEndpoint_iff] at active ⊢
  constructor
  · cases birth : C.endpointBirth endpoint with
    | none => trivial
    | some birth =>
      exact Finset.mem_insert_of_mem (by simpa [Configuration.born, birth] using active.1)
  · intro consumer executed consumed
    rcases Finset.mem_insert.mp executed with rfl | executed
    · cases endpoint <;> simp [ConsumesEndpoint, silent] at consumed
    · exact active.2 consumer executed consumed

omit [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name] [Fintype O] [Fintype I] in
private theorem enabled_consumed_active {done : Finset B} {event : B} {endpoint : O ⊕ I}
    (enabled : C.Enabled done event) (consumed : C.ConsumesEndpoint event endpoint) :
    C.activeEndpoint done endpoint := by
  cases selected : C.selected event with
  | none => cases endpoint <;> simp [ConsumesEndpoint, selected] at consumed
  | some pair =>
    obtain ⟨o, i⟩ := pair
    have available : C.pairAvailable done o i := by simpa [selected] using enabled.2.2
    cases endpoint with
    | inl p =>
      have same : o = p := by simpa [ConsumesEndpoint, selected] using consumed
      exact same ▸ available.1
    | inr j =>
      have same : i = j := by simpa [ConsumesEndpoint, selected] using consumed
      exact same ▸ available.2.1

private theorem pair_birth_consumption_obstruction {done : Finset B} {first second : B}
    {o : O} {i : I} (fresh : first ∉ done) (distinct : first ≠ second)
    (birth : C.outputBirth o = some first ∨ C.inputBirth i = some first)
    (available : C.pairAvailable (insert first done) o i)
    (death : C.ConsumesEndpoint second (.inl o) ∨ C.ConsumesEndpoint second (.inr i)) :
    ¬C.LedgerCommutes done first second := by
  have absent : ¬C.pairAvailable done o i := by
    intro present
    rcases birth with born | born
    · exact fresh (by simpa [Configuration.born, born] using present.1.1)
    · exact fresh (by simpa [Configuration.born, born] using present.2.1.1)
  have offered : Fact.offer (.pair o i) (some first) ∈ C.delta done first :=
    (C.mem_delta_offer _ _ _ _).mpr ⟨rfl, (C.mem_available _ _).mpr available,
      fun present => absent ((C.mem_available _ _).mp present)⟩
  have gone : ¬C.pairAvailable (insert first (insert second done)) o i := by
    intro present
    rcases death with consumed | consumed
    · exact present.1.2 second (by simp) consumed
    · exact present.2.1.2 second (by simp) consumed
  intro commutes
  rw [(C.ledgerCommutes_iff done distinct).mp commutes |>.1] at offered
  exact gone ((C.mem_available _ _).mp ((C.mem_delta_offer _ _ _ _).mp offered).2.1)

theorem silent_birth_consumption_do_not_commute
    {word : List B} {done : Finset B} {ledger : Ledger C} {first second : B}
    {newborn consumed : O ⊕ I}
    (replayed : C.replay word C.initial = some (done, ledger))
    (left : C.Enabled done first) (right : C.Enabled done second) (distinct : first ≠ second)
    (silent : C.selected first = none) (birth : C.endpointBirth newborn = some first)
    (partners : C.Partners newborn consumed) (death : C.ConsumesEndpoint second consumed) :
    ¬C.LedgerCommutes done first second := by
  have new_active := C.silent_birth_active replayed left.1 birth silent
  have old_active := C.silent_preserves_active silent (C.enabled_consumed_active right death)
  cases newborn with
  | inl o =>
    cases consumed with
    | inl p => cases partners
    | inr i =>
      exact C.pair_birth_consumption_obstruction left.1 distinct (Or.inl birth)
        ⟨new_active, old_active, partners⟩ (Or.inr death)
  | inr i =>
    cases consumed with
    | inl o =>
      exact C.pair_birth_consumption_obstruction left.1 distinct (Or.inr birth)
        ⟨old_active, new_active, partners⟩ (Or.inl death)
    | inr j => cases partners

theorem opposite_births_do_not_commute
    {word : List B} {done : Finset B} {ledger : Ledger C} {first second : B} {o : O} {i : I}
    (replayed : C.replay word C.initial = some (done, ledger))
    (left : C.Enabled done first) (right : C.Enabled done second) (distinct : first ≠ second)
    (silent_left : C.selected first = none) (silent_right : C.selected second = none)
    (output_birth : C.outputBirth o = some first) (input_birth : C.inputBirth i = some second)
    (partners : C.outputSubject o = C.inputSubject i) : ¬C.LedgerCommutes done first second := by
  have output_active : C.activeOutput (insert first (insert second done)) o := by
    rw [Finset.insert_comm]
    exact C.silent_preserves_active silent_right
      (C.silent_birth_active replayed left.1 (endpoint := .inl o) output_birth silent_left)
  have input_active : C.activeInput (insert first (insert second done)) i :=
    C.silent_preserves_active silent_left
      (C.silent_birth_active replayed right.1 (endpoint := .inr i) input_birth silent_right)
  have available : C.pairAvailable (insert first (insert second done)) o i :=
    ⟨output_active, input_active, partners⟩
  have absent_output : ¬C.pairAvailable (insert second done) o i := by
    intro present
    have born : first ∈ insert second done := by
      simpa [Configuration.born, output_birth] using present.1.1
    exact (by simpa [distinct] using left.1 : first ∉ insert second done) born
  have absent_input : ¬C.pairAvailable (insert first done) o i := by
    intro present
    have born : second ∈ insert first done := by
      simpa [Configuration.born, input_birth] using present.2.1.1
    exact (by simpa [Ne.symm distinct] using right.1 : second ∉ insert first done) born
  have offered : Fact.offer (.pair o i) (some first) ∈ C.delta (insert second done) first :=
    (C.mem_delta_offer _ _ _ _).mpr ⟨rfl, (C.mem_available _ _).mpr available,
      fun present => absent_output ((C.mem_available _ _).mp present)⟩
  intro commutes
  rw [← (C.ledgerCommutes_iff done distinct).mp commutes |>.1] at offered
  exact absent_input ((C.mem_available _ _).mp ((C.mem_delta_offer _ _ _ _).mp offered).2.1)

private theorem silent_active_iff {word : List B} {done : Finset B} {ledger : Ledger C}
    {event : B} (replayed : C.replay word C.initial = some (done, ledger))
    (fresh : event ∉ done) (silent : C.selected event = none) (endpoint : O ⊕ I) :
    C.activeEndpoint (insert event done) endpoint ↔
      C.activeEndpoint done endpoint ∨ C.endpointBirth endpoint = some event := by
  constructor
  · intro active
    rw [C.activeEndpoint_iff] at active
    by_cases birth : C.endpointBirth endpoint = some event
    · exact Or.inr birth
    · left
      rw [C.activeEndpoint_iff]
      refine ⟨?_, fun consumer member => active.2 consumer (Finset.mem_insert_of_mem member)⟩
      cases born : C.endpointBirth endpoint with
      | none => trivial
      | some b =>
        have distinct : b ≠ event := fun same => birth (born.trans (congrArg some same))
        simpa [Configuration.born, born, distinct] using active.1
  · rintro (active | birth)
    · exact C.silent_preserves_active silent active
    · exact C.silent_birth_active replayed fresh birth silent

private theorem silent_available_mono {done : Finset B} {event : B}
    (silent : C.selected event = none) : C.available done ⊆ C.available (insert event done) := by
  intro opportunity member
  have pair (o : O) (i : I) (available : C.pairAvailable done o i) :
      C.pairAvailable (insert event done) o i :=
    ⟨C.silent_preserves_active silent (endpoint := .inl o) available.1,
      C.silent_preserves_active silent (endpoint := .inr i) available.2.1, available.2.2⟩
  rw [C.mem_available] at member ⊢
  cases opportunity with
  | pair o i => exact pair o i member
  | site endpoint =>
    cases endpoint with
    | inl o => obtain ⟨i, available⟩ := member; exact ⟨i, pair o i available⟩
    | inr i => obtain ⟨o, available⟩ := member; exact ⟨o, pair o i available⟩

private theorem silent_no_loss {done : Finset B} {event : B} (silent : C.selected event = none)
    (opportunity : Opportunity C) (stamp : B) : Fact.lost opportunity stamp ∉ C.delta done event := by
  intro lost
  obtain ⟨_, available, gone, _⟩ := (C.mem_delta_loss _ _ _ _).mp lost
  exact gone (C.silent_available_mono silent available)

def OutputActivation (event : B) : Prop :=
  C.selected event = none ∧ (∃ o, C.outputBirth o = some event) ∧
    ∀ i, C.inputBirth i ≠ some event

instance (event : B) : Decidable (C.OutputActivation event) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem output_activation_offer {word : List B} {done : Finset B} {ledger : Ledger C}
    {event : B} (replayed : C.replay word C.initial = some (done, ledger))
    (fresh : event ∉ done) (activation : C.OutputActivation event)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (opportunity : Opportunity C) (stamp : Option B) :
    Fact.offer opportunity stamp ∈ C.delta done event ↔ stamp = some event ∧
      match opportunity with
      | .pair o i => C.outputBirth o = some event ∧ C.activeInput done i
      | .site (.inl o) => C.outputBirth o = some event ∧ ∃ i, C.activeInput done i
      | .site (.inr i) => C.activeInput done i ∧ ¬∃ o, C.activeOutput done o := by
  have outputs (o : O) : C.activeOutput (insert event done) o ↔
      C.activeOutput done o ∨ C.outputBirth o = some event :=
    C.silent_active_iff replayed fresh activation.1 (.inl o)
  have inputs (i : I) : C.activeInput (insert event done) i ↔ C.activeInput done i := by
    simpa [endpointBirth, activeEndpoint, activation.2.2 i] using
      C.silent_active_iff replayed fresh activation.1 (.inr i)
  have disjoint (o : O) (active : C.activeOutput done o) : C.outputBirth o ≠ some event := by
    intro birth
    exact fresh (by simpa [Configuration.born, birth] using active.1)
  have output_exists : ∃ o, C.activeOutput (insert event done) o := by
    obtain ⟨o, birth⟩ := activation.2.1
    exact ⟨o, (outputs o).mpr (Or.inr birth)⟩
  rw [C.mem_delta_offer]
  simp only [C.mem_available]
  cases opportunity with
  | pair o i =>
    simp only [Available, pairAvailable, outputs, inputs]
    grind
  | site endpoint =>
    cases endpoint with
    | inl o =>
      simp only [Available, pairAvailable, outputs, inputs, exists_and_left]
      grind
    | inr i =>
      simp only [Available, pairAvailable, inputs]
      grind

private theorem output_delta_unchanged {word : List B} {done : Finset B} {ledger : Ledger C}
    {first second : B} (replayed : C.replay word C.initial = some (done, ledger))
    (left : C.Enabled done first) (right : C.Enabled done second) (distinct : first ≠ second)
    (first_activation : C.OutputActivation first) (second_activation : C.OutputActivation second)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (guard : (∃ o, C.activeOutput done o) ∨ ¬∃ i, C.activeInput done i) :
    C.delta done first = C.delta (insert second done) first := by
  have replay_second : C.replay (word ++ [second]) C.initial =
      some (insert second done, C.update done ledger second) := by
    simp [C.replay_append, replayed, replay, right]
  have fresh : first ∉ insert second done := by simp [distinct, left.1]
  have inputs (i : I) : C.activeInput (insert second done) i ↔ C.activeInput done i := by
    simpa [endpointBirth, activeEndpoint, second_activation.2.2 i] using
      C.silent_active_iff replayed right.1 second_activation.1 (.inr i)
  have output_exists : ∃ o, C.activeOutput (insert second done) o := by
    obtain ⟨o, birth⟩ := second_activation.2.1
    exact ⟨o, C.silent_birth_active replayed right.1 (endpoint := .inl o) birth second_activation.1⟩
  ext fact
  cases fact with
  | lost opportunity stamp => simp [C.silent_no_loss first_activation.1]
  | offer opportunity stamp =>
    rw [C.output_activation_offer replayed left.1 first_activation channel,
      C.output_activation_offer replay_second fresh first_activation channel]
    cases opportunity with
    | pair o i => simp [inputs]
    | site endpoint =>
      cases endpoint with
      | inl o => simp [inputs]
      | inr i => simp only [inputs]; grind

theorem output_activations_commute_iff {word : List B} {done : Finset B} {ledger : Ledger C}
    {first second : B} (replayed : C.replay word C.initial = some (done, ledger))
    (left : C.Enabled done first) (right : C.Enabled done second) (distinct : first ≠ second)
    (first_activation : C.OutputActivation first) (second_activation : C.OutputActivation second)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    C.LedgerCommutes done first second ↔
      (∃ o, C.activeOutput done o) ∨ ¬∃ i, C.activeInput done i := by
  constructor
  · intro commutes
    by_contra guard
    have no_outputs : ¬∃ o, C.activeOutput done o := fun yes => guard (Or.inl yes)
    obtain ⟨i, active⟩ : ∃ i, C.activeInput done i := by
      by_contra no_inputs
      exact guard (Or.inr no_inputs)
    have offered : Fact.offer (.site (.inr i)) (some first) ∈ C.delta done first :=
      (C.output_activation_offer replayed left.1 first_activation channel _ _).mpr
        ⟨rfl, active, no_outputs⟩
    rw [(C.ledgerCommutes_iff done distinct).mp commutes |>.1] at offered
    have replay_second : C.replay (word ++ [second]) C.initial =
        some (insert second done, C.update done ledger second) := by
      simp [C.replay_append, replayed, replay, right]
    have fresh : first ∉ insert second done := by simp [distinct, left.1]
    have no_after := (C.output_activation_offer replay_second fresh first_activation channel _ _).mp offered |>.2.2
    obtain ⟨o, birth⟩ := second_activation.2.1
    exact no_after ⟨o, C.silent_birth_active replayed right.1 (endpoint := .inl o) birth second_activation.1⟩
  · intro guard
    exact (C.ledgerCommutes_iff done distinct).mpr
      ⟨C.output_delta_unchanged replayed left right distinct first_activation second_activation channel guard,
        (C.output_delta_unchanged replayed right left (Ne.symm distinct)
          second_activation first_activation channel guard).symm⟩

def InputActivation (event : B) : Prop :=
  C.selected event = none ∧ (∃ i, C.inputBirth i = some event) ∧
    ∀ o, C.outputBirth o ≠ some event

instance (event : B) : Decidable (C.InputActivation event) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem input_activation_offer {word : List B} {done : Finset B} {ledger : Ledger C}
    {event : B} (replayed : C.replay word C.initial = some (done, ledger))
    (fresh : event ∉ done) (activation : C.InputActivation event)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (opportunity : Opportunity C) (stamp : Option B) :
    Fact.offer opportunity stamp ∈ C.delta done event ↔ stamp = some event ∧
      match opportunity with
      | .pair o i => C.inputBirth i = some event ∧ C.activeOutput done o
      | .site (.inr i) => C.inputBirth i = some event ∧ ∃ o, C.activeOutput done o
      | .site (.inl o) => C.activeOutput done o ∧ ¬∃ i, C.activeInput done i := by
  have inputs (i : I) : C.activeInput (insert event done) i ↔
      C.activeInput done i ∨ C.inputBirth i = some event :=
    C.silent_active_iff replayed fresh activation.1 (.inr i)
  have outputs (o : O) : C.activeOutput (insert event done) o ↔ C.activeOutput done o := by
    simpa [endpointBirth, activeEndpoint, activation.2.2 o] using
      C.silent_active_iff replayed fresh activation.1 (.inl o)
  have disjoint (i : I) (active : C.activeInput done i) : C.inputBirth i ≠ some event := by
    intro birth
    exact fresh (by simpa [Configuration.born, birth] using active.1)
  have input_exists : ∃ i, C.activeInput (insert event done) i := by
    obtain ⟨i, birth⟩ := activation.2.1
    exact ⟨i, (inputs i).mpr (Or.inr birth)⟩
  rw [C.mem_delta_offer]
  simp only [C.mem_available]
  cases opportunity with
  | pair o i =>
    simp only [Available, pairAvailable, inputs, outputs]
    grind
  | site endpoint =>
    cases endpoint with
    | inr i =>
      simp only [Available, pairAvailable, inputs, outputs]
      grind
    | inl o =>
      simp only [Available, pairAvailable, outputs]
      grind

private theorem input_delta_unchanged {word : List B} {done : Finset B} {ledger : Ledger C}
    {first second : B} (replayed : C.replay word C.initial = some (done, ledger))
    (left : C.Enabled done first) (right : C.Enabled done second) (distinct : first ≠ second)
    (first_activation : C.InputActivation first) (second_activation : C.InputActivation second)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (guard : (∃ i, C.activeInput done i) ∨ ¬∃ o, C.activeOutput done o) :
    C.delta done first = C.delta (insert second done) first := by
  have replay_second : C.replay (word ++ [second]) C.initial =
      some (insert second done, C.update done ledger second) := by
    simp [C.replay_append, replayed, replay, right]
  have fresh : first ∉ insert second done := by simp [distinct, left.1]
  have outputs (o : O) : C.activeOutput (insert second done) o ↔ C.activeOutput done o := by
    simpa [endpointBirth, activeEndpoint, second_activation.2.2 o] using
      C.silent_active_iff replayed right.1 second_activation.1 (.inl o)
  have input_exists : ∃ i, C.activeInput (insert second done) i := by
    obtain ⟨i, birth⟩ := second_activation.2.1
    exact ⟨i, C.silent_birth_active replayed right.1 (endpoint := .inr i) birth second_activation.1⟩
  ext fact
  cases fact with
  | lost opportunity stamp => simp [C.silent_no_loss first_activation.1]
  | offer opportunity stamp =>
    rw [C.input_activation_offer replayed left.1 first_activation channel,
      C.input_activation_offer replay_second fresh first_activation channel]
    cases opportunity with
    | pair o i => simp [outputs]
    | site endpoint =>
      cases endpoint with
      | inr i => simp [outputs]
      | inl o => simp only [outputs]; grind

theorem input_activations_commute_iff {word : List B} {done : Finset B} {ledger : Ledger C}
    {first second : B} (replayed : C.replay word C.initial = some (done, ledger))
    (left : C.Enabled done first) (right : C.Enabled done second) (distinct : first ≠ second)
    (first_activation : C.InputActivation first) (second_activation : C.InputActivation second)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    C.LedgerCommutes done first second ↔
      (∃ i, C.activeInput done i) ∨ ¬∃ o, C.activeOutput done o := by
  constructor
  · intro commutes
    by_contra guard
    have no_inputs : ¬∃ i, C.activeInput done i := fun yes => guard (Or.inl yes)
    obtain ⟨o, active⟩ : ∃ o, C.activeOutput done o := by
      by_contra no_outputs
      exact guard (Or.inr no_outputs)
    have offered : Fact.offer (.site (.inl o)) (some first) ∈ C.delta done first :=
      (C.input_activation_offer replayed left.1 first_activation channel _ _).mpr
        ⟨rfl, active, no_inputs⟩
    rw [(C.ledgerCommutes_iff done distinct).mp commutes |>.1] at offered
    have replay_second : C.replay (word ++ [second]) C.initial =
        some (insert second done, C.update done ledger second) := by
      simp [C.replay_append, replayed, replay, right]
    have fresh : first ∉ insert second done := by simp [distinct, left.1]
    have no_after := (C.input_activation_offer replay_second fresh first_activation channel _ _).mp offered |>.2.2
    obtain ⟨i, birth⟩ := second_activation.2.1
    exact no_after ⟨i, C.silent_birth_active replayed right.1 (endpoint := .inr i) birth second_activation.1⟩
  · intro guard
    exact (C.ledgerCommutes_iff done distinct).mpr
      ⟨C.input_delta_unchanged replayed left right distinct first_activation second_activation channel guard,
        (C.input_delta_unchanged replayed right left (Ne.symm distinct)
          second_activation first_activation channel guard).symm⟩

omit [DecidableEq O] [DecidableEq I] [DecidableEq Name] in
private theorem silent_non_neutral_birth {event : B}
    (silent : C.selected event = none) (non_neutral : ¬C.Neutral event) :
    ∃ endpoint, C.endpointBirth endpoint = some event := by
  by_contra absent
  exact non_neutral ⟨silent, fun endpoint birth => absent ⟨endpoint, birth⟩⟩

private theorem communication_silent_obstruction
    {word : List B} {done : Finset B} {ledger : Ledger C} {first second : B} {o : O} {i : I}
    (replayed : C.replay word C.initial = some (done, ledger))
    (left : C.Enabled done first) (right : C.Enabled done second) (distinct : first ≠ second)
    (communication : C.selected first = some (o, i)) (silent : C.selected second = none)
    (non_neutral : ¬C.Neutral second) (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    ¬C.LedgerCommutes done first second := by
  obtain ⟨endpoint, birth⟩ := C.silent_non_neutral_birth silent non_neutral
  intro commutes
  have reverse : C.LedgerCommutes done second first := Eq.symm commutes
  cases endpoint with
  | inl p =>
    exact C.silent_birth_consumption_do_not_commute replayed right left (Ne.symm distinct)
      silent birth (consumed := .inr i) (channel p i) (by simp [ConsumesEndpoint, communication]) reverse
  | inr j =>
    exact C.silent_birth_consumption_do_not_commute replayed right left (Ne.symm distinct)
      silent birth (consumed := .inl o) (channel o j) (by simp [ConsumesEndpoint, communication]) reverse

private theorem silent_commutation_kinds
    {word : List B} {done : Finset B} {ledger : Ledger C} {first second : B}
    (replayed : C.replay word C.initial = some (done, ledger))
    (left : C.Enabled done first) (right : C.Enabled done second) (distinct : first ≠ second)
    (silent_left : C.selected first = none) (silent_right : C.selected second = none)
    (non_neutral_left : ¬C.Neutral first) (non_neutral_right : ¬C.Neutral second)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (commutes : C.LedgerCommutes done first second) :
    (C.OutputActivation first ∧ C.OutputActivation second) ∨
      (C.InputActivation first ∧ C.InputActivation second) := by
  have forward (o : O) (i : I) (birth : C.outputBirth o = some first) :
      C.inputBirth i ≠ some second := fun other =>
    C.opposite_births_do_not_commute replayed left right distinct silent_left silent_right
      birth other (channel o i) commutes
  have backward (o : O) (i : I) (birth : C.outputBirth o = some second) :
      C.inputBirth i ≠ some first := fun other =>
    C.opposite_births_do_not_commute replayed right left (Ne.symm distinct) silent_right silent_left
      birth other (channel o i) (Eq.symm commutes)
  obtain ⟨first_birth, birth_first⟩ := C.silent_non_neutral_birth silent_left non_neutral_left
  obtain ⟨second_birth, birth_second⟩ := C.silent_non_neutral_birth silent_right non_neutral_right
  cases first_birth with
  | inl o =>
    have no_input_second := fun i => forward o i birth_first
    cases second_birth with
    | inl p =>
      exact Or.inl ⟨⟨silent_left, ⟨o, birth_first⟩, fun i => backward p i birth_second⟩,
        ⟨silent_right, ⟨p, birth_second⟩, no_input_second⟩⟩
    | inr i => exact False.elim (no_input_second i birth_second)
  | inr i =>
    have no_output_second := fun o birth => backward o i birth birth_first
    cases second_birth with
    | inl o => exact False.elim (no_output_second o birth_second)
    | inr j =>
      exact Or.inr ⟨⟨silent_left, ⟨i, birth_first⟩, fun o birth => forward o j birth birth_second⟩,
        ⟨silent_right, ⟨j, birth_second⟩, no_output_second⟩⟩

def SingleChannelExchangeRule (done : Finset B) (first second : B) : Prop :=
  C.Neutral first ∨ C.Neutral second ∨
      (C.OutputActivation first ∧ C.OutputActivation second ∧
        ((∃ o, C.activeOutput done o) ∨ ¬∃ i, C.activeInput done i)) ∨
      (C.InputActivation first ∧ C.InputActivation second ∧
        ((∃ i, C.activeInput done i) ∨ ¬∃ o, C.activeOutput done o))

instance (done : Finset B) (first second : B) : Decidable (C.SingleChannelExchangeRule done first second) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

theorem single_channel_commutation_iff
    {word : List B} {done : Finset B} {ledger : Ledger C} {first second : B}
    (replayed : C.replay word C.initial = some (done, ledger))
    (left : C.Enabled done first) (right : C.Enabled done second) (distinct : first ≠ second)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    C.LedgerCommutes done first second ↔
      C.SingleChannelExchangeRule done first second := by
  unfold SingleChannelExchangeRule
  constructor
  · intro commutes
    by_cases neutral_left : C.Neutral first
    · exact Or.inl neutral_left
    by_cases neutral_right : C.Neutral second
    · exact Or.inr (Or.inl neutral_right)
    right; right
    cases selected_left : C.selected first with
    | none =>
      cases selected_right : C.selected second with
      | none =>
        rcases C.silent_commutation_kinds replayed left right distinct selected_left selected_right
            neutral_left neutral_right channel commutes with ⟨first_kind, second_kind⟩ | ⟨first_kind, second_kind⟩
        · exact Or.inl ⟨first_kind, second_kind,
            (C.output_activations_commute_iff replayed left right distinct first_kind second_kind channel).mp commutes⟩
        · exact Or.inr ⟨first_kind, second_kind,
            (C.input_activations_commute_iff replayed left right distinct first_kind second_kind channel).mp commutes⟩
      | some pair =>
        obtain ⟨o, i⟩ := pair
        exact False.elim (C.communication_silent_obstruction replayed right left (Ne.symm distinct)
          selected_right selected_left neutral_left channel (Eq.symm commutes))
    | some pair =>
      obtain ⟨o, i⟩ := pair
      cases selected_right : C.selected second with
      | none =>
        exact False.elim (C.communication_silent_obstruction replayed left right distinct
          selected_left selected_right neutral_right channel commutes)
      | some pair =>
        obtain ⟨p, j⟩ := pair
        exact False.elim (C.communications_do_not_commute left right distinct selected_left selected_right
          (channel o j) commutes)
  · rintro (neutral | neutral | ⟨first_kind, second_kind, guard⟩ | ⟨first_kind, second_kind, guard⟩)
    · exact C.neutral_commutes neutral done second
    · exact Eq.symm (C.neutral_commutes neutral done first)
    · exact (C.output_activations_commute_iff replayed left right distinct first_kind second_kind channel).mpr guard
    · exact (C.input_activations_commute_iff replayed left right distinct first_kind second_kind channel).mpr guard

theorem replay_single_channel_exchange_iff
    {pre suffix : List B} {first second : B} {leftState rightState : Finset B × Ledger C}
    (left : C.replay (pre ++ first :: second :: suffix) C.initial = some leftState)
    (right : C.replay (pre ++ second :: first :: suffix) C.initial = some rightState)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    leftState.2 = rightState.2 ↔ C.SingleChannelExchangeRule pre.toFinset first second := by
  rw [C.replay_exchange_iff left right]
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
    have distinct : first ≠ second := by
      intro same
      have no_duplicates := (C.replay_fresh left).1
      simp [same] at no_duplicates
    exact C.single_channel_commutation_iff before first_enabled second_enabled distinct channel

end MinervaOrder.CommunicationHistory.Configuration

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.silent_birth_consumption_do_not_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.silent_birth_consumption_do_not_commute

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.opposite_births_do_not_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.opposite_births_do_not_commute

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.output_activations_commute_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.output_activations_commute_iff

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.input_activations_commute_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.input_activations_commute_iff

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.single_channel_commutation_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.single_channel_commutation_iff

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.replay_single_channel_exchange_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.replay_single_channel_exchange_iff

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.output_activation_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.output_activation_offer

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.input_activation_offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.input_activation_offer

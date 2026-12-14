import MinervaOrder.CommunicationLedger

/-!
# Channel projections on original events

Endpoint subtypes restrict one subject. Every event and explicit prerequisite
survives projection; only the selected Pair is filtered. Local facts embed
without changing endpoint addresses or boundary identities.
-/

namespace MinervaOrder.CommunicationHistory.Configuration

variable {O I B Name : Type*}
variable [DecidableEq Name]
variable (C : Configuration O I B Name) (name : Name)

abbrev ChannelOutput := {o : O // C.outputSubject o = name}
abbrev ChannelInput := {i : I // C.inputSubject i = name}

def channelSelection (event : B) : Option (C.ChannelOutput name × C.ChannelInput name) :=
  match selected : C.selected event with
  | none => none
  | some (o, i) =>
    if same : C.outputSubject o = name then
      some (⟨o, same⟩, ⟨i, (C.complementary event o i selected).symm.trans same⟩)
    else none

theorem channelSelection_some (event : B) (o : C.ChannelOutput name) (i : C.ChannelInput name) :
    C.channelSelection name event = some (o, i) ↔ C.selected event = some (o.val, i.val) := by
  unfold channelSelection
  split
  · simp_all
  · rename_i output input selected
    split
    · rename_i same
      simp only [Option.some.injEq, Prod.mk.injEq, Subtype.ext_iff]
      simp only [selected, Option.some.injEq, Prod.mk.injEq]
    · rename_i other
      constructor
      · intro impossible; cases impossible
      · intro same
        have pair := Option.some.inj (selected.symm.trans same)
        exact False.elim (other (congrArg C.outputSubject (congrArg Prod.fst pair) |>.trans o.property))

def onChannel : Configuration (C.ChannelOutput name) (C.ChannelInput name) B Unit where
  outputSubject _ := ()
  inputSubject _ := ()
  outputBirth o := C.outputBirth o.val
  inputBirth i := C.inputBirth i.val
  selected := C.channelSelection name
  prerequisites := C.prerequisites
  complementary := by intros; rfl
  output_once := by
    intro b c o i j first second
    exact C.output_once b c o.val i.val j.val
      ((C.channelSelection_some name b o i).mp first) ((C.channelSelection_some name c o j).mp second)
  input_once := by
    intro b c o p i first second
    exact C.input_once b c o.val p.val i.val
      ((C.channelSelection_some name b o i).mp first) ((C.channelSelection_some name c p i).mp second)

def channelEndpoint : C.ChannelOutput name ⊕ C.ChannelInput name → O ⊕ I
  | .inl o => .inl o.val
  | .inr i => .inr i.val

def channelOpportunity : Opportunity (C.onChannel name) → Opportunity C
  | .pair o i => .pair o.val i.val
  | .site e => .site (C.channelEndpoint name e)

def channelFact : Fact (C.onChannel name) → Fact C
  | .offer opportunity stamp => .offer (C.channelOpportunity name opportunity) stamp
  | .lost opportunity event => .lost (C.channelOpportunity name opportunity) event

omit [DecidableEq Name] in
private theorem channelEndpoint_injective : Function.Injective (C.channelEndpoint name) := by
  intro left right same
  cases left with
  | inl o =>
    cases right with
    | inl p => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj same))
    | inr i => cases same
  | inr i =>
    cases right with
    | inl o => cases same
    | inr j => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj same))

private theorem channelOpportunity_injective : Function.Injective (C.channelOpportunity name) := by
  intro left right same
  cases left with
  | pair o i =>
    cases right with
    | pair p j =>
      have eq := Opportunity.pair.inj same
      exact congrArg₂ Opportunity.pair (Subtype.ext eq.1) (Subtype.ext eq.2)
    | site e => cases same
  | site e =>
    cases right with
    | pair o i => cases same
    | site f => exact congrArg Opportunity.site (C.channelEndpoint_injective name (Opportunity.site.inj same))

theorem channelFact_injective : Function.Injective (C.channelFact name) := by
  intro left right same
  cases left with
  | offer opportunity stamp =>
    cases right with
    | offer other other_stamp =>
      have eq := Fact.offer.inj same
      exact congrArg₂ Fact.offer (C.channelOpportunity_injective name eq.1) eq.2
    | lost _ _ => cases same
  | lost opportunity event =>
    cases right with
    | offer _ _ => cases same
    | lost other other_event =>
      have eq := Fact.lost.inj same
      exact congrArg₂ Fact.lost (C.channelOpportunity_injective name eq.1) eq.2

private def factSubject : Fact C → Name
  | .offer (.pair o _) _ | .lost (.pair o _) _ => C.outputSubject o
  | .offer (.site (.inl o)) _ | .lost (.site (.inl o)) _ => C.outputSubject o
  | .offer (.site (.inr i)) _ | .lost (.site (.inr i)) _ => C.inputSubject i

private theorem channelFact_subject (fact : Fact (C.onChannel name)) :
    C.factSubject (C.channelFact name fact) = name := by
  cases fact <;> rename_i opportunity boundary <;> cases opportunity with
  | pair o i => exact o.property
  | site endpoint =>
    cases endpoint with
    | inl o => exact o.property
    | inr i => exact i.property

theorem channelFact_channels_unique (other : Name)
    (left : Fact (C.onChannel name)) (right : Fact (C.onChannel other))
    (same : C.channelFact name left = C.channelFact other right) : name = other :=
  (C.channelFact_subject name left).symm.trans
    ((congrArg C.factSubject same).trans (C.channelFact_subject other right))

theorem channel_consumesEndpoint (event : B) (endpoint : C.ChannelOutput name ⊕ C.ChannelInput name) :
    (C.onChannel name).ConsumesEndpoint event endpoint ↔
      C.ConsumesEndpoint event (C.channelEndpoint name endpoint) := by
  cases endpoint with
  | inl o =>
    change (C.channelSelection name event).map Prod.fst = some o ↔
      (C.selected event).map Prod.fst = some o.val
    rw [Option.map_eq_some_iff, Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨p, j⟩, selected, rfl⟩
      exact ⟨(p.val, j.val), (C.channelSelection_some name event p j).mp selected, rfl⟩
    · rintro ⟨⟨p, j⟩, selected, equal⟩
      change p = o.val at equal
      subst p
      let input : C.ChannelInput name := ⟨j, (C.complementary event o.val j selected).symm.trans o.property⟩
      exact ⟨(o, input), (C.channelSelection_some name event o input).mpr selected, rfl⟩
  | inr i =>
    change (C.channelSelection name event).map Prod.snd = some i ↔
      (C.selected event).map Prod.snd = some i.val
    rw [Option.map_eq_some_iff, Option.map_eq_some_iff]
    constructor
    · rintro ⟨⟨p, j⟩, selected, rfl⟩
      exact ⟨(p.val, j.val), (C.channelSelection_some name event p j).mp selected, rfl⟩
    · rintro ⟨⟨p, j⟩, selected, equal⟩
      change j = i.val at equal
      subst j
      let output : C.ChannelOutput name := ⟨p, (C.complementary event p i.val selected).trans i.property⟩
      exact ⟨(output, i), (C.channelSelection_some name event output i).mpr selected, rfl⟩

theorem channel_activeEndpoint (done : Finset B) (endpoint : C.ChannelOutput name ⊕ C.ChannelInput name) :
    (C.onChannel name).activeEndpoint done endpoint ↔
      C.activeEndpoint done (C.channelEndpoint name endpoint) := by
  rw [(C.onChannel name).activeEndpoint_iff, C.activeEndpoint_iff]
  simp only [C.channel_consumesEndpoint]
  cases endpoint <;> rfl

theorem channel_pairAvailable (done : Finset B) (o : C.ChannelOutput name) (i : C.ChannelInput name) :
    (C.onChannel name).pairAvailable done o i ↔ C.pairAvailable done o.val i.val := by
  change (C.onChannel name).activeEndpoint done (.inl o) ∧
      (C.onChannel name).activeEndpoint done (.inr i) ∧ () = () ↔ _
  rw [C.channel_activeEndpoint, C.channel_activeEndpoint]
  simp [activeEndpoint, channelEndpoint, pairAvailable, o.property, i.property]

theorem channel_available (done : Finset B) (opportunity : Opportunity (C.onChannel name)) :
    (C.onChannel name).Available done opportunity ↔ C.Available done (C.channelOpportunity name opportunity) := by
  cases opportunity with
  | pair o i => exact C.channel_pairAvailable name done o i
  | site endpoint =>
    cases endpoint with
    | inl o =>
      change (∃ i, (C.onChannel name).pairAvailable done o i) ↔ ∃ i, C.pairAvailable done o.val i
      constructor
      · rintro ⟨i, available⟩
        exact ⟨i.val, (C.channel_pairAvailable name done o i).mp available⟩
      · rintro ⟨i, available⟩
        let input : C.ChannelInput name := ⟨i, available.2.2.symm.trans o.property⟩
        exact ⟨input, (C.channel_pairAvailable name done o input).mpr available⟩
    | inr i =>
      change (∃ o, (C.onChannel name).pairAvailable done o i) ↔ ∃ o, C.pairAvailable done o i.val
      constructor
      · rintro ⟨o, available⟩
        exact ⟨o.val, (C.channel_pairAvailable name done o i).mp available⟩
      · rintro ⟨o, available⟩
        let output : C.ChannelOutput name := ⟨o, available.2.2.trans i.property⟩
        exact ⟨output, (C.channel_pairAvailable name done output i).mpr available⟩

private theorem available_has_channel {done : Finset B} {opportunity : Opportunity C}
    (available : C.Available done opportunity) :
    ∃ name, ∃ local_opportunity : Opportunity (C.onChannel name),
      C.channelOpportunity name local_opportunity = opportunity := by
  cases opportunity with
  | pair o i => exact ⟨C.outputSubject o, .pair ⟨o, rfl⟩ ⟨i, available.2.2.symm⟩, rfl⟩
  | site endpoint =>
    cases endpoint with
    | inl o => exact ⟨C.outputSubject o, .site (.inl ⟨o, rfl⟩), rfl⟩
    | inr i => exact ⟨C.inputSubject i, .site (.inr ⟨i, rfl⟩), rfl⟩

variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [Fintype O] [Fintype I]

omit [Fintype O] [Fintype I] in
private theorem pair_mem_consumed (o : O) (i : I) (event : B) :
    .pair o i ∈ C.consumed event ↔ C.selected event = some (o, i) := by
  cases selected : C.selected event with
  | none => simp [consumed, selected]
  | some pair =>
    obtain ⟨output, input⟩ := pair
    simp [consumed, selected, eq_comm]

omit [Fintype O] [Fintype I] in
theorem channel_consumed (event : B) (opportunity : Opportunity (C.onChannel name)) :
    opportunity ∈ (C.onChannel name).consumed event ↔
      C.channelOpportunity name opportunity ∈ C.consumed event := by
  cases opportunity with
  | pair o i =>
    simp only [channelOpportunity]
    rw [(C.onChannel name).pair_mem_consumed, C.pair_mem_consumed]
    exact C.channelSelection_some name event o i
  | site endpoint =>
    simp only [channelOpportunity]
    rw [(C.onChannel name).consumed_site_iff, C.consumed_site_iff]
    exact C.channel_consumesEndpoint name event endpoint

theorem channel_initial_fact (fact : Fact (C.onChannel name)) :
    fact ∈ (C.onChannel name).initialLedger ↔ C.channelFact name fact ∈ C.initialLedger := by
  cases fact <;> simp [channelFact, mem_initial_offer, no_initial_loss, mem_available, C.channel_available]

theorem channel_delta_fact (done : Finset B) (event : B) (fact : Fact (C.onChannel name)) :
    fact ∈ (C.onChannel name).delta done event ↔ C.channelFact name fact ∈ C.delta done event := by
  cases fact <;> simp only [channelFact, mem_delta_offer, mem_delta_loss, mem_available,
    C.channel_available, C.channel_consumed]

omit [DecidableEq O] [DecidableEq I] [Fintype O] [Fintype I] in
theorem channel_predecessors (event : B) : (C.onChannel name).predecessors event ⊆ C.predecessors event := by
  intro earlier edge
  simp only [predecessors, Finset.mem_union] at edge ⊢
  rcases edge with explicit | birth
  · exact Or.inl explicit
  · right
    cases selected : (C.onChannel name).selected event with
    | none => simp [selected] at birth
    | some pair =>
      obtain ⟨o, i⟩ := pair
      have local_selected : C.channelSelection name event = some (o, i) := selected
      have original := (C.channelSelection_some name event o i).mp local_selected
      simpa only [onChannel, local_selected, original] using birth

omit [DecidableEq O] [DecidableEq I] [Fintype O] [Fintype I] in
theorem channel_physicalBefore {first second : B}
    (before : (C.onChannel name).PhysicalBefore first second) : C.PhysicalBefore first second := by
  induction before with
  | single edge => exact .single (C.channel_predecessors name _ edge)
  | tail _ edge ih => exact ih.tail (C.channel_predecessors name _ edge)

theorem channel_replay_isSome (word : List B) (legal : (C.replay word C.initial).isSome) :
    ((C.onChannel name).replay word (C.onChannel name).initial).isSome := by
  have conditions := (C.replay_isSome_iff word ∅ C.initialLedger).mp legal
  apply ((C.onChannel name).replay_isSome_iff word ∅ (C.onChannel name).initialLedger).mpr
  exact ⟨conditions.1, conditions.2.1,
    fun b member a edge => conditions.2.2 b member a (C.channel_predecessors name b edge)⟩

end MinervaOrder.CommunicationHistory.Configuration

namespace MinervaOrder.CommunicationHistory.CompleteRun
variable {O I B Name : Type*}
variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I]
variable {C : Configuration O I B Name}

def onChannel (run : CompleteRun C) (name : Name) : CompleteRun (C.onChannel name) where
  word := run.word
  support := run.support
  legal := C.channel_replay_isSome name run.word run.legal

theorem channel_ledger_fact (run : CompleteRun C) (name : Name) (fact : Fact (C.onChannel name)) :
    fact ∈ (run.onChannel name).ledger ↔ C.channelFact name fact ∈ run.ledger := by
  rw [(run.onChannel name).mem_ledger, run.mem_ledger]
  simp only [C.channel_initial_fact, C.channel_delta_fact]
  rfl

theorem ledger_fact_channel (run : CompleteRun C) {fact : Fact C} (recorded : fact ∈ run.ledger) :
    ∃ name, ∃ local_fact : Fact (C.onChannel name), C.channelFact name local_fact = fact := by
  cases fact with
  | offer opportunity stamp =>
    have existed : ∃ done, C.Available done opportunity := by
      cases stamp with
      | none => exact ⟨∅, (C.mem_available _ _).mp ((run.ledger_seed_offer _).mp recorded)⟩
      | some event => exact ⟨run.done (run.word.idxOf event + 1),
          (C.mem_available _ _).mp ((run.ledger_event_offer _ event).mp recorded).1⟩
    obtain ⟨done, available⟩ := existed
    obtain ⟨name, local_opportunity, same⟩ := C.available_has_channel available
    exact ⟨name, .offer local_opportunity stamp, congrArg (fun opportunity => Fact.offer opportunity stamp) same⟩
  | lost opportunity event =>
    have available := (C.mem_available _ _).mp ((run.ledger_loss _ event).mp recorded).1
    obtain ⟨name, local_opportunity, same⟩ := C.available_has_channel available
    exact ⟨name, .lost local_opportunity event, congrArg (fun opportunity => Fact.lost opportunity event) same⟩

theorem ledger_eq_iff_channels (left right : CompleteRun C) :
    left.ledger = right.ledger ↔ ∀ name, (left.onChannel name).ledger = (right.onChannel name).ledger := by
  constructor
  · intro same name
    ext fact
    rw [left.channel_ledger_fact, right.channel_ledger_fact, same]
  · intro same
    apply Finset.ext
    intro fact
    constructor
    · intro member
      obtain ⟨name, local_fact, rfl⟩ := left.ledger_fact_channel member
      exact (right.channel_ledger_fact name local_fact).mp
        (same name ▸ (left.channel_ledger_fact name local_fact).mpr member)
    · intro member
      obtain ⟨name, local_fact, rfl⟩ := right.ledger_fact_channel member
      exact (left.channel_ledger_fact name local_fact).mp
        ((same name).symm ▸ (right.channel_ledger_fact name local_fact).mpr member)

end MinervaOrder.CommunicationHistory.CompleteRun

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.channelSelection_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.channelSelection_some
/-- info: 'MinervaOrder.CommunicationHistory.Configuration.onChannel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.onChannel
/-- info: 'MinervaOrder.CommunicationHistory.Configuration.channelFact_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.channelFact_injective
/-- info: 'MinervaOrder.CommunicationHistory.Configuration.channelFact_channels_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.channelFact_channels_unique
/-- info: 'MinervaOrder.CommunicationHistory.Configuration.channel_consumesEndpoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.channel_consumesEndpoint
/-- info: 'MinervaOrder.CommunicationHistory.Configuration.channel_activeEndpoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.channel_activeEndpoint
/-- info: 'MinervaOrder.CommunicationHistory.Configuration.channel_pairAvailable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.channel_pairAvailable
/-- info: 'MinervaOrder.CommunicationHistory.Configuration.channel_available' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.channel_available
/-- info: 'MinervaOrder.CommunicationHistory.Configuration.channel_consumed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.channel_consumed
/-- info: 'MinervaOrder.CommunicationHistory.Configuration.channel_initial_fact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.channel_initial_fact
/-- info: 'MinervaOrder.CommunicationHistory.Configuration.channel_delta_fact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.channel_delta_fact
/-- info: 'MinervaOrder.CommunicationHistory.Configuration.channel_predecessors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.channel_predecessors
/-- info: 'MinervaOrder.CommunicationHistory.Configuration.channel_physicalBefore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.channel_physicalBefore
/-- info: 'MinervaOrder.CommunicationHistory.Configuration.channel_replay_isSome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.channel_replay_isSome
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.onChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.onChannel
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.channel_ledger_fact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.channel_ledger_fact
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.ledger_fact_channel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.ledger_fact_channel
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.ledger_eq_iff_channels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.ledger_eq_iff_channels

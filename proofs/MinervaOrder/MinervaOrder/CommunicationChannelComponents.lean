import MinervaOrder.CommunicationChannelProjection
import MinervaOrder.CommunicationWholeFibers

/-!
# Coupled-channel component orders

Local component relations share original events. Their union with global
physical prerequisites generates the exact component order. Channel keys
compare only complementary endpoints within each projected registry.
-/

namespace MinervaOrder.CommunicationHistory.CompleteRun
variable {O I B Name : Type*}
variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I]
variable {C : Configuration O I B Name}

def channelComponentEdge (run : CompleteRun C) (first second : B) : Prop :=
  first ∈ C.predecessors second ∨ ∃ name, (run.onChannel name).componentEdge first second

theorem respects_channelComponentEdge (run : CompleteRun C) :
    HistoryFibers.Respects run.channelComponentEdge run.word := by
  intro first second edge
  rcases edge with physical | ⟨name, local_edge⟩
  · exact Nat.le_of_lt (run.before (Relation.TransGen.single physical))
  · exact (run.onChannel name).respects_componentEdge first second local_edge

theorem channelComponentEdge_irrefl (run : CompleteRun C) (event : B) :
    ¬run.channelComponentEdge event event := by
  rintro (physical | ⟨name, edge⟩)
  · exact Nat.lt_irrefl _ (run.before (Relation.TransGen.single physical))
  · exact (run.onChannel name).componentEdge_irrefl event edge

theorem channelComponentOrder_antisymmetric (run : CompleteRun C) :
    ∀ first second, Relation.ReflTransGen run.channelComponentEdge first second →
      Relation.ReflTransGen run.channelComponentEdge second first → first = second :=
  HistoryFibers.closure_antisymmetric run.channelComponentEdge run.word run.support run.respects_channelComponentEdge

@[reducible] def channelComponentOrder (run : CompleteRun C) : PartialOrder B where
  le := Relation.ReflTransGen run.channelComponentEdge
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm := run.channelComponentOrder_antisymmetric

theorem component_onChannel (anchor other : CompleteRun C) (component : SameComponent anchor other)
    (name : Name) : SameComponent (anchor.onChannel name) (other.onChannel name) := by
  induction component with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ⟨step.1, (ledger_eq_iff_channels _ _).mp step.2 name⟩

private def of_channel_order (anchor : CompleteRun C) (word : List B) (unique : word.Nodup)
    (support : ∀ event, event ∈ word) (order : HistoryFibers.Respects anchor.channelComponentEdge word) :
    CompleteRun C where
  word := word
  support := support
  legal := (C.complete_replay_iff_respects (C.physicalBefore_irrefl anchor.word anchor.support anchor.legal)
    word support).mpr ⟨unique, fun a b physical => order a b (Or.inl physical)⟩

variable [Fintype B]

theorem channel_component_ledger (anchor other : CompleteRun C)
    (order : HistoryFibers.Respects anchor.channelComponentEdge other.word) :
    anchor.ledger = other.ledger := by
  apply (anchor.ledger_eq_iff_channels other).mpr
  intro name
  exact (anchor.onChannel name).component_ledger (other.onChannel name) (by intros; rfl)
    (fun a b edge => order a b (Or.inr ⟨name, edge⟩))

theorem channel_component_path (anchor other : CompleteRun C)
    (order : HistoryFibers.Respects anchor.channelComponentEdge other.word) :
    ∃ count, LedgerPath count anchor other ∧ count ≤ anchor.word.length.choose 2 := by
  apply anchor.order_within_fiber_bounded_path other anchor.channelComponentEdge
    ?_ anchor.respects_channelComponentEdge order
  intro word unique support ordered
  let run := of_channel_order anchor word unique support ordered
  exact ⟨run, rfl, (anchor.channel_component_ledger run ordered).symm⟩

theorem channel_component_iff_respects (anchor other : CompleteRun C) :
    SameComponent anchor other ↔ HistoryFibers.Respects anchor.channelComponentEdge other.word := by
  constructor
  · intro component first second edge
    rcases edge with physical | ⟨name, local_edge⟩
    · exact Nat.le_of_lt (other.before (Relation.TransGen.single physical))
    · exact ((anchor.onChannel name).component_iff_respects (other.onChannel name) (by intros; rfl)).mp
        (anchor.component_onChannel other component name) first second local_edge
  · intro order
    obtain ⟨_, path, _⟩ := anchor.channel_component_path other order
    exact path.component

theorem component_iff_channels (anchor other : CompleteRun C) :
    SameComponent anchor other ↔ ∀ name, SameComponent (anchor.onChannel name) (other.onChannel name) := by
  constructor
  · exact fun component name => anchor.component_onChannel other component name
  · intro local_components
    apply (anchor.channel_component_iff_respects other).mpr
    intro first second edge
    rcases edge with physical | ⟨name, local_edge⟩
    · exact Nat.le_of_lt (other.before (Relation.TransGen.single physical))
    · exact ((anchor.onChannel name).component_iff_respects (other.onChannel name) (by intros; rfl)).mp
        (local_components name) first second local_edge

theorem channel_componentWords_iff (anchor : CompleteRun C) (word : List B) :
    word ∈ anchor.componentWords ↔ word.Nodup ∧ (∀ event, event ∈ word) ∧
      HistoryFibers.Respects anchor.channelComponentEdge word := by
  constructor
  · rintro ⟨other, component, rfl⟩
    exact ⟨other.unique, other.support, (anchor.channel_component_iff_respects other).mp component⟩
  · rintro ⟨unique, support, order⟩
    let other := of_channel_order anchor word unique support order
    exact ⟨other, (anchor.channel_component_iff_respects other).mpr order, rfl⟩

theorem channel_component_common_order (anchor : CompleteRun C) (first second : B) :
    HistoryFibers.CommonOrder anchor.componentWords first second ↔ anchor.channelComponentOrder.le first second := by
  have words : anchor.componentWords =
      {word | word.Nodup ∧ (∀ event, event ∈ word) ∧ HistoryFibers.Respects anchor.channelComponentEdge word} := by
    ext word
    exact anchor.channel_componentWords_iff word
  rw [words]
  exact HistoryFibers.commonOrder_iff_closure anchor.channelComponentEdge
    anchor.channelComponentOrder_antisymmetric first second

def SameChannelOrientations (anchor other : CompleteRun C) : Prop :=
  ∀ name, SameMissingOrientations (anchor.onChannel name) (other.onChannel name)

theorem channel_component_iff_ledger_and_orientations (anchor other : CompleteRun C) :
    SameComponent anchor other ↔ anchor.ledger = other.ledger ∧ SameChannelOrientations anchor other := by
  rw [anchor.component_iff_channels other, anchor.ledger_eq_iff_channels other]
  constructor
  · intro components
    have local_key name := ((anchor.onChannel name).component_iff_ledger_and_orientations
      (other.onChannel name) (by intros; rfl)).mp (components name)
    exact ⟨fun name => (local_key name).1, fun name => (local_key name).2⟩
  · rintro ⟨ledgers, keys⟩ name
    exact ((anchor.onChannel name).component_iff_ledger_and_orientations
      (other.onChannel name) (by intros; rfl)).mpr ⟨ledgers name, keys name⟩

end MinervaOrder.CommunicationHistory.CompleteRun

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.respects_channelComponentEdge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.respects_channelComponentEdge
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.channelComponentEdge_irrefl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.channelComponentEdge_irrefl
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.channelComponentOrder_antisymmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.channelComponentOrder_antisymmetric
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.channelComponentOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.channelComponentOrder
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_onChannel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_onChannel
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.channel_component_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.channel_component_ledger
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.channel_component_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.channel_component_path
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.channel_component_iff_respects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.channel_component_iff_respects
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_iff_channels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_iff_channels
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.channel_componentWords_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.channel_componentWords_iff
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.channel_component_common_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.channel_component_common_order
/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.channel_component_iff_ledger_and_orientations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.channel_component_iff_ledger_and_orientations

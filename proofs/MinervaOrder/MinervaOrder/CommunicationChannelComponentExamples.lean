import MinervaOrder.CommunicationChannelComponents
import MinervaOrder.CommunicationLifetimeExamples

/-! Shared events couple channel orders; empty channel families retain physical precedence. -/

namespace MinervaOrder.CommunicationHistory.ChannelComponentExamples

namespace Independent

def assembly : Configuration Bool Bool Bool Bool where
  outputSubject := id
  inputSubject := id
  outputBirth _ := none
  inputBirth _ := none
  selected event := some (event, event)
  prerequisites _ := ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

private def left : CompleteRun assembly := ⟨[false, true], by decide, by decide⟩
private def right : CompleteRun assembly := ⟨[true, false], by decide, by decide⟩

theorem cross_channel_communications_commute :
    assembly.RigidPair false true ∧ CompleteRun.SameComponent left right := by
  refine ⟨by decide, (left.channel_component_iff_respects right).mpr ?_⟩
  unfold HistoryFibers.Respects CompleteRun.channelComponentEdge
  decide

end Independent

namespace Orientations

private abbrev assembly := LifetimeExamples.CrossChannel.assembly
private def left : CompleteRun assembly := ⟨[0, 1, 2], by decide, by decide⟩
private def right : CompleteRun assembly := ⟨[1, 0, 2], by decide, by decide⟩

theorem orientations_are_channel_local :
    CompleteRun.SameChannelOrientations left right ∧ ¬CompleteRun.SameMissingOrientations left right := by
  have component : CompleteRun.SameComponent left right := by
    apply (left.channel_component_iff_respects right).mpr
    unfold HistoryFibers.Respects CompleteRun.channelComponentEdge
    decide
  constructor
  · exact (left.channel_component_iff_ledger_and_orientations right).mp component |>.2
  · intro keys
    have before := (keys false true (by decide)).mp (by decide)
    revert before
    decide

end Orientations

namespace Coupled

def assembly : Configuration (Fin 4) Bool (Fin 3) Bool where
  outputSubject o := decide (2 ≤ o.val)
  inputSubject := id
  outputBirth o := some (if o = 0 then 0 else if o = 3 then 2 else 1)
  inputBirth _ := none
  selected _ := none
  prerequisites _ := ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

private def run : CompleteRun assembly := ⟨[0, 1, 2], by decide, by decide⟩

theorem shared_event_requires_closure :
    run.channelComponentEdge 0 1 ∧ run.channelComponentEdge 1 2 ∧
    ¬run.channelComponentEdge 0 2 ∧ run.channelComponentOrder.le 0 2 := by
  have first : run.channelComponentEdge 0 1 := by unfold CompleteRun.channelComponentEdge; decide
  have second : run.channelComponentEdge 1 2 := by unfold CompleteRun.channelComponentEdge; decide
  refine ⟨first, second, ?_, (Relation.ReflTransGen.single first).tail second⟩
  unfold CompleteRun.channelComponentEdge
  decide

theorem shared_head_inversion_rejected :
    [0, 2, 1] ∉ run.componentWords := by
  rw [run.channel_componentWords_iff]
  rintro ⟨_, _, ordered⟩
  have inverted := ordered 1 2 shared_event_requires_closure.2.1
  contradiction

end Coupled

namespace EmptyChannels

def assembly : Configuration Empty Empty Bool Empty where
  outputSubject := Empty.elim
  inputSubject := Empty.elim
  outputBirth := Empty.elim
  inputBirth := Empty.elim
  selected _ := none
  prerequisites event := if event then {false} else ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

private def run : CompleteRun assembly := ⟨[false, true], by decide, by decide⟩

theorem global_physical_order_required :
    (∀ channel, HistoryFibers.Respects (run.onChannel channel).componentEdge [true, false]) ∧
    ¬HistoryFibers.Respects run.channelComponentEdge [true, false] := by
  refine ⟨fun channel => Empty.elim channel, ?_⟩
  intro ordered
  have inverted := ordered false true (Or.inl (by decide))
  contradiction

end EmptyChannels
end MinervaOrder.CommunicationHistory.ChannelComponentExamples

/-- info: 'MinervaOrder.CommunicationHistory.ChannelComponentExamples.Independent.cross_channel_communications_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ChannelComponentExamples.Independent.cross_channel_communications_commute
/-- info: 'MinervaOrder.CommunicationHistory.ChannelComponentExamples.Orientations.orientations_are_channel_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ChannelComponentExamples.Orientations.orientations_are_channel_local
/-- info: 'MinervaOrder.CommunicationHistory.ChannelComponentExamples.Coupled.shared_event_requires_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ChannelComponentExamples.Coupled.shared_event_requires_closure
/-- info: 'MinervaOrder.CommunicationHistory.ChannelComponentExamples.Coupled.shared_head_inversion_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ChannelComponentExamples.Coupled.shared_head_inversion_rejected
/-- info: 'MinervaOrder.CommunicationHistory.ChannelComponentExamples.EmptyChannels.global_physical_order_required' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ChannelComponentExamples.EmptyChannels.global_physical_order_required

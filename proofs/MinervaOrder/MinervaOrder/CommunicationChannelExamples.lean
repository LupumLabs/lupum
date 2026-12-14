import MinervaOrder.CommunicationChannelProjection

/-! An event consumes on channel zero while creating both endpoints on channel one. -/

namespace MinervaOrder.CommunicationHistory.ChannelExamples

def assembly : Configuration Bool Bool (Fin 3) (Fin 3) where
  outputSubject o := if o then 1 else 0
  inputSubject i := if i then 1 else 0
  outputBirth o := if o then some 0 else none
  inputBirth i := if i then some 0 else none
  selected b := if b = 0 then some (false, false)
    else if b = 1 then some (true, true) else none
  prerequisites b := if b = 2 then {0} else ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

def execution : CompleteRun assembly := ⟨[0, 1, 2], by decide, by decide⟩

private def bornPair : Opportunity (assembly.onChannel 1) := .pair ⟨true, rfl⟩ ⟨true, rfl⟩
private def seedPair : Opportunity (assembly.onChannel 0) := .pair ⟨false, rfl⟩ ⟨false, rfl⟩

theorem cross_channel_birth_survives :
    (assembly.onChannel 1).selected 0 = none ∧
    ¬(assembly.onChannel 1).Available ∅ bornPair ∧
    (assembly.onChannel 1).Available {0} bornPair ∧
    .offer bornPair (some 0) ∈ (execution.onChannel 1).ledger := by decide

theorem original_boundaries :
    (execution.onChannel 0).word = [0, 1, 2] ∧
    (execution.onChannel 1).word = [0, 1, 2] ∧
    .offer seedPair none ∈ (execution.onChannel 0).ledger ∧
    assembly.channelFact 0 (.offer seedPair none) = .offer (.pair false false) none ∧
    assembly.channelFact 1 (.offer bornPair (some 0)) = .offer (.pair true true) (some 0) := by decide

theorem explicit_order_survives :
    (assembly.onChannel 0).predecessors 1 = ∅ ∧
    (assembly.onChannel 1).predecessors 1 = {0} ∧
    (assembly.onChannel 2).predecessors 2 = {0} ∧
    ¬((assembly.onChannel 2).replay [2, 0, 1] (assembly.onChannel 2).initial).isSome := by decide

theorem empty_channel_keeps_word :
    (execution.onChannel 2).word = execution.word ∧ (execution.onChannel 2).ledger = ∅ := by decide

theorem prefix_projects :
    ((assembly.onChannel 1).replay [0] (assembly.onChannel 1).initial).isSome :=
  assembly.channel_replay_isSome 1 [0] (by decide)

private def commuting : CompleteRun assembly := ⟨[0, 2, 1], by decide, by decide⟩

theorem equality_factors :
    execution.ledger = commuting.ledger ∧
    ∀ channel, (execution.onChannel channel).ledger = (commuting.onChannel channel).ledger := by
  have same : execution.ledger = commuting.ledger := by decide
  exact ⟨same, (execution.ledger_eq_iff_channels commuting).mp same⟩

end MinervaOrder.CommunicationHistory.ChannelExamples

/-- info: 'MinervaOrder.CommunicationHistory.ChannelExamples.cross_channel_birth_survives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ChannelExamples.cross_channel_birth_survives
/-- info: 'MinervaOrder.CommunicationHistory.ChannelExamples.original_boundaries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ChannelExamples.original_boundaries
/-- info: 'MinervaOrder.CommunicationHistory.ChannelExamples.explicit_order_survives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ChannelExamples.explicit_order_survives
/-- info: 'MinervaOrder.CommunicationHistory.ChannelExamples.empty_channel_keeps_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ChannelExamples.empty_channel_keeps_word
/-- info: 'MinervaOrder.CommunicationHistory.ChannelExamples.prefix_projects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ChannelExamples.prefix_projects
/-- info: 'MinervaOrder.CommunicationHistory.ChannelExamples.equality_factors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ChannelExamples.equality_factors

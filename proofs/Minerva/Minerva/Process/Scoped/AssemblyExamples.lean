import Minerva.Process.Scoped.Assembly
import Minerva.Process.Scoped.Support

/-!
# Declared public-interface assembly regressions

Public binders are shared once. Validation includes dormant private restrictions
and distinguishes prefix kinds. Communication still forwards the actual name.
-/

namespace Minerva.Process.Scoped.AssemblyExamples

private def channel : Origin := ⟨0⟩
private def payload : Origin := ⟨1⟩
private def componentPrivate : Origin := ⟨2⟩
private def peerPrivate : Origin := ⟨3⟩
private def dormantPrivate : Origin := ⟨4⟩

private def pub : Environment 2 :=
  (Environment.extend Fin.elim0 payload).extend channel

private theorem public_inventory : Assembly.publicOrigins pub = {channel, payload} := rfl

private def componentBody : Process 2 :=
  .restrict componentPrivate (.silent ⟨0⟩ .zero)

private def peerBody : Process 3 :=
  .restrict peerPrivate (.output ⟨1⟩ 1 0 .zero)

private def component : Process 2 := .output ⟨0⟩ 0 1 componentBody
private def peer : Process 2 := .input ⟨0⟩ 0 peerBody

private theorem communication_valid : Assembly.Valid pub component peer := by decide

private def assembled : Source := Assembly.source pub component peer communication_valid

private def initial : Zipper.Cut := Assembly.initialCut pub component peer

private def delivered : Zipper.Cut where
  component := (expose componentBody pub).active
  peer := (expose peerBody (pub.extend payload)).active
  allocated := initial.allocated + (expose componentBody pub).allocated +
    (expose peerBody (pub.extend payload)).allocated

private def dormantComponent : Process 2 :=
  .restrict componentPrivate (.silent ⟨10⟩ (.restrict dormantPrivate .zero))

private def dormantPeer : Process 2 :=
  .input ⟨10⟩ 0 (.restrict peerPrivate .zero)

private theorem dormant_valid : Assembly.Valid pub dormantComponent dormantPeer := by decide

private def dormantSource : Source :=
  Assembly.source pub dormantComponent dormantPeer dormant_valid

private def duplicatePublic : Environment 2 :=
  (Environment.extend Fin.elim0 channel).extend channel

theorem empty_public_interface_closes_no_restrictions :
    Assembly.closePublic (Fin.elim0 : Environment 0) (.silent ⟨0⟩ .zero) =
      (.silent ⟨0⟩ .zero : Process 0) ∧
      Assembly.publicOrigins (Fin.elim0 : Environment 0) = 0 ∧
      Assembly.Valid (Fin.elim0 : Environment 0) (.silent ⟨0⟩ .zero) .zero := by
  exact ⟨rfl, rfl, by decide⟩

theorem public_binders_close_in_index_order :
    Assembly.closePublic pub (.parallel component peer) =
      .restrict payload (.restrict channel (.parallel component peer)) ∧
      pub (0 : Fin 2) = channel ∧ pub (1 : Fin 2) = payload := by
  refine ⟨?_, rfl, rfl⟩
  rfl

theorem unused_public_inventory_counted_once :
    (Assembly.initialCut pub .zero .zero).erase.active = 0 ∧
      (Assembly.initialCut pub .zero .zero).erase.allocated.card = 2 ∧
      (Assembly.initialCut pub .zero .zero).erase.originInventory.Nodup ∧
      Assembly.Valid pub .zero .zero := by
  exact ⟨rfl, rfl, by decide, by decide⟩

theorem exposed_and_dormant_private_origins_are_distinct :
    dormantSource.initial.allocated = {channel, payload, componentPrivate} ∧
      dormantSource.initial.originInventory =
        {channel, payload, componentPrivate, dormantPrivate, peerPrivate} ∧
      dormantSource.initial.originInventory.Nodup := by
  rw [show dormantSource.initial =
    (Assembly.initialCut pub dormantComponent dormantPeer).erase from
      Assembly.source_initial pub dormantComponent dormantPeer dormant_valid]
  simp [Assembly.initialCut, public_inventory, Zipper.Cut.erase,
    dormantComponent, dormantPeer, expose, State.pending, State.originInventory,
    Closure.origins, Process.origins, Multiset.cons_swap,
    channel, payload, componentPrivate, dormantPrivate, peerPrivate]

theorem assembled_initial_environment_known : dormantSource.initial.Known :=
  dormantSource.initial_known

theorem prefix_kinds_can_share_numeric_identity :
    Assembly.Valid pub component peer ∧
      Prefix.output ⟨0⟩ ≠ .input ⟨0⟩ ∧ Prefix.output ⟨0⟩ ≠ .silent ⟨0⟩ := by decide

theorem duplicate_public_origin_refused :
    ¬Assembly.Valid duplicatePublic (.zero : Process 2) .zero := by decide

theorem cross_side_dormant_private_collision_refused :
    ¬Assembly.Valid pub (.restrict componentPrivate .zero)
      (.silent ⟨0⟩ (.restrict componentPrivate .zero)) := by decide

theorem same_side_private_collision_refused :
    ¬Assembly.Valid pub
      (.restrict componentPrivate (.restrict componentPrivate .zero)) .zero := by decide

theorem public_dormant_private_collision_refused :
    ¬Assembly.Valid pub (.input ⟨0⟩ 0 (.restrict payload .zero)) .zero := by decide

theorem same_kind_prefix_collision_refused :
    ¬Assembly.Valid pub (.output ⟨0⟩ 0 1 .zero) (.output ⟨0⟩ 0 1 .zero) := by decide

theorem assembled_cross_step :
    Zipper.Step initial (.send ⟨0⟩ ⟨0⟩ channel payload) delivered := by
  have subject : pub (0 : Fin 2) = channel := rfl
  have value : pub (1 : Fin 2) = payload := rfl
  simpa [initial, Assembly.initialCut, component, peer, delivered, expose,
    State.pending, subject, value,
    Multiset.singleton_add, add_assoc, add_comm, add_left_comm] using
    Zipper.Step.send ⟨0⟩ ⟨0⟩ (0 : Fin 2) 1 (0 : Fin 2) componentBody peerBody
      pub pub 0 0 (Assembly.publicOrigins pub) rfl

theorem actual_payload_and_private_scope_indices :
    delivered.component = {.silent ⟨0⟩ .zero (pub.extend componentPrivate)} ∧
      delivered.peer = {.output ⟨1⟩ (1 : Fin 4) 0 .zero
        ((pub.extend payload).extend peerPrivate)} ∧
      (pub.extend componentPrivate) (2 : Fin 3) = payload ∧
      ((pub.extend payload).extend peerPrivate) (1 : Fin 4) = payload ∧
      ((pub.extend payload).extend peerPrivate) (2 : Fin 4) = channel ∧
      ((pub.extend payload).extend peerPrivate) (0 : Fin 4) = peerPrivate := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem delivered_path :
    system.Path [.communicate ⟨0⟩ ⟨0⟩] assembled.initial delivered.erase := by
  apply (Assembly.path_iff pub component peer communication_valid _ _).mpr
  exact ⟨[.send ⟨0⟩ ⟨0⟩ channel payload], delivered, rfl,
    .cons assembled_cross_step (.nil _), rfl⟩

theorem source_path_retains_knowledge_and_unique_allocations :
    system.Path [.communicate ⟨0⟩ ⟨0⟩] assembled.initial delivered.erase ∧
      delivered.erase.Known ∧ delivered.erase.allocated.Nodup ∧
      delivered.erase.allocated = {channel, payload, componentPrivate, peerPrivate} := by
  refine ⟨delivered_path, assembled.run_known delivered_path,
    (assembled.run_invariants delivered_path).2.2.2.2.1, ?_⟩
  simp [Zipper.Cut.erase, delivered, initial, Assembly.initialCut,
    public_inventory, component, peer, componentBody, peerBody, expose,
    State.pending, Multiset.cons_add, Multiset.cons_swap]

theorem every_source_word_has_partitioned_evidence :
    ∀ word last, system.Path word assembled.initial last ↔
      ∃ events next, events.map Zipper.Event.action = word ∧
        Zipper.system.Path events initial next ∧ next.erase = last := by
  exact Assembly.path_iff pub component peer communication_valid

end Minerva.Process.Scoped.AssemblyExamples

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.empty_public_interface_closes_no_restrictions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.empty_public_interface_closes_no_restrictions

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.public_binders_close_in_index_order' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.public_binders_close_in_index_order

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.unused_public_inventory_counted_once' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.unused_public_inventory_counted_once

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.exposed_and_dormant_private_origins_are_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.exposed_and_dormant_private_origins_are_distinct

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.assembled_initial_environment_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.assembled_initial_environment_known

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.prefix_kinds_can_share_numeric_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.prefix_kinds_can_share_numeric_identity

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.duplicate_public_origin_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.duplicate_public_origin_refused

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.cross_side_dormant_private_collision_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.cross_side_dormant_private_collision_refused

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.same_side_private_collision_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.same_side_private_collision_refused

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.public_dormant_private_collision_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.public_dormant_private_collision_refused

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.same_kind_prefix_collision_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.same_kind_prefix_collision_refused

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.assembled_cross_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.assembled_cross_step

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.actual_payload_and_private_scope_indices' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.actual_payload_and_private_scope_indices

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.source_path_retains_knowledge_and_unique_allocations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.source_path_retains_knowledge_and_unique_allocations

/-- info: 'Minerva.Process.Scoped.AssemblyExamples.every_source_word_has_partitioned_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyExamples.every_source_word_has_partitioned_evidence

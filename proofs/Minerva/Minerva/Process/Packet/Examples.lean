import Minerva.Process.Packet.Substitution
import Mathlib.Tactic.FinCases

/-!
# Packet formation regressions

The controls use distinct owners and exact witness/name associations. They
exercise recursive multiplicity, typed permutations, actual dependent returns,
owned-value suspension and force, and the absence of success bindings on faults.
-/

namespace Minerva.Process.Packet.Examples

private def a : Association Nat Nat := ⟨11, 101⟩
private def b : Association Nat Nat := ⟨22, 202⟩

private def atomCode {n : Nat} (atom : Association Nat Nat) : ResourceCode Nat Nat n :=
  .owner (.literal (.key atom.key)) (.literal (.rightName atom.name))

private theorem atomCode_formed {n : Nat} (atom : Association Nat Nat) (context : DataContext n) :
    (atomCode atom).Formed context := ⟨rfl, rfl⟩

private def twoTypes : ResourceContext Nat Nat 0 2 := Fin.cases (atomCode a) (fun _ => atomCode b)
private def reverseTypes : ResourceContext Nat Nat 0 2 := Fin.cases (atomCode b) (fun _ => atomCode a)
private def owners : ResourceEnvironment Nat Nat 2 := Fin.cases (.owner a) (fun _ => .owner b)
private def reverseOwners : ResourceEnvironment Nat Nat 2 := Fin.cases (.owner b) (fun _ => .owner a)
private def pairValue : Value Nat Nat 0 2 := .tensor (.var 0) (.var 1)
private def pairCode {n : Nat} : ResourceCode Nat Nat n := .tensor (atomCode a) (atomCode b)

private theorem pairValue_formed : pairValue.Formed Fin.elim0 twoTypes pairCode := by
  refine ⟨.tensor (.var 0 (atomCode_formed a Fin.elim0)) (.var 1 (atomCode_formed b Fin.elim0)), ?_⟩
  decide

private theorem owners_realize : Context.Realizes Fin.elim0 twoTypes Fin.elim0 owners := by
  refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
  · intro i
    fin_cases i <;> exact ⟨rfl, rfl⟩
  · decide

theorem two_owners_form : pairValue.Formed Fin.elim0 twoTypes pairCode := pairValue_formed

theorem two_owners_return_exact_inventory :
    pairValue.evaluate Fin.elim0 owners = some (.tensor (.owner a) (.owner b)) ∧
      (ResourceValue.tensor (.owner a) (.owner b)).occurrences = {a, b} ∧
      (ResourceValue.tensor (.owner a) (.owner b)).Unique := by
  refine ⟨rfl, rfl, ?_⟩
  exact Value.evaluate_unique (env := Fin.elim0) pairValue_formed.2 owners_realize.2.2 rfl

theorem same_counts_wrong_association_rejected :
    reverseOwners.occurrences.card = owners.occurrences.card ∧
      reverseOwners.occurrences = owners.occurrences ∧
      (ResourceValue.tensor (.owner b) (.owner a)).Unique ∧
      ¬ reverseOwners.Matches (Fin.elim0 : DataEnvironment Nat Nat 0) twoTypes := by
  refine ⟨by decide, by decide, by unfold ResourceValue.Unique; decide, ?_⟩
  intro typed
  have wrong := typed 0
  simp [reverseOwners, twoTypes, atomCode, ResourceCode.Matches, DataExpr.evaluate, a, b] at wrong

private def swap : Fin 2 → Value Nat Nat 0 2 := Fin.cases (.var 1) (fun _ => .var 0)

private theorem swap_checked : Substitution.Formed Fin.elim0 twoTypes reverseTypes swap := by
  constructor
  · intro i
    fin_cases i
    · exact .var 1 (atomCode_formed a Fin.elim0)
    · exact .var 0 (atomCode_formed b Fin.elim0)
  · decide

theorem coherent_typed_permutation_accepted :
    (pairValue.substitute_resources swap).Formed Fin.elim0 reverseTypes pairCode ∧
      (pairValue.substitute_resources swap).evaluate Fin.elim0 reverseOwners =
        some (.tensor (.owner a) (.owner b)) := by
  refine ⟨pairValue_formed.substitute_resources swap_checked, ?_⟩
  rw [Value.evaluate_substitute_resources pairValue swap Fin.elim0 owners reverseOwners]
  · rfl
  · intro i
    fin_cases i <;> rfl

theorem unchanged_associations_reject_swapped_substitution :
    ¬ Substitution.Formed Fin.elim0 twoTypes twoTypes swap := by
  intro checked
  obtain ⟨value, returned, matched⟩ := (checked.1 0).evaluate_matches
    Fin.elim0 owners owners_realize.1 owners_realize.2.1
  change some (.owner b) = some value at returned
  cases returned
  simp [twoTypes, atomCode, ResourceCode.Matches, DataExpr.evaluate, a, b] at matched

private def duplicateSubstitution : Fin 2 → Value Nat Nat 0 1 := fun _ => .var 0

theorem duplicate_substitution_rejected :
    (∀ i, (duplicateSubstitution i).HasType Fin.elim0 (fun _ => atomCode a) (atomCode a)) ∧
      ¬ Substitution.Formed Fin.elim0 (fun _ => atomCode a) (fun _ => atomCode a) duplicateSubstitution := by
  constructor
  · intro i
    exact .var 0 (atomCode_formed a Fin.elim0)
  · intro checked
    have duplicated : ¬ ((Finset.univ : Finset (Fin 2)).val.bind
      (fun i => (duplicateSubstitution i).uses)).Nodup := by decide
    exact duplicated checked.2

theorem same_owner_twice_rejected :
    ¬ (Value.tensor (.var 0) (.var 0) : Value Nat Nat 0 2).Formed Fin.elim0 twoTypes
      (.tensor (atomCode a) (atomCode a)) := by
  intro formed
  simpa [Value.uses] using formed.2

private def nestedDuplicate : Value Nat Nat 0 2 := .tensor
  (.packet .unit (atomCode a) (.literal .unit) (.var 0))
  (.packet .unit (atomCode a) (.literal .unit) (.var 0))

theorem duplicate_nested_fields_rejected :
    ¬ nestedDuplicate.Formed Fin.elim0 twoTypes
      (.tensor (.packet .unit (atomCode a)) (.packet .unit (atomCode a))) := by
  intro formed
  simpa [nestedDuplicate, Value.uses] using formed.2

theorem captured_owner_duplication_rejected :
    ¬ (Value.tensor (.suspend (.var 0)) (.suspend (.var 0)) : Value Nat Nat 0 2).Formed
      Fin.elim0 twoTypes (.tensor (.closure (atomCode a)) (.closure (atomCode a))) := by
  intro formed
  simpa [Value.uses] using formed.2

private def hiddenTypes : ResourceContext Nat Nat 0 2 :=
  Fin.cases (.closure (atomCode a)) (fun _ => atomCode a)
private def hiddenOwners : ResourceEnvironment Nat Nat 2 :=
  Fin.cases (.closure (.owner a)) (fun _ => .owner a)

theorem captured_context_alias_rejected :
    hiddenOwners.Matches (Fin.elim0 : DataEnvironment Nat Nat 0) hiddenTypes ∧
      ¬ Context.Realizes Fin.elim0 hiddenTypes Fin.elim0 hiddenOwners := by
  constructor
  · intro i
    fin_cases i <;> exact ⟨rfl, rfl⟩
  · intro related
    have duplicated : ¬ hiddenOwners.names.Nodup := by decide
    exact duplicated related.2.2

theorem suspension_force_is_typed :
    (Value.force (.suspend pairValue)).Formed Fin.elim0 twoTypes pairCode :=
  ⟨.force (.suspend pairValue_formed.1), pairValue_formed.2⟩

theorem suspension_force_preserves_both_owners :
    (Value.force (.suspend pairValue)).evaluate Fin.elim0 owners =
      some (.tensor (.owner a) (.owner b)) ∧
      (ResourceValue.closure (.tensor (.owner a) (.owner b))).occurrences = {a, b} := ⟨rfl, rfl⟩

private def receipt : DataEnvironment Nat Nat 1 := fun _ => .pair (.key a.key) (.rightName a.name)

theorem erased_receipt_cannot_mint (expr : Value Nat Nat 1 0) :
    expr.evaluate receipt Fin.elim0 ≠ some (.owner a) := by
  intro returned
  have empty := Value.empty_occurrences expr receipt (.owner a) returned
  simp [ResourceValue.occurrences] at empty

private def family (n : Nat) : ResourceCode Nat Nat (n + 1) :=
  .choose (.var 0) (atomCode a) (atomCode b)

private def packetCode : ResourceCode Nat Nat 0 := .packet .boolean (family 0)
private def repack : Value Nat Nat 1 1 := .packet .boolean (family 1) (.var 0) (.var 0)

private theorem repack_formed : Continuation.Formed Fin.elim0 Fin.elim0 .boolean (family 0) repack packetCode := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · exact ⟨rfl, atomCode_formed a _, atomCode_formed b _⟩
  · apply Value.HasType.packet
    · rfl
    · exact ⟨rfl, atomCode_formed a _, atomCode_formed b _⟩
    · exact .var 0 ⟨rfl, atomCode_formed a _, atomCode_formed b _⟩
  · decide
  · decide

private theorem empty_realizes : Context.Realizes
    (Fin.elim0 : DataContext 0) (Fin.elim0 : ResourceContext Nat Nat 0 0) Fin.elim0 Fin.elim0 := by
  refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
  decide

private def selected (flag : Bool) : ResourceValue Nat Nat := .owner (if flag then a else b)

private theorem selected_matches (flag : Bool) :
    packetCode.Matches Fin.elim0 (.packet (.boolean flag) (selected flag)) := by
  cases flag <;> simp [packetCode, family, selected, atomCode, ResourceCode.Matches,
    DataExpr.evaluate, DataEnvironment.extend, Data.type]

theorem actual_witness_dependent_return (flag : Bool) :
    ∃ value, repack.bindReturned Fin.elim0 Fin.elim0 (.returned (.packet (.boolean flag) (selected flag))) =
        some value ∧ packetCode.Matches Fin.elim0 value ∧ value.Unique ∧
      value.occurrences = repack.uses.bind
        (fun i => ((ResourceEnvironment.extend (Fin.elim0 : ResourceEnvironment Nat Nat 0) (selected flag)) i).occurrences) := by
  apply actual_return_substitution repack_formed Fin.elim0 Fin.elim0 empty_realizes
    (.boolean flag) (selected flag) (selected_matches flag)
  cases flag <;> decide

theorem wrong_actual_witness_rejected :
    ¬ packetCode.Matches Fin.elim0 (.packet (.boolean false) (.owner a)) := by
  simp [packetCode, family, atomCode, a, b, ResourceCode.Matches, DataExpr.evaluate,
    DataEnvironment.extend]

theorem actual_payload_moved_once :
    (selected false).occurrences = (selected false).occurrences +
      (repack.uses.erase 0).bind
        (fun i => ((ResourceEnvironment.extend (Fin.elim0 : ResourceEnvironment Nat Nat 0) (selected false)) i).occurrences) ∧
      (0 : Fin 1) ∉ repack.uses.erase 0 := by
  exact Continuation.Formed.payload_once repack_formed Fin.elim0 Fin.elim0 (.boolean false)
    (selected false) (.packet (.boolean false) (selected false)) rfl

private def frameTypes : ResourceContext Nat Nat 0 1 := fun _ => atomCode a
private def frameOwners : ResourceEnvironment Nat Nat 1 := fun _ => .owner a
private def withFrame : Value Nat Nat 1 2 := .tensor
  (.packet .boolean (family 1) (.var 0) (.var 0)) (.var 1)

private theorem withFrame_formed : Continuation.Formed Fin.elim0 frameTypes .boolean (family 0)
    withFrame (.tensor packetCode (atomCode a)) := by
  refine ⟨⟨rfl, atomCode_formed a _, atomCode_formed b _⟩, ⟨?_, ?_⟩, ?_⟩
  · apply Value.HasType.tensor
    · apply Value.HasType.packet
      · rfl
      · exact ⟨rfl, atomCode_formed a _, atomCode_formed b _⟩
      · exact .var 0 ⟨rfl, atomCode_formed a _, atomCode_formed b _⟩
    · exact .var 1 (atomCode_formed a _)
  · decide
  · decide

private theorem frame_realizes : Context.Realizes Fin.elim0 frameTypes Fin.elim0 frameOwners := by
  refine ⟨fun i => Fin.elim0 i, fun _ => ⟨rfl, rfl⟩, ?_⟩
  decide

theorem actual_return_with_outer_owner :
    withFrame.bindReturned Fin.elim0 frameOwners (.returned (.packet (.boolean false) (.owner b))) =
        some (.tensor (.packet (.boolean false) (.owner b)) (.owner a)) ∧
      (ResourceCode.tensor packetCode (atomCode a)).Matches Fin.elim0
        (.tensor (.packet (.boolean false) (.owner b)) (.owner a)) ∧
      (ResourceValue.tensor (.packet (.boolean false) (.owner b)) (.owner a)).Unique ∧
      (ResourceValue.tensor (.packet (.boolean false) (.owner b)) (.owner a)).occurrences = {b, a} := by
  obtain ⟨value, returned, matched, unique, inventory⟩ := actual_return_substitution withFrame_formed
    Fin.elim0 frameOwners frame_realizes (.boolean false) (.owner b) (selected_matches false) (by decide)
  change some (.tensor (.packet (.boolean false) (.owner b)) (.owner a)) = some value at returned
  cases returned
  exact ⟨rfl, matched, unique, rfl⟩

private def nested : Value Nat Nat 0 2 :=
  .packet .unit (.closure (.packet .unit pairCode)) (.literal .unit)
    (.suspend (.packet .unit pairCode (.literal .unit) pairValue))

theorem nested_packet_capture_is_typed :
    nested.Formed Fin.elim0 twoTypes (.packet .unit (.closure (.packet .unit pairCode))) := by
  refine ⟨?_, pairValue_formed.2⟩
  apply Value.HasType.packet
  · rfl
  · exact ⟨atomCode_formed a _, atomCode_formed b _⟩
  · apply Value.HasType.suspend
    apply Value.HasType.packet
    · rfl
    · exact ⟨atomCode_formed a _, atomCode_formed b _⟩
    · exact pairValue_formed.1

theorem nested_packet_capture_preserves_inventory :
    nested.evaluate Fin.elim0 owners =
      some (.packet .unit (.closure (.packet .unit (.tensor (.owner a) (.owner b))))) ∧
      (ResourceValue.packet .unit (.closure (.packet .unit (.tensor (.owner a) (.owner b))))).Unique := by
  exact ⟨rfl, Value.evaluate_unique (env := Fin.elim0) nested_packet_capture_is_typed.2 owners_realize.2.2 rfl⟩

private def indices : DataContext 2 := Fin.cases .key (fun _ => .rightName)
private def reverseIndices : DataContext 2 := Fin.cases .rightName (fun _ => .key)
private def indexedCode : ResourceCode Nat Nat 2 := .owner (.var 0) (.var 1)
private def indexSwap : Fin 2 → DataExpr Nat Nat 2 := Fin.cases (.var 1) (fun _ => .var 0)
private def indexedTypes : ResourceContext Nat Nat 2 1 := fun _ => indexedCode

private theorem indexSwap_typed : ∀ i, (indexSwap i).Formed reverseIndices (indices i) := by
  intro i
  fin_cases i <;> rfl

theorem dependency_preserving_renaming :
    ((Value.var 0 : Value Nat Nat 2 1).substitute_data indexSwap).Formed reverseIndices
      (fun i => (indexedTypes i).substitute indexSwap) (indexedCode.substitute indexSwap) ∧
      (indexedCode.substitute indexSwap).Matches
        (Fin.cases (.rightName a.name) (fun _ => .key a.key)) (.owner a) := by
  constructor
  · apply Value.Formed.substitute_data (entries := indexSwap_typed)
    exact ⟨.var 0 ⟨rfl, rfl⟩, by decide⟩
  · exact ⟨rfl, rfl⟩

private def pairedDatum (left right : Association Nat Nat) : Data Nat Nat :=
  .pair (.pair (.key left.key) (.rightName left.name))
    (.pair (.key right.key) (.rightName right.name))

private def pairedBody : ResourceCode Nat Nat 1 := .tensor
  (.owner (.first (.first (.var 0))) (.second (.first (.var 0))))
  (.owner (.first (.second (.var 0))) (.second (.second (.var 0))))

private def pairedCode : ResourceCode Nat Nat 0 :=
  .packet (.pair (.pair .key .rightName) (.pair .key .rightName)) pairedBody

private def pairedPacket (witnessLeft witnessRight payloadLeft payloadRight : Association Nat Nat) :
    ResourceValue Nat Nat :=
  .packet (pairedDatum witnessLeft witnessRight) (.tensor (.owner payloadLeft) (.owner payloadRight))

theorem dependent_two_owner_permutation_control :
    pairedCode.Formed Fin.elim0 ∧
      (pairedPacket a b b a).Unique ∧
      (pairedPacket a b b a).occurrences = (pairedPacket a b a b).occurrences ∧
      pairedCode.Matches Fin.elim0 (pairedPacket a b a b) ∧
      pairedCode.Matches Fin.elim0 (pairedPacket b a b a) ∧
      ¬ pairedCode.Matches Fin.elim0 (pairedPacket a b b a) := by
  refine ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, by unfold ResourceValue.Unique; decide, by decide, ?_, ?_, ?_⟩
  · exact ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · simp [pairedCode, pairedBody, pairedPacket, pairedDatum, a, b,
      ResourceCode.Matches, DataExpr.evaluate, DataEnvironment.extend]

theorem fault_residual_has_no_success_binding :
    repack.bindReturned Fin.elim0 Fin.elim0 (.fault (.tensor (.owner a) (.owner b))) = none ∧
      (ResourceValue.tensor (.owner a) (.owner b)).occurrences = {a, b} := ⟨rfl, rfl⟩

theorem nonreturning_has_no_success_binding :
    repack.bindReturned Fin.elim0 Fin.elim0 .nonreturning = none := rfl

end Minerva.Process.Packet.Examples

/-- info: 'Minerva.Process.Packet.Examples.two_owners_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.two_owners_form
/-- info: 'Minerva.Process.Packet.Examples.two_owners_return_exact_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.two_owners_return_exact_inventory
/-- info: 'Minerva.Process.Packet.Examples.same_counts_wrong_association_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.same_counts_wrong_association_rejected
/-- info: 'Minerva.Process.Packet.Examples.coherent_typed_permutation_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.coherent_typed_permutation_accepted
/-- info: 'Minerva.Process.Packet.Examples.unchanged_associations_reject_swapped_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.unchanged_associations_reject_swapped_substitution
/-- info: 'Minerva.Process.Packet.Examples.duplicate_substitution_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.duplicate_substitution_rejected
/-- info: 'Minerva.Process.Packet.Examples.same_owner_twice_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.same_owner_twice_rejected
/-- info: 'Minerva.Process.Packet.Examples.duplicate_nested_fields_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.duplicate_nested_fields_rejected
/-- info: 'Minerva.Process.Packet.Examples.captured_owner_duplication_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.captured_owner_duplication_rejected
/-- info: 'Minerva.Process.Packet.Examples.captured_context_alias_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.captured_context_alias_rejected
/-- info: 'Minerva.Process.Packet.Examples.suspension_force_is_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.suspension_force_is_typed
/-- info: 'Minerva.Process.Packet.Examples.suspension_force_preserves_both_owners' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.suspension_force_preserves_both_owners
/-- info: 'Minerva.Process.Packet.Examples.erased_receipt_cannot_mint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.erased_receipt_cannot_mint
/-- info: 'Minerva.Process.Packet.Examples.actual_witness_dependent_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.actual_witness_dependent_return
/-- info: 'Minerva.Process.Packet.Examples.wrong_actual_witness_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.wrong_actual_witness_rejected
/-- info: 'Minerva.Process.Packet.Examples.actual_payload_moved_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.actual_payload_moved_once
/-- info: 'Minerva.Process.Packet.Examples.actual_return_with_outer_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.actual_return_with_outer_owner
/-- info: 'Minerva.Process.Packet.Examples.nested_packet_capture_is_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.nested_packet_capture_is_typed
/-- info: 'Minerva.Process.Packet.Examples.nested_packet_capture_preserves_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.nested_packet_capture_preserves_inventory
/-- info: 'Minerva.Process.Packet.Examples.dependency_preserving_renaming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.dependency_preserving_renaming
/-- info: 'Minerva.Process.Packet.Examples.dependent_two_owner_permutation_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.dependent_two_owner_permutation_control
/-- info: 'Minerva.Process.Packet.Examples.fault_residual_has_no_success_binding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.fault_residual_has_no_success_binding
/-- info: 'Minerva.Process.Packet.Examples.nonreturning_has_no_success_binding' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Examples.nonreturning_has_no_success_binding

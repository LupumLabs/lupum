import Minerva.Affect.StableAppend.Vector
import MinervaOrder.FutureEvidenceAssignment

/-!
Historical descriptors form dependent vectors without preserving discarded live support.
The historical occurrence is retained data, not current-profile membership evidence.
-/

namespace Minerva.Affect.StableAppend.Examples

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement Assignment.TwoWorlds

private abbrev history : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj (Fin 3)
private abbrev historicalContext := CategoryOfElements.π (FutureEvidence.diagram entries) ⋙ history
private abbrev liveContext := reindex (totalProjection historicalContext) (Assignment.assign entries)
private abbrev parentContext := negativeComprehension liveContext

private def parentFamily :
    NegativeFamily (NegativeTail.constant history) liveContext :=
  NegativeFamily.ofTail (NegativeTail.constant history) (Assignment.assignTail entries)

private abbrev parent := parentFamily.tail

private def descriptor : Descriptor parent (Fin 3) := parentFamily.projection

private def element (d : Fin 3) (i : Fin d.val) : Type := Fin (d.val + i.val + 8)

private def payload (d : Fin 3) : Vector Fin.val element d :=
  fun i => ⟨7 + i.val, by omega⟩

private def vectors := vectorNegativeFamily descriptor Fin.val element

private def zeroAssignment : Assignment both where
  app _ _ _ := 0
  coherent _ _ _ _ := rfl

private def oneAssignment : Assignment both where
  app _ _ _ := 1
  coherent _ _ _ _ := rfl

private def falseOnly : Behavior entries 0 where
  app _ := {false}
  transport := by
    intro d e f g a member
    exact member

private def falseIncluded : falseOnly.Included both := by
  intro d f a member
  exact mem_carrier a

private def emptyIncluded : (Behavior.empty : Behavior entries (0 : Fin 2)).Included both :=
  fun _ _ => Finset.empty_subset _

private def strictProfile : Refinement entries 0 := ⟨falseOnly, both, falseIncluded⟩
private def emptyProfile : Refinement entries 0 := ⟨Behavior.empty, both, emptyIncluded⟩

private def upper : (FutureEvidence.diagram entries).Elements := ⟨0, both⟩
private def narrow : (FutureEvidence.diagram entries).Elements := ⟨0, falseOnly⟩
private def absent : (FutureEvidence.diagram entries).Elements := ⟨0, Behavior.empty⟩

private def parentValue (d : Fin 3) (live : Assignment both) : parentContext.obj upper :=
  ⟨d, live⟩

private def point (d : Fin 3) (live : Assignment both) :
    (totalFunctor parentContext).Elements := ⟨0, ⟨both, parentValue d live⟩⟩

private def advance : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

private def future (d : Fin 3) (live : Assignment both) :
    (totalFunctor parentContext).Elements :=
  ⟨1, (totalFunctor parentContext).map advance (point d live).2⟩

private def step (d : Fin 3) (live : Assignment both) :
    point d live ⟶ future d live :=
  CategoryOfElements.homMk _ _ advance rfl

private def vectorAt (d : Fin 3) (live : Assignment both) :
    (vectorFamily descriptor Fin.val element).obj (point d live) := payload d

private abbrev jointContext := negativeComprehension (vectorFamily descriptor Fin.val element)

private def joint (d : Fin 3) (live : Assignment both) : jointContext.obj upper :=
  ⟨parentValue d live, vectorAt d live⟩

private def worldUpper : (FutureEvidence.diagram entries).Elements :=
  ⟨1, (FutureEvidence.diagram entries).map advance both⟩

private def upperStep : upper ⟶ worldUpper := CategoryOfElements.homMk _ _ advance rfl

private def restrictedParent (d : Fin 3) (live : Assignment both) : parentContext.obj narrow :=
  parent.restriction.app ⟨0, strictProfile⟩ (parentValue d live)

private def restrictedPoint (d : Fin 3) (live : Assignment both) :
    (totalFunctor parentContext).Elements := ⟨0, ⟨falseOnly, restrictedParent d live⟩⟩

private def restrictedVector (d : Fin 3) (live : Assignment both) :
    (vectorFamily descriptor Fin.val element).obj (restrictedPoint d live) :=
  vectors.restrictArgument ⟨0, strictProfile⟩ (parentValue d live) (vectorAt d live)

private def mixedSource (d : Fin 3) (live : Assignment both) :
    (tailContext parentContext).Elements := ⟨0, ⟨strictProfile, parentValue d live⟩⟩

private def mixedTarget (d : Fin 3) (live : Assignment both) :
    (tailContext parentContext).Elements :=
  ⟨1, (tailContext parentContext).map advance (mixedSource d live).2⟩

private def mixedStep (d : Fin 3) (live : Assignment both) :
    mixedSource d live ⟶ mixedTarget d live := CategoryOfElements.homMk _ _ advance rfl

private def worldThenRestrict :=
  vectors.restriction.app (mixedTarget 2 lengths)
    ((reindex (largerTail parentContext) (vectorFamily descriptor Fin.val element)).map
      (mixedStep 2 lengths) (vectorAt 2 lengths))

private def restrictThenWorld :=
  (reindex (smallerTail parentContext parent) (vectorFamily descriptor Fin.val element)).map
    (mixedStep 2 lengths) (vectors.restriction.app (mixedSource 2 lengths) (vectorAt 2 lengths))

private theorem false_restrictions_agree :
    Assignment.restrict falseIncluded lengths = Assignment.restrict falseIncluded oneAssignment := by
  apply Assignment.ext
  intro d f a member
  change a ∈ ({false} : Finset Bool) at member
  have same : a = false := Finset.mem_singleton.mp member
  subst a
  rfl

private theorem empty_restrictions_agree :
    Assignment.restrict emptyIncluded lengths = Assignment.restrict emptyIncluded zeroAssignment := by
  apply Assignment.ext
  intro d f a member
  exact False.elim (Finset.notMem_empty a member)

private theorem lengths_ne_one : lengths ≠ oneAssignment := by
  intro same
  have read := congrArg (fun a => Assignment.lookup a (witness true)) same
  exact (by decide : (2 : Nat) ≠ 1) read

private theorem lengths_ne_zero : lengths ≠ zeroAssignment := by
  intro same
  have read := congrArg (fun a => Assignment.lookup a (witness false)) same
  exact (by decide : (1 : Nat) ≠ 0) read

private theorem false_profile_strict : falseOnly ≠ both := by
  intro same
  have sets : ({false} : Finset Bool) = carrier :=
    congrArg (fun R : Behavior entries 0 => R.app (𝟙 (0 : Fin 2))) same
  have impossible : true ∈ ({false} : Finset Bool) := by
    rw [sets]
    exact mem_carrier true
  exact (by decide : true ∉ ({false} : Finset Bool)) impossible

/-- The actual family forms lengths zero, one and two with ordered indexed elements. -/
theorem nonconstant_lengths_and_coordinates :
    read descriptor upper (parentValue 0 lengths) = 0 ∧
      read descriptor upper (parentValue 1 lengths) = 1 ∧
      read descriptor upper (parentValue 2 lengths) = 2 ∧
      (∀ v : (vectorFamily descriptor Fin.val element).obj (point 0 lengths),
        v = vectorAt 0 lengths) ∧
      ((vectorAt 1 lengths) (0 : Fin 1)).val = 7 ∧
      ((vectorAt 2 lengths) (0 : Fin 2)).val = 7 ∧
      ((vectorAt 2 lengths) (1 : Fin 2)).val = 8 ∧
      ((vectorAt 2 lengths) (0 : Fin 2)).val ≠ ((vectorAt 2 lengths) (1 : Fin 2)).val := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, by decide⟩
  intro v
  exact vector_zero_unique Fin.val element 0 rfl v (vectorAt 0 lengths)

/-- Both coordinates and the actual joint parent cross the genuine world arrow. -/
theorem world_transport_preserves_coordinates_and_parent :
    (point 2 lengths).1 ≠ (future 2 lengths).1 ∧
      (∀ i : Fin 2,
        ((vectorFamily descriptor Fin.val element).map (step 2 lengths) (vectorAt 2 lengths)) i =
          elementTransport Fin.val element (read_total descriptor (step 2 lengths)) i
            ((vectorAt 2 lengths) (coordinate Fin.val (read_total descriptor (step 2 lengths)) i))) ∧
      (((vectorFamily descriptor Fin.val element).map (step 2 lengths)
        (vectorAt 2 lengths)) (0 : Fin 2)).val = 7 ∧
      (((vectorFamily descriptor Fin.val element).map (step 2 lengths)
        (vectorAt 2 lengths)) (1 : Fin 2)).val = 8 ∧
      (jointContext.map upperStep (joint 2 lengths)).1 =
        parentContext.map upperStep (parentValue 2 lengths) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro i
    exact vector_world_apply descriptor Fin.val element (step 2 lengths) (vectorAt 2 lengths) i
  · rw [vector_world_apply]
    rfl
  · rw [vector_world_apply]
    rfl
  · exact vectors.projection.map.naturality_apply upperStep (joint 2 lengths)

/-- Strict restriction forgets a live entry while the historical vector uses the same numeral. -/
theorem strict_restriction_preserves_history_and_coordinates :
    falseOnly ≠ both ∧ lengths ≠ oneAssignment ∧
      restrictedParent 2 lengths = restrictedParent 2 oneAssignment ∧
      read descriptor narrow (restrictedParent 2 lengths) = 2 ∧
      (∀ i : Fin 2, (restrictedVector 2 lengths) i =
        elementTransport Fin.val element
          (read_restrict descriptor ⟨0, strictProfile⟩ (parentValue 2 lengths)) i
          ((vectorAt 2 lengths)
            (coordinate Fin.val
              (read_restrict descriptor ⟨0, strictProfile⟩ (parentValue 2 lengths)) i))) ∧
      ((restrictedVector 2 lengths) (0 : Fin 2)).val = 7 ∧
      ((restrictedVector 2 lengths) (1 : Fin 2)).val = 8 ∧
      (vectors.tail.restriction.app ⟨0, strictProfile⟩ (joint 2 lengths)).1 =
        restrictedParent 2 lengths := by
  refine ⟨false_profile_strict, lengths_ne_one, ?_, rfl, ?_, ?_, ?_, rfl⟩
  · exact congrArg (fun a => (⟨(2 : Fin 3), a⟩ : parentContext.obj narrow))
      false_restrictions_agree
  · intro i
    exact vector_restriction_apply descriptor Fin.val element ⟨0, strictProfile⟩
      (parentValue 2 lengths) (vectorAt 2 lengths) i
  · rfl
  · rfl

/-- The mixed square uses the derived negative family and its actual world maps. -/
theorem world_restriction_square :
    worldThenRestrict = restrictThenWorld ∧
      (worldThenRestrict (0 : Fin 2)).val = 7 ∧ (worldThenRestrict (1 : Fin 2)).val = 8 ∧
      (restrictThenWorld (0 : Fin 2)).val = 7 ∧ (restrictThenWorld (1 : Fin 2)).val = 8 := by
  have square : worldThenRestrict = restrictThenWorld := by
    dsimp only [worldThenRestrict, restrictThenWorld]
    exact vectors.restriction.naturality_apply (mixedStep 2 lengths) (vectorAt 2 lengths)
  refine ⟨square, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rw [← square]
    rfl
  · rw [← square]
    rfl

/-- Empty children retain their parents; the next descriptor retains this actual child. -/
theorem joint_retention_and_zero_length_distinction :
    vectors.projection.map.app upper (joint 0 lengths) = parentValue 0 lengths ∧
      vectorAt 0 lengths = vectorAt 0 zeroAssignment ∧
      joint 0 lengths ≠ joint 0 zeroAssignment ∧
      vectors.tail.restriction.app ⟨0, emptyProfile⟩ (joint 1 lengths) ≠
        vectors.tail.restriction.app ⟨0, emptyProfile⟩ (joint 2 lengths) ∧
      read (jointPacketDescriptor descriptor (Vector Fin.val element)) upper (joint 2 lengths) =
        ⟨(2 : Fin 3), payload 2⟩ ∧
      ((read (jointPacketDescriptor descriptor (Vector Fin.val element)) upper
        (joint 2 lengths)).2 (0 : Fin 2)).val = 7 ∧
      ((read (jointPacketDescriptor descriptor (Vector Fin.val element)) upper
        (joint 2 lengths)).2 (1 : Fin 2)).val = 8 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · intro same
    have parents : parentValue 0 lengths = parentValue 0 zeroAssignment :=
      congrArg (fun p : jointContext.obj upper => p.1) same
    exact lengths_ne_zero (eq_of_heq (Sigma.mk.inj parents).2)
  · intro same
    have numbers : (1 : Nat) = 2 := congrArg (fun p => p.1.1.val) same
    exact (by decide : (1 : Nat) ≠ 2) numbers
  · exact jointPacketDescriptor_read descriptor (Vector Fin.val element) upper
      (parentValue 2 lengths) (vectorAt 2 lengths)

/-- Fully empty restriction rules out a readout distinguishing merged current assignments. -/
theorem merged_current_numbers_cannot_be_stable :
    parent.restriction.app ⟨0, emptyProfile⟩ (parentValue 2 lengths) =
        parent.restriction.app ⟨0, emptyProfile⟩ (parentValue 2 zeroAssignment) ∧
      Assignment.lookup lengths (witness false) = 1 ∧
      Assignment.lookup zeroAssignment (witness false) = 0 ∧
      ¬∃ d : Descriptor parent Nat,
        read d upper (parentValue 2 lengths) = 1 ∧
          read d upper (parentValue 2 zeroAssignment) = 0 := by
  have merged : parent.restriction.app ⟨0, emptyProfile⟩ (parentValue 2 lengths) =
      parent.restriction.app ⟨0, emptyProfile⟩ (parentValue 2 zeroAssignment) :=
    congrArg (fun a => (⟨(2 : Fin 3), a⟩ : parentContext.obj absent)) empty_restrictions_agree
  refine ⟨merged, rfl, rfl, ?_⟩
  rintro ⟨d, first, second⟩
  have same := read_coalesces d ⟨0, emptyProfile⟩
    (parentValue 2 lengths) (parentValue 2 zeroAssignment) merged
  change read d upper (parentValue 2 lengths) = read d upper (parentValue 2 zeroAssignment) at same
  rw [first, second] at same
  exact (by decide : (1 : Nat) ≠ 0) same

end Minerva.Affect.StableAppend.Examples

/-- info: 'Minerva.Affect.StableAppend.Examples.nonconstant_lengths_and_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.Examples.nonconstant_lengths_and_coordinates

/-- info: 'Minerva.Affect.StableAppend.Examples.world_transport_preserves_coordinates_and_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.Examples.world_transport_preserves_coordinates_and_parent

/-- info: 'Minerva.Affect.StableAppend.Examples.strict_restriction_preserves_history_and_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.Examples.strict_restriction_preserves_history_and_coordinates

/-- info: 'Minerva.Affect.StableAppend.Examples.world_restriction_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.Examples.world_restriction_square

/-- info: 'Minerva.Affect.StableAppend.Examples.joint_retention_and_zero_length_distinction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.Examples.joint_retention_and_zero_length_distinction

/-- info: 'Minerva.Affect.StableAppend.Examples.merged_current_numbers_cannot_be_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.Examples.merged_current_numbers_cannot_be_stable

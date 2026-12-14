import Minerva.Affect.StableAppend.Positive
import MinervaOrder.FutureEvidenceAssignment

/-!
Observable controls for reusable stable children and noncomputable free behavior semantics.
Child round trips at a specified parent do not invert a coalescing parent restriction.
-/

namespace Minerva.Affect.StableAppend.PositiveExamples

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension Assignment.TwoWorlds

private abbrev history : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj (Fin 3)
private abbrev historicalContext := CategoryOfElements.π (FutureEvidence.diagram entries) ⋙ history
private abbrev liveContext := reindex (totalProjection historicalContext) (Assignment.assign entries)
private abbrev parentContext := negativeComprehension liveContext

private def parentFamily : NegativeFamily (NegativeTail.constant history) liveContext :=
  NegativeFamily.ofTail (NegativeTail.constant history) (Assignment.assignTail entries)

private abbrev parent := parentFamily.tail
private def descriptor : Descriptor parent (Fin 3) := parentFamily.projection
private abbrev bits (d : Fin 3) : Type := Vector (fun a : Fin 3 => a.val) (fun _ _ => Bool) d
private def fillBits (d : Fin 3) (bit : Bool) : bits d :=
  fun i => if i.val = 0 then bit else false
private abbrev child := family descriptor bits
private abbrev negative := negativeFamily descriptor bits
private abbrev positive := positiveValueFamily descriptor bits
private noncomputable abbrev free := freeFamily descriptor bits
private noncomputable abbrev motive := monad.free.obj child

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

private def strictProfile : Refinement entries 0 := ⟨falseOnly, both, falseIncluded⟩
private def upper : (FutureEvidence.diagram entries).Elements := ⟨0, both⟩
private def parentValue (live : Assignment both) : parentContext.obj upper := ⟨(2 : Fin 3), live⟩
private def source : (tailContext parentContext).Elements := ⟨0, ⟨strictProfile, parentValue lengths⟩⟩
private def alternate : (tailContext parentContext).Elements :=
  ⟨0, ⟨strictProfile, parentValue oneAssignment⟩⟩

private def advance : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
private def future : (tailContext parentContext).Elements :=
  ⟨1, (tailContext parentContext).map advance source.2⟩
private def shift : source ⟶ future := CategoryOfElements.homMk _ _ advance rfl

private abbrev smallerPoint (x : (tailContext parentContext).Elements) :=
  (CategoryOfElements.map (smallerTail parentContext parent)).obj x

private abbrev largerPoint (x : (tailContext parentContext).Elements) :=
  (CategoryOfElements.map (largerTail parentContext)).obj x

private def bitAt (x : (totalFunctor parentContext).Elements) (bit : Bool) : child.obj x :=
  fillBits (read descriptor ⟨x.1, x.2.1⟩ x.2.2) bit

private theorem fillBits_cast {a b : Fin 3} (same : a = b) (bit : Bool) :
    cast (congrArg bits same) (fillBits a bit) = fillBits b bit := by
  cases same
  rfl

private theorem bitAt_world {x y : (totalFunctor parentContext).Elements} (f : x ⟶ y)
    (bit : Bool) : child.map f (bitAt x bit) = bitAt y bit := by
  rw [family_map]
  exact fillBits_cast (read_total descriptor f) bit

private theorem bitAt_positive (x : (tailContext parentContext).Elements) (bit : Bool) :
    positive.transport.app x (bitAt (smallerPoint x) bit) = bitAt (largerPoint x) bit := by
  rw [positive_transport]
  exact fillBits_cast (read_restrict descriptor ⟨x.1, x.2.1⟩ x.2.2).symm bit

private theorem live_restrictions_agree :
    Assignment.restrict falseIncluded lengths = Assignment.restrict falseIncluded oneAssignment := by
  apply Assignment.ext
  intro d f a member
  change a ∈ ({false} : Finset Bool) at member
  have same : a = false := Finset.mem_singleton.mp member
  subst a
  rfl

private theorem live_parents_differ : parentValue lengths ≠ parentValue oneAssignment := by
  intro same
  have lives : lengths = oneAssignment := eq_of_heq (Sigma.mk.inj same).2
  have values := congrArg (fun a => Assignment.lookup a (witness true)) lives
  exact (by decide : (2 : Nat) ≠ 1) values

private theorem parents_merge : parent.restriction.app ⟨0, strictProfile⟩ (parentValue lengths) =
    parent.restriction.app ⟨0, strictProfile⟩ (parentValue oneAssignment) :=
  congrArg (fun a => (⟨(2 : Fin 3), a⟩ : parentContext.obj ⟨0, falseOnly⟩)) live_restrictions_agree

private noncomputable def many : Behavior child (smallerPoint source) :=
  (Behavior.pure (bitAt (smallerPoint source) false)).union
    (Behavior.pure (bitAt (smallerPoint source) true))

private noncomputable abbrev moved := free.transport.f.app source many
private abbrev lowerArrow := (CategoryOfElements.map (smallerTail parentContext parent)).map shift
private abbrev upperArrow := (CategoryOfElements.map (largerTail parentContext)).map shift

open scoped Classical in
private theorem many_future : many.app lowerArrow =
    {bitAt (smallerPoint future) false, bitAt (smallerPoint future) true} := by
  classical
  change ({child.map lowerArrow (bitAt (smallerPoint source) false)} ∪
    {child.map lowerArrow (bitAt (smallerPoint source) true)}) = _
  rw [bitAt_world, bitAt_world]
  exact Finset.singleton_union _ _

open scoped Classical in
private theorem moved_future : moved.app upperArrow =
    {bitAt (largerPoint future) false, bitAt (largerPoint future) true} := by
  classical
  change ((freeFamily descriptor bits).transport.f.app source many).app upperArrow = _
  rw [free_future, many_future]
  change ({fillBits 2 false, fillBits 2 true} : Finset (bits 2)).image id = _
  exact Finset.image_id

private theorem future_bits_differ :
    bitAt (largerPoint future) false ≠ bitAt (largerPoint future) true := by
  intro same
  have value := congrArg (fun v => v (0 : Fin 2)) same
  exact Bool.false_ne_true value

private theorem moved_not_pure (v : child.obj (largerPoint source)) :
    moved ≠ Behavior.pure v := by
  classical
  intro same
  have first : bitAt (largerPoint future) false ∈ moved.app upperArrow := by
    rw [moved_future]
    exact Finset.mem_insert_self _ _
  have second : bitAt (largerPoint future) true ∈ moved.app upperArrow := by
    rw [moved_future]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr trivial
  rw [same] at first second
  exact future_bits_differ ((Finset.mem_singleton.mp first).trans
    (Finset.mem_singleton.mp second).symm)

private theorem many_not_pure (v : child.obj (smallerPoint source)) : many ≠ Behavior.pure v := by
  intro same
  have movedSame := congrArg (fun R : Behavior child (smallerPoint source) =>
    free.transport.f.app source R) same
  exact moved_not_pure (positive.transport.app source v)
    (movedSame.trans (free_pure descriptor bits source v))

private noncomputable def nestedOriginal : Behavior (FutureEvidence.diagram child) (smallerPoint source) :=
  (Behavior.pure many).union (Behavior.pure (Behavior.pure (bitAt (smallerPoint source) false)))

private noncomputable abbrev lowMotive := (Algebra.reindex (smallerTail parentContext parent)).obj motive
private noncomputable abbrev highMotive := (Algebra.reindex (largerTail parentContext)).obj motive

open scoped Classical in
private theorem nested_current : nestedOriginal.app (𝟙 (smallerPoint source)) =
    ({many, Behavior.pure (bitAt (smallerPoint source) false)} : Finset (Behavior child (smallerPoint source))) := by
  classical
  change ({(FutureEvidence.diagram child).map (𝟙 _) many} ∪
    {(FutureEvidence.diagram child).map (𝟙 _) (Behavior.pure (bitAt (smallerPoint source) false))}) = _
  rw [(FutureEvidence.diagram child).map_id_apply, (FutureEvidence.diagram child).map_id_apply]
  exact Finset.singleton_union _ _

private noncomputable def nested : Behavior lowMotive.A source :=
  nestedOriginal.precompose (CategoryOfElements.map (smallerTail parentContext parent))

private noncomputable def flattened := lowMotive.a.app source nested

private theorem flattened_eq_many : flattened = many := by
  classical
  unfold flattened
  rw [Algebra.reindex_action]
  change ((nestedOriginal.precompose (CategoryOfElements.map (smallerTail parentContext parent))).extendContext
    (smallerTail parentContext parent)).join = many
  rw [Behavior.extendContext_precompose]
  apply Behavior.ext
  intro y f
  change ({many.restrict f} ∪ {(Behavior.pure (bitAt (smallerPoint source) false)).restrict f} :
    Finset (Behavior child y)).biUnion (fun R => R.app (𝟙 y)) = many.app f
  rw [Finset.singleton_union, Finset.biUnion_insert, Finset.singleton_biUnion]
  change many.app (f ≫ 𝟙 y) ∪ {child.map (f ≫ 𝟙 y) (bitAt (smallerPoint source) false)} = many.app f
  rw [Category.comp_id]
  apply Finset.union_eq_left.mpr
  intro a member
  have same : a = child.map f (bitAt (smallerPoint source) false) := Finset.mem_singleton.mp member
  subst a
  exact Finset.mem_union_left _ (Finset.mem_singleton_self _)

private abbrev jointContext := negativeComprehension child
private def packetDescriptor := jointPacketDescriptor descriptor bits
private def laterSize (packet : Σ d : Fin 3, bits d) : Nat :=
  if inhabited : 0 < packet.1.val then if packet.2 ⟨0, inhabited⟩ then 2 else 1 else 0
private def later (packet : Σ d : Fin 3, bits d) : Type := Fin (laterSize packet)
private def jointPoint (bit : Bool) : (totalFunctor jointContext).Elements :=
  ⟨0, ⟨both, ⟨parentValue lengths, bitAt (largerPoint source) bit⟩⟩⟩
private noncomputable def laterFree := freeFamily packetDescriptor later

private def jointSource (bit : Bool) : (tailContext jointContext).Elements :=
  ⟨0, ⟨strictProfile, ⟨parentValue lengths, bitAt (largerPoint source) bit⟩⟩⟩

private noncomputable def twoSection : Section motive.A where
  app x := ↾fun _ => (Behavior.pure (bitAt x false)).union (Behavior.pure (bitAt x true))
  naturality x y f := by
    classical
    apply ConcreteCategory.hom_ext
    intro _
    apply Behavior.ext
    intro z g
    change {child.map g (bitAt y false)} ∪ {child.map g (bitAt y true)} =
      {child.map (f ≫ g) (bitAt x false)} ∪ {child.map (f ≫ g) (bitAt x true)}
    rw [bitAt_world, bitAt_world, bitAt_world, bitAt_world]

private noncomputable def twoBody : Body motive :=
  SectionExtension.restrict (unitLift parentContext) motive.A twoSection

private def singletonIncluded : (Behavior.pure (B := entries) false).Included both :=
  singleton_included both false (mem_carrier false)

private def bodyPoint : (singletonContext parentContext).Elements :=
  ⟨0, ⟨false, parent.restriction.app
    ⟨0, ⟨Behavior.pure false, both, singletonIncluded⟩⟩ (parentValue lengths)⟩⟩

private def boundaryPoint := (CategoryOfElements.map (unitLift parentContext)).obj bodyPoint

open scoped Classical in
private theorem body_current : (twoBody.app bodyPoint PUnit.unit).app (𝟙 boundaryPoint) =
    ({bitAt boundaryPoint false, bitAt boundaryPoint true} : Finset (child.obj boundaryPoint)) := by
  change {child.map (𝟙 boundaryPoint) (bitAt boundaryPoint false)} ∪
    {child.map (𝟙 boundaryPoint) (bitAt boundaryPoint true)} = _
  rw [child.map_id_apply, child.map_id_apply]
  exact Finset.singleton_union _ _

private theorem boundary_bits_differ : bitAt boundaryPoint false ≠ bitAt boundaryPoint true := by
  intro same
  have value := congrArg (fun v => v (0 : Fin 2)) same
  exact Bool.false_ne_true value

private noncomputable abbrev extended := (freeExtension descriptor bits).1 twoBody
private noncomputable abbrev pulledMotive :=
  (Algebra.reindex (totalNatTrans negative.projection.map)).obj motive
private noncomputable def pulledBody : Body pulledMotive :=
  TailSubstitution.body negative.projection twoBody

private noncomputable abbrev pulled :=
  (pulledFreeExtension negative.projection descriptor bits).1 pulledBody

/-- Each inverse child map uses its specified parent although the parent map is noninjective. -/
theorem noninjective_parent_child_roundtrips :
    parentValue lengths ≠ parentValue oneAssignment ∧
      parent.restriction.app ⟨0, strictProfile⟩ (parentValue lengths) =
        parent.restriction.app ⟨0, strictProfile⟩ (parentValue oneAssignment) ∧
      positive.transport.app source
        (negative.restrictArgument ⟨0, strictProfile⟩ (parentValue lengths)
          (bitAt (largerPoint source) false)) = bitAt (largerPoint source) false ∧
      negative.restrictArgument ⟨0, strictProfile⟩ (parentValue oneAssignment)
        (positive.transport.app alternate (bitAt (smallerPoint alternate) true)) =
          bitAt (smallerPoint alternate) true ∧
      (positive.transport.app alternate (bitAt (smallerPoint alternate) true) (0 : Fin 2)) = true := by
  refine ⟨live_parents_differ, parents_merge, ?_, ?_, ?_⟩
  · exact positive_after_restriction descriptor bits ⟨0, strictProfile⟩ (parentValue lengths)
      (bitAt (largerPoint source) false)
  · exact restriction_after_positive descriptor bits ⟨0, strictProfile⟩ (parentValue oneAssignment)
      (bitAt (smallerPoint alternate) true)
  · rw [bitAt_positive]
    rfl

open scoped Classical in
/-- Free positive transport preserves both outcomes at the actual future endpoint. -/
theorem free_multi_outcome_future_image :
    source.1 ≠ future.1 ∧
      moved.app upperArrow =
        (many.app lowerArrow).image (positive.transport.app future) ∧
      moved.app upperArrow =
        {bitAt (largerPoint future) false, bitAt (largerPoint future) true} ∧
      (moved.app upperArrow).card = 2 ∧
      bitAt (largerPoint future) true (0 : Fin 2) = true ∧
      bitAt (largerPoint future) true (1 : Fin 2) = false ∧
      (∀ v : child.obj (largerPoint source), moved ≠ Behavior.pure v) := by
  refine ⟨by decide, ?_, moved_future, ?_, rfl, rfl, moved_not_pure⟩
  · exact free_future descriptor bits shift many
  · rw [moved_future]
    exact Finset.card_pair future_bits_differ

open scoped Classical in
/-- Full algebra transport acts on a nested computation containing a non-pure member. -/
theorem free_nested_action_contract :
    many ∈ nestedOriginal.app (𝟙 (smallerPoint source)) ∧
      Behavior.pure (bitAt (smallerPoint source) false) ∈
        nestedOriginal.app (𝟙 (smallerPoint source)) ∧
      (∀ v : child.obj (smallerPoint source), many ≠ Behavior.pure v) ∧
      flattened = many ∧
      (free.transport.f.app source flattened).app upperArrow =
        {bitAt (largerPoint future) false, bitAt (largerPoint future) true} ∧
      free.transport.f.app source flattened =
        highMotive.a.app source (nested.map free.transport.f) := by
  refine ⟨?_, ?_, many_not_pure, flattened_eq_many, ?_, ?_⟩
  · rw [nested_current]
    exact Finset.mem_insert_self _ _
  · have member : Behavior.pure (bitAt (smallerPoint source) false) ∈
        ({many, Behavior.pure (bitAt (smallerPoint source) false)} :
          Finset (Behavior child (smallerPoint source))) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact nested_current.symm ▸ member
  · rw [flattened_eq_many]
    exact moved_future
  · exact free_action descriptor bits source nested

/-- The later free motive reads the retained child, not just its historical occurrence. -/
theorem actual_child_changes_later_dimension :
    (read packetDescriptor upper (jointPoint false).2.2).1 = 2 ∧
      (read packetDescriptor upper (jointPoint true).2.2).1 = 2 ∧
      (read packetDescriptor upper (jointPoint false).2.2).2 (0 : Fin 2) = false ∧
      (read packetDescriptor upper (jointPoint true).2.2).2 (0 : Fin 2) = true ∧
      (family packetDescriptor later).obj (jointPoint false) = Fin 1 ∧
      (family packetDescriptor later).obj (jointPoint true) = Fin 2 ∧
      laterFree.transport.f.app (jointSource false) (Behavior.pure (0 : Fin 1)) =
        Behavior.pure (B := family packetDescriptor later) (c := jointPoint false) (0 : Fin 1) ∧
      laterFree.transport.f.app (jointSource true) (Behavior.pure (1 : Fin 2)) =
        Behavior.pure (B := family packetDescriptor later) (c := jointPoint true) (1 : Fin 2) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact free_pure packetDescriptor later (jointSource false) (0 : Fin 1)
  · exact free_pure packetDescriptor later (jointSource true) (1 : Fin 2)

open scoped Classical in
/-- The non-pure boundary is recovered; uniqueness retains its algebraicity premise. -/
theorem nonpure_extension_boundary_and_conditional_uniqueness :
    SectionExtension.restrict (unitLift parentContext) motive.A extended = twoBody ∧
      (extended.app boundaryPoint PUnit.unit).app (𝟙 boundaryPoint) =
        {bitAt boundaryPoint false, bitAt boundaryPoint true} ∧
      ((extended.app boundaryPoint PUnit.unit).app (𝟙 boundaryPoint)).card = 2 ∧
      AlgebraicSection.Algebraic free extended ∧
      (∀ s : Section motive.A, AlgebraicSection.Algebraic free s →
        SectionExtension.restrict (unitLift parentContext) motive.A s = twoBody → extended = s) := by
  have boundary := freeExtension_unit descriptor bits twoBody
  have value : extended.app boundaryPoint PUnit.unit = twoBody.app bodyPoint PUnit.unit :=
    congrArg (fun s => s.app bodyPoint PUnit.unit) boundary
  refine ⟨boundary, ?_, ?_, freeExtension_algebraic descriptor bits twoBody, ?_⟩
  · rw [value]
    exact body_current
  · rw [value, body_current]
    exact Finset.card_pair boundary_bits_differ
  · intro s algebraic specified
    exact freeExtension_unique descriptor bits twoBody algebraic specified

/-- Parent projection pulls the extension at its exact reindexed algebra carrier. -/
theorem admitted_projection_pull_retains_extension :
    SectionExtension.restrict (unitLift jointContext) pulledMotive.A pulled = pulledBody ∧
      pulled = FutureEvidence.Section.precompose
        (CategoryOfElements.map (totalNatTrans negative.projection.map)) extended ∧
      pulled.app (jointPoint true) PUnit.unit = extended.app (largerPoint source) PUnit.unit ∧
      pulled.app (jointPoint false) PUnit.unit = pulled.app (jointPoint true) PUnit.unit := by
  have comparison := freeExtension_pull negative.projection descriptor bits twoBody
  change pulled = FutureEvidence.Section.precompose
    (CategoryOfElements.map (totalNatTrans negative.projection.map)) extended at comparison
  refine ⟨(pulledFreeExtension negative.projection descriptor bits).2 pulledBody, comparison, ?_, ?_⟩
  · rw [comparison]
    rfl
  · rw [comparison]
    rfl

end Minerva.Affect.StableAppend.PositiveExamples

/-- info: 'Minerva.Affect.StableAppend.PositiveExamples.noninjective_parent_child_roundtrips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.PositiveExamples.noninjective_parent_child_roundtrips

/-- info: 'Minerva.Affect.StableAppend.PositiveExamples.free_multi_outcome_future_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.PositiveExamples.free_multi_outcome_future_image

/-- info: 'Minerva.Affect.StableAppend.PositiveExamples.free_nested_action_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.PositiveExamples.free_nested_action_contract

/-- info: 'Minerva.Affect.StableAppend.PositiveExamples.actual_child_changes_later_dimension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.PositiveExamples.actual_child_changes_later_dimension

/-- info: 'Minerva.Affect.StableAppend.PositiveExamples.nonpure_extension_boundary_and_conditional_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.PositiveExamples.nonpure_extension_boundary_and_conditional_uniqueness

/-- info: 'Minerva.Affect.StableAppend.PositiveExamples.admitted_projection_pull_retains_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.PositiveExamples.admitted_projection_pull_retains_extension

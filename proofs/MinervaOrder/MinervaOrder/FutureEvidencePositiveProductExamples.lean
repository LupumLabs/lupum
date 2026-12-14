import MinervaOrder.FutureEvidenceProductExtension

/-!
# Signed products retain future arguments and noninjective projections
-/

namespace MinervaOrder.FutureEvidence.PositiveProductExamples

open CategoryTheory FunctorToTypesSlice Refinement

private abbrev worlds := Finset Bool
private abbrev evidence : worlds ⥤ Type := (Functor.const worlds).obj PUnit

private def names : worlds ⥤ Type where
  obj V := {a : Bool // a ∈ V}
  map f := ↾fun a => ⟨a.val, (leOfHom f) a.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev tail :=
  CategoryOfElements.π (FutureEvidence.diagram evidence) ⋙ (Functor.const worlds).obj PUnit

private abbrev domain := CategoryOfElements.π (totalFunctor tail) ⋙ names

private def negative : NegativeTail tail :=
  NegativeTail.constant ((Functor.const worlds).obj PUnit)

private def arguments := NegativeFamily.constant negative names

private noncomputable def result := constantMotive (negativeComprehension domain)
  (monad.free.obj ((Functor.const ((Functor.const worlds).obj PUnit).Elements).obj Bool))

private noncomputable def positive : PositiveFamily arguments.tail result :=
  PositiveFamily.constant arguments.tail _

private def comparison : Refinement evidence ∅ :=
  ⟨Behavior.empty, Behavior.pure PUnit.unit, fun _ _ => Finset.empty_subset _⟩

private def root : (tailContext tail).Elements := ⟨∅, ⟨comparison, PUnit.unit⟩⟩

private noncomputable def returnsName :
    FutureFamily (CategoryOfElements.map (totalNatTrans arguments.projection.map)) result.A
      ((CategoryOfElements.map (smallerTail _ negative)).obj root) where
  app {d} _ := Behavior.pure d.2.2.2.val
  naturality {d e} _ g := by
    have same : d.2.2.2.val = e.2.2.2.val :=
      congrArg (fun x => x.2.2.val) g.property
    change (Behavior.pure d.2.2.2.val :
      Behavior ((Functor.const ((Functor.const worlds).obj PUnit).Elements).obj Bool)
        ⟨e.1, PUnit.unit⟩) = Behavior.pure e.2.2.2.val
    rw [same]

private noncomputable def functionValue :=
  (Algebra.dependentFamilyEquiv (totalNatTrans arguments.projection.map) result.A _).symm returnsName

private def future : (tailContext (negativeComprehension domain)).Elements :=
  ⟨{true}, ⟨(Refinement.diagram evidence).map (homOfLE (Finset.empty_subset _)) comparison,
    PUnit.unit, ⟨true, by change true ∈ ({true} : Finset Bool); simp⟩⟩⟩

private def reaches : root ⟶ (CategoryOfElements.map arguments.projection.onTail).obj future :=
  CategoryOfElements.homMk _ _ (homOfLE (Finset.empty_subset _)) rfl

theorem empty_current_future_evaluation :
    IsEmpty (names.obj ∅) ∧
      (Algebra.dependentFamilyEquiv (totalNatTrans arguments.projection.map) result.A
        ((CategoryOfElements.map (largerTail _)).obj root)
        ((arguments.productTransport positive.transport).f.app root functionValue)).app
          (FunctorToTypesFuturePullback.mapArrow arguments.projection.larger_square reaches) =
            Behavior.pure true := by
  refine ⟨⟨fun a => Finset.notMem_empty a.val a.property⟩, ?_⟩
  rw [NegativeFamily.productTransport_family]
  change (Algebra.dependentFamilyEquiv (totalNatTrans arguments.projection.map) result.A _
    ((Algebra.dependentFamilyEquiv (totalNatTrans arguments.projection.map) result.A _).symm returnsName)).app _ = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem noninjective_projection_admits_product :
    ¬ Function.Injective (arguments.projection.map.app ⟨{false, true}, Behavior.empty⟩) ∧
      Nonempty (PositiveFamily negative
        ((Algebra.dependentProduct (totalNatTrans arguments.projection.map)).obj result)) := by
  refine ⟨?_, ⟨arguments.positiveProduct positive⟩⟩
  intro injective
  have same := injective
    (a₁ := ⟨PUnit.unit, ⟨true, by change true ∈ ({false, true} : Finset Bool); simp⟩⟩)
    (a₂ := ⟨PUnit.unit, ⟨false, by change false ∈ ({false, true} : Finset Bool); simp⟩⟩) rfl
  have impossible : true = false := congrArg (fun x => x.2.val) same
  cases impossible

end MinervaOrder.FutureEvidence.PositiveProductExamples

/-- info: 'MinervaOrder.FutureEvidence.PositiveProductExamples.empty_current_future_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PositiveProductExamples.empty_current_future_evaluation

/-- info: 'MinervaOrder.FutureEvidence.PositiveProductExamples.noninjective_projection_admits_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PositiveProductExamples.noninjective_projection_admits_product

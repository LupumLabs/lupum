import MinervaOrder.FutureEvidenceNegativeProduct
import MinervaOrder.FutureEvidenceMembershipTransport

/-!
# Changing membership domains retain actual and future application
-/

namespace MinervaOrder.FutureEvidence.NegativeProductExamples

open CategoryTheory FunctorToTypesSlice Refinement

private abbrev worlds := Finset Bool
private abbrev evidence : worlds ⥤ Type := (Functor.const worlds).obj Bool
private abbrev tail :=
  CategoryOfElements.π (FutureEvidence.diagram evidence) ⋙ (Functor.const worlds).obj PUnit
private abbrev domain := MembershipTransport.generators tail

private def negative : NegativeTail tail :=
  NegativeTail.constant ((Functor.const worlds).obj PUnit)

private def arguments := MembershipTransport.valueFamily tail negative

private noncomputable def baseResult :=
  monad.free.obj ((Functor.const ((Functor.const worlds).obj PUnit).Elements).obj Bool)

private noncomputable def result :=
  (Algebra.reindex (totalProjection domain ≫ baseProjection tail)).obj baseResult

private noncomputable def resultFamily : NegativeResultFamily arguments result :=
  NegativeResultFamily.constant arguments baseResult

private def comparison (V : worlds) : Refinement evidence V where
  lower := {
    app {W} _ := W
    transport := by
      intro d e f g b member
      exact (leOfHom g) member }
  upper := {
    app _ := (Finset.univ : Finset Bool)
    transport := by
      intro d e f g b member
      exact Finset.mem_univ (α := Bool) _ }
  included := fun _ _ => Finset.subset_univ (α := Bool) _

private def root (V : worlds) : (tailContext tail).Elements := ⟨V, ⟨comparison V, PUnit.unit⟩⟩

private noncomputable def returnsMember (x : (totalFunctor tail).Elements) :
    FutureFamily (CategoryOfElements.map (totalProjection domain)) result.A x where
  app {d} _ := Behavior.pure d.2.2.val
  naturality {d e} _ g := by
    have same : d.2.2.val = e.2.2.val := congrArg (fun x => x.2.val) g.property
    change (Behavior.pure d.2.2.val :
      Behavior ((Functor.const ((Functor.const worlds).obj PUnit).Elements).obj Bool)
        ⟨e.1, PUnit.unit⟩) = (Behavior.pure e.2.2.val :
      Behavior ((Functor.const ((Functor.const worlds).obj PUnit).Elements).obj Bool)
        ⟨e.1, PUnit.unit⟩)
    rw [same]

private noncomputable def functionValue (x : (totalFunctor tail).Elements) :=
  (Algebra.dependentFamilyEquiv (totalProjection domain) result.A x).symm (returnsMember x)

private def current : (positiveContext negative domain).Elements :=
  ⟨{false}, ⟨(root {false}).2, ⟨false, by change false ∈ ({false} : Finset Bool); simp⟩⟩⟩

theorem included_member_evaluation :
    (Algebra.dependentProductEvaluation (totalProjection domain) result.A).app
        ((CategoryOfElements.map (positiveSource negative domain)).obj current)
        ((arguments.negativeProductTransport resultFamily.transport).f.app (root {false})
          (functionValue ((CategoryOfElements.map (largerTail tail)).obj (root {false})))) =
      Behavior.pure false := by
  erw [PositiveValueFamily.negativeProductTransport_evaluation]
  change (Algebra.dependentFamilyEquiv (totalProjection domain) result.A _
    ((Algebra.dependentFamilyEquiv (totalProjection domain) result.A _).symm (returnsMember _))).app _ = _
  rw [Equiv.apply_symm_apply]
  rfl

private def future : (positiveContext negative domain).Elements :=
  ⟨{true}, ⟨(tailContext tail).map (homOfLE (Finset.empty_subset _)) (root ∅).2,
    ⟨true, by change true ∈ ({true} : Finset Bool); simp⟩⟩⟩

private def reaches : root ∅ ⟶ (CategoryOfElements.map (positiveProjection negative domain)).obj future :=
  CategoryOfElements.homMk _ _ (homOfLE (Finset.empty_subset _)) rfl

theorem empty_current_future_evaluation :
    IsEmpty (domain.obj ((CategoryOfElements.map (smallerTail tail negative)).obj (root ∅))) ∧
      Nonempty (domain.obj ((CategoryOfElements.map (largerTail tail)).obj (root ∅))) ∧
      (Algebra.dependentFamilyEquiv (totalProjection domain) result.A
        ((CategoryOfElements.map (smallerTail tail negative)).obj (root ∅))
        ((arguments.negativeProductTransport resultFamily.transport).f.app (root ∅)
          (functionValue ((CategoryOfElements.map (largerTail tail)).obj (root ∅))))).app
            (FunctorToTypesFuturePullback.mapArrow positiveSource_projection.symm reaches) =
          Behavior.pure true := by
  refine ⟨⟨fun a => Finset.notMem_empty a.val a.property⟩, ⟨⟨true, Finset.mem_univ (α := Bool) _⟩⟩, ?_⟩
  erw [PositiveValueFamily.negativeProductTransport_family]
  change (Algebra.dependentFamilyEquiv (totalProjection domain) result.A _
    ((Algebra.dependentFamilyEquiv (totalProjection domain) result.A _).symm (returnsMember _))).app _ = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem membership_callable_admits_negative_tail :
    Nonempty (NegativeFamily negative ((Algebra.dependentProduct (totalProjection domain)).obj result).A) :=
  ⟨arguments.negativeProduct resultFamily⟩

end MinervaOrder.FutureEvidence.NegativeProductExamples

/-- info: 'MinervaOrder.FutureEvidence.NegativeProductExamples.included_member_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NegativeProductExamples.included_member_evaluation

/-- info: 'MinervaOrder.FutureEvidence.NegativeProductExamples.empty_current_future_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NegativeProductExamples.empty_current_future_evaluation

/-- info: 'MinervaOrder.FutureEvidence.NegativeProductExamples.membership_callable_admits_negative_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.NegativeProductExamples.membership_callable_admits_negative_tail

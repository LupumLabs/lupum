import MinervaOrder.FutureEvidenceTableSupport
import MinervaOrder.FutureEvidenceTableTransport
import MinervaOrder.RestrictedEvidenceStableArguments
import MinervaOrder.RestrictedEvidencePresentationExamples
import MinervaOrder.OccurrencePresentation

namespace MinervaOrder.FutureEvidence.TableSupportExamples

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

private abbrev context := RestrictedEvidence.Examples.merging
private abbrev arguments : context.Elements ⥤ Type := (Functor.const _).obj Unit
private abbrev source := totalFunctor arguments
private abbrev projection := totalProjection arguments
private abbrev values : source.Elements ⥤ Type := (Functor.const _).obj Bool
private noncomputable abbrev functions := (Algebra.valueDependentProduct projection).obj values

private theorem stable : Cartesian projection := by
  apply (cartesian_totalProjection_iff arguments).2
  intro s t f
  exact Function.bijective_id

private def indices (c : context.Elements) : Fin 1 ≃ CurrentArgument projection c where
  toFun _ := ⟨⟨c.2, ()⟩, rfl⟩
  invFun _ := 0
  left_inv i := Subsingleton.elim _ _
  right_inv := by
    rintro ⟨⟨e, a⟩, h⟩
    change e = c.2 at h
    subst e
    cases a
    rfl

private abbrev decode (c : context.Elements) (i : Fin 1) (code : Bool) :
    values.obj ⟨c.1, (indices c i).val⟩ := code

private noncomputable def function (c : context.Elements) (b : Bool) : functions.obj c :=
  Algebra.decodeTable stable (indices c) (decode c) (fun _ => b)

private theorem function_transport {c c' : context.Elements} (g : c ⟶ c') (b : Bool) :
    functions.map g (function c b) = function c' b := by
  have aligned : ∀ i, source.map g.val (indices c i).val = (indices c' i).val :=
    fun _ => Sigma.ext g.property (heq_of_eq (Unit.ext _ _))
  exact (Algebra.decodeTable_transport stable g (indices c) (indices c')
    (decode c) (decode c') id aligned (fun _ b => b) (fun _ _ => rfl) (fun _ => b)).symm

private noncomputable def producer : Computation functions := by
  classical
  exact
    { app := fun c => {function c false, function c true}
      transport := by
        intro s t f b member
        simp only [Finset.mem_insert, Finset.mem_singleton] at member ⊢
        rcases member with rfl | rfl
        · exact Or.inl (function_transport f false)
        · exact Or.inr (function_transport f true) }

private theorem selected (c : context.Elements) (b : Bool) : function c b ∈ producer.app c := by
  classical
  cases b <;> simp [producer]

private noncomputable def target : producer.supportContext.obj 1 :=
  ⟨(), ⟨function ⟨1, ()⟩ false, selected _ _⟩⟩

private abbrev contexts : FinitePresentation Bool
    {e : context.obj 0 // context.map RestrictedEvidence.Examples.step e = target.1} :=
  RestrictedEvidence.PresentationExamples.contexts

private noncomputable def seeds (c : Bool) : FinitePresentation Bool
    (producer.support.obj ⟨0, (contexts.decode c).1⟩) where
  occurrences := [false, false, true]
  decode b := ⟨function _ b, selected _ _⟩
  cover := by
    classical
    rintro ⟨b, member⟩
    change b ∈ ({function _ false, function _ true} : Finset _) at member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact ⟨false, by simp, rfl⟩
    · exact ⟨true, by simp, rfl⟩

private noncomputable def predecessors :=
  presentTableSupportPredecessors stable producer RestrictedEvidence.Examples.step target
    contexts seeds (indices ⟨1, ()⟩) (decode ⟨1, ()⟩)
    (fun _ a b => decide (a = b)) (by intros; simp; rfl) (fun _ => false) rfl
    (fun code _ => code.2) (fun code => (function_transport
      ((producer.presentSupportCandidates RestrictedEvidence.Examples.step target contexts seeds).decode code).arrow
      code.2).symm)

theorem matching_preserves_origins_and_duplicate_occurrences :
    predecessors.occurrences.map (fun code => ((predecessors.decode code).1.1, code.1.2)) =
      [(false, false), (false, false), (true, false), (true, false)] := rfl

private abbrev Child := RestrictedEvidence.PresentationExamples.dependentPayload

private noncomputable def children (i : predecessors.Occurrence) :
    FinitePresentation (Child (predecessors.witness i).1.1) (Child (predecessors.witness i).1.1) :=
  RestrictedEvidence.PresentationExamples.dependentSeeds (predecessors.witness i).1.1

private noncomputable def continued := predecessors.sigmaAt (β := fun point => Child point.1.1) children

theorem dependent_children_retain_every_occurrence :
    continued.occurrences.map (fun code =>
      (⟨(continued.decode code).1.1.1, (continued.decode code).2⟩ : Σ b, Child b)) =
      [⟨false, ()⟩, ⟨false, ()⟩,
        ⟨true, false⟩, ⟨true, true⟩, ⟨true, false⟩, ⟨true, true⟩] := rfl

end MinervaOrder.FutureEvidence.TableSupportExamples

/-- info: 'MinervaOrder.FutureEvidence.TableSupportExamples.matching_preserves_origins_and_duplicate_occurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableSupportExamples.matching_preserves_origins_and_duplicate_occurrences

/-- info: 'MinervaOrder.FutureEvidence.TableSupportExamples.dependent_children_retain_every_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TableSupportExamples.dependent_children_retain_every_occurrence

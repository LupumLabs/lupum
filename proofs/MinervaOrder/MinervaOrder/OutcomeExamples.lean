import MinervaOrder.NormalFormOutcomes
import MinervaOrder.RankedDemandExamples

/-!
# Exact alternatives from frozen input uncertainty

The driver height is two and the import is a bit. Each seed has one completed
answer; the finite image retains the association between input and answer.
-/

namespace MinervaOrder.Spine.OutcomeExamples

open MinervaOrder.SignedEnvelope MinervaOrder.RankedDemand.Examples

def importedSystem (eager : Bool) : LTS (Box ![1, 2, 1]) (Fin 3) :=
  FairClosure.strict (unit (imported 2 1 eager))

def seed (p : Fin 2) : Box ![1, 2, 1] :=
  ⟨![0, 0, p.val], by intro i; fin_cases i <;> simp; omega⟩

def observe (s : Box ![1, 2, 1]) : ℕ := s.1 0

def alternatives (inputs : Finset (Fin 2)) : Finset ℕ := inputs.image Fin.val

theorem imported_label_certificate (H K : ℕ) (eager : Bool) :
    MinervaOrder.FairClosure.NormalForm.Certificate (unit (imported H K eager))
      importedEndpoint := by
  have heq := funext (imported_completion H K eager)
  rw [← heq]
  exact MinervaOrder.FairClosure.NormalForm.ofCompletion _
    ((imported_certificate H K eager).barrier (importedDemand_monotone H K))
    (le_unit (imported H K eager))

theorem seed_outcomes (eager : Bool) (p : Fin 2) :
    (importedSystem eager).outcomes observe (seed p) = {p.val} := by
  simpa [importedSystem, observe, importedEndpoint, seed] using
    (imported_label_certificate 2 1 eager).outcomes_singleton
      (le_unit (imported 2 1 eager)) observe (seed p)

theorem seed_outcome_iff (eager : Bool) (p : Fin 2) (o : ℕ) :
    o ∈ (importedSystem eager).outcomes observe (seed p) ↔ o = p.val := by
  rw [seed_outcomes]
  rfl

theorem alternatives_exact (eager : Bool) (inputs : Finset (Fin 2)) :
    (importedSystem eager).outcomesFrom observe (seed '' (↑inputs : Set (Fin 2))) =
      (↑(alternatives inputs) : Set ℕ) := by
  ext o
  simp only [LTS.outcomesFrom, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe,
    alternatives, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, ho⟩
    exact ⟨p, hp, ((seed_outcome_iff eager p o).mp ho).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨seed p, ⟨p, hp, rfl⟩, (seed_outcome_iff eager p p.val).mpr rfl⟩

theorem two_alternatives (eager : Bool) :
    (importedSystem eager).outcomesFrom observe (seed '' (↑({0, 1} : Finset (Fin 2)))) =
      ({0, 1} : Set ℕ) := by
  rw [alternatives_exact]
  norm_num [alternatives]

/-- Exact emptiness is possible even on a nonempty carrier and nonempty seed family. -/
def looping : LTS Unit Unit := ⟨fun _ _ _ => True⟩

theorem looping_exact_empty : looping.Covers id () ∅ ∧ looping.Realizes id () ∅ ∧
    ¬looping.HasCompletion () := by
  have hn : ∀ s, ¬looping.Terminal s := fun s h => h () s trivial
  refine ⟨?_, Set.empty_subset _, ?_⟩
  · rintro o ⟨s, _, hs, _⟩
    exact False.elim (hn s hs)
  · rintro ⟨s, _, hs⟩
    exact hn s hs

end MinervaOrder.Spine.OutcomeExamples

/-- info: 'MinervaOrder.Spine.OutcomeExamples.imported_label_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OutcomeExamples.imported_label_certificate

/-- info: 'MinervaOrder.Spine.OutcomeExamples.seed_outcomes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OutcomeExamples.seed_outcomes

/-- info: 'MinervaOrder.Spine.OutcomeExamples.seed_outcome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OutcomeExamples.seed_outcome_iff

/-- info: 'MinervaOrder.Spine.OutcomeExamples.alternatives_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OutcomeExamples.alternatives_exact

/-- info: 'MinervaOrder.Spine.OutcomeExamples.two_alternatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OutcomeExamples.two_alternatives

/-- info: 'MinervaOrder.Spine.OutcomeExamples.looping_exact_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OutcomeExamples.looping_exact_empty

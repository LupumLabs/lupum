import MinervaOrder.SpineOutcomes
import MinervaOrder.KnowledgeCore

/-!
# Publication under fixed-input refinement

Learning narrows the seed family of one unchanged system and observer.
Universal outcome bounds persist; realizability and nonemptiness need their
own evidence after refinement.
-/

namespace MinervaOrder.Spine

variable {S A O : Type*}

/-- The arguments follow execution order: old possibilities, then refined possibilities. -/
def SeedRefines (seeds refined : Set S) : Prop := refined ⊆ seeds

theorem outcome_bound_stable (T : LTS S A) (observe : S → O) (allowed : Set O) :
    Stable SeedRefines (fun seeds => T.outcomesFrom observe seeds ⊆ allowed) :=
  fun _ _ h hs => (LTS.outcomesFrom_mono h).trans hs

/-- Every currently valid bound already meets the greatest stable publication criterion. -/
theorem outcome_bound_core_iff (T : LTS S A) (observe : S → O)
    (allowed : Set O) (seeds : Set S) :
    core SeedRefines (fun inputs => T.outcomesFrom observe inputs ⊆ allowed) seeds ↔
      T.outcomesFrom observe seeds ⊆ allowed :=
  ((stable_iff_core_eq (ext := SeedRefines) (fun _ => Set.Subset.refl _)).mp
    (outcome_bound_stable T observe allowed) seeds).symm

end MinervaOrder.Spine

/-- info: 'MinervaOrder.Spine.outcome_bound_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.outcome_bound_stable

/-- info: 'MinervaOrder.Spine.outcome_bound_core_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.outcome_bound_core_iff

import MinervaOrder.FutureEvidenceSpanObservation

namespace MinervaOrder.FutureEvidence.EnumerableSpan.Examples

open CategoryTheory

abbrev World := Discrete PUnit

def tokens : EnumerableSpan ((Functor.const World).obj PUnit) ((Functor.const World).obj PUnit) where
  apex := (Functor.const World).obj Bool
  left := { app := fun _ => ↾fun _ => PUnit.unit, naturality := by intros; rfl }
  right := { app := fun _ => ↾fun _ => PUnit.unit, naturality := by intros; rfl }
  enumeration :=
    { fiber := fun _ _ => (Finset.univ : Finset Bool)
      mem_fiber := by
        intro c a b
        exact iff_of_true (Finset.mem_univ (α := Bool) b) (Subsingleton.elim (α := PUnit) _ _) }

/-- Flipping a token respects the endpoints but corrupts a retained observation. -/
def flip : tokens ⟶ tokens where
  map := { app := fun _ => ↾Bool.not, naturality := by intros; rfl }
  left := rfl
  right := rfl

def flipIso : tokens ≅ tokens where
  hom := flip
  inv := flip
  hom_inv_id := by apply Hom.ext; ext c b; exact Bool.not_not b
  inv_hom_id := by apply Hom.ext; ext c b; exact Bool.not_not b

theorem flip_changes (c : World) (b : Bool) : flip.map.app c b ≠ b := by
  change (!b) ≠ b
  cases b <;> decide

/-- Even an endpoint-preserving isomorphism need not preserve the identity observation. -/
theorem flip_not_observation_preserving : flip.map ≫ 𝟙 tokens.apex ≠ 𝟙 tokens.apex := by
  intro same
  exact flip_changes ⟨PUnit.unit⟩ false
    (ConcreteCategory.congr_hom (NatTrans.congr_app same ⟨PUnit.unit⟩) false)

end MinervaOrder.FutureEvidence.EnumerableSpan.Examples

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Examples.World' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Examples.World

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Examples.tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Examples.tokens

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Examples.flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Examples.flip

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Examples.flipIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Examples.flipIso

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Examples.flip_changes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Examples.flip_changes

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Examples.flip_not_observation_preserving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Examples.flip_not_observation_preserving

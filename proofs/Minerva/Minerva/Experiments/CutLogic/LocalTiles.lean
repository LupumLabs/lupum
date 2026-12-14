import Minerva.Experiments.CutLogic.Frames
import Mathlib.Order.Atoms

/-!
# Local checks for proposed grid images

In strongly atomic orders every strict interval starts with a cover. For a target
cover, the next source cell may stutter, provided its label remains below that
cover. Well-founded source ascent turns these local obligations into back.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.ResidualReindexing

universe u v

variable {G : Type u} {Q : Type v} [PartialOrder G] [PartialOrder Q]

/-- Edge monotonicity and access to each cover of the current label. -/
def LocalCoverCheck (label : G → Q) : Prop :=
  (∀ x y, x ⋖ y → label x ≤ label y) ∧
  (∀ x q, label x ⋖ q → ∃ y, x ⋖ y ∧ label y ≤ q)

namespace LocalCoverCheck

variable {label : G → Q}

theorem monotone [IsStronglyAtomic G] [WellFoundedGT G]
    (checked : LocalCoverCheck label) : Monotone label := by
  intro x
  induction x using (wellFounded_gt (α := G)).induction with
  | h x ih =>
    intro y below
    rcases eq_or_lt_of_le below with rfl | strict
    · exact le_rfl
    · obtain ⟨z, edge, zy⟩ := strict.exists_covby_le
      exact (checked.1 x z edge).trans (ih z edge.lt zy)

theorem upLift [IsStronglyAtomic G] [WellFoundedGT G] [IsStronglyAtomic Q]
    (checked : LocalCoverCheck label) : UpLift (⟨label, checked.monotone⟩ : G →o Q) := by
  intro x
  induction x using (wellFounded_gt (α := G)).induction with
  | h x ih =>
    intro q below
    change label x ≤ q at below
    rcases eq_or_lt_of_le below with same | strict
    · exact ⟨x, le_rfl, same⟩
    · obtain ⟨p, cover, pq⟩ := strict.exists_covby_le
      obtain ⟨y, edge, yp⟩ := checked.2 x p cover
      obtain ⟨z, yz, hit⟩ := ih y edge.lt (yp.trans pq)
      exact ⟨z, edge.le.trans yz, hit⟩

theorem of_upLift [IsStronglyAtomic G] (f : G →o Q) (lifts : UpLift f) :
    LocalCoverCheck f := by
  refine ⟨fun _ _ edge => f.monotone edge.le, ?_⟩
  intro x q cover
  obtain ⟨y, xy, hit⟩ := lifts cover.le
  have strict : x < y := lt_of_le_of_ne xy fun same => cover.lt.ne (by rwa [same])
  obtain ⟨z, edge, zy⟩ := strict.exists_covby_le
  exact ⟨z, edge, hit ▸ f.monotone zy⟩

/-- Once a checked labeling hits the target root, back gives surjectivity. -/
theorem isImage [IsStronglyAtomic G] [WellFoundedGT G] [IsStronglyAtomic Q]
    (checked : LocalCoverCheck label) (rooted : ∃ x₀, ∀ q, label x₀ ≤ q) :
    IsImage G Q := by
  refine ⟨⟨label, checked.monotone⟩, checked.upLift, fun q => ?_⟩
  obtain ⟨x₀, root⟩ := rooted
  obtain ⟨y, -, hit⟩ := checked.upLift (root q)
  exact ⟨y, hit⟩

/-- A finite checker can use decidable covers supplied by the two orders. -/
instance [Fintype G] [Fintype Q] [DecidableRel (α := G) (· ⋖ ·)]
    [DecidableRel (α := Q) (· ⋖ ·)] [DecidableLE Q] : Decidable (LocalCoverCheck label) := by
  unfold LocalCoverCheck
  infer_instance

end LocalCoverCheck

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.LocalCoverCheck.monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.LocalCoverCheck.monotone
/-- info: 'Minerva.Experiments.CutLogic.LocalCoverCheck.upLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.LocalCoverCheck.upLift
/-- info: 'Minerva.Experiments.CutLogic.LocalCoverCheck.of_upLift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.LocalCoverCheck.of_upLift
/-- info: 'Minerva.Experiments.CutLogic.LocalCoverCheck.isImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.LocalCoverCheck.isImage

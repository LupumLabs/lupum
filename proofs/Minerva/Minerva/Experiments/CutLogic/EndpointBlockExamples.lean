import Minerva.Experiments.CutLogic.EndpointBlocks
import Mathlib.Logic.Relation

/-!
# Six-world tests for the antimatroid image conditions

The frames are encoded by the principal down-sets of their points, ordered by inclusion.
Each satisfies the combinatorial finite PL-frame criterion and the coatom-loss bound.
In `D6` a proper subfamily of covers cannot amalgamate. In `X6` two covers lose the
same maximum. In `K6` a cover has two incident edges in the pair-loss graph. Each
obstruction applies to arbitrary up-sets of punctured antimatroid frames.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.FloorFamily

/-- `D6`: `r < a,b,c`, with `a,c < m₁` and `b,c < m₂`. -/
def d6Frame : Family (Fin 6) :=
  {{0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 3, 4}, {0, 2, 3, 5}}

/-- `X6`: `r < a,b,c`, with `a,b,c < m₁` and `a < m₂`. -/
def x6Frame : Family (Fin 6) :=
  {{0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2, 3, 4}, {0, 1, 5}}

/-- `K6`: `r < a,b,c`, with each of `a,b,c` below both maxima. -/
def k6Frame : Family (Fin 6) :=
  {{0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}}

section FiniteChecks

universe u

variable {W : Type u} [PartialOrder W]

/-- The comparability relation on the strict future of `q`. -/
def StrictFutureComparable (q x y : W) : Prop := q < x ∧ q < y ∧ (x ≤ y ∨ y ≤ x)

/-- The two order conditions in the report's finite PL-frame criterion. A strict future
with no strict pair has at most two points, and any other strict future is connected. -/
def FinitePLFrameCondition (W : Type u) [PartialOrder W] : Prop :=
  (∀ q x y z : W, ¬(∃ a b : W, q < a ∧ a < b) →
    q < x → q < y → q < z → x = y ∨ x = z ∨ y = z) ∧
  (∀ q : W, (∃ a b : W, q < a ∧ a < b) →
    ∀ x y : W, q < x → q < y → Relation.ReflTransGen (StrictFutureComparable q) x y)

private theorem finitePLFrameCondition_of_short_paths (root : W)
    (rootChain : ∃ a b : W, root < a ∧ a < b)
    (shallow : ∀ q x y z : W, q ≠ root →
      q < x → q < y → q < z → x = y ∨ x = z ∨ y = z)
    (deep : ∀ q : W, (∃ a b : W, q < a ∧ a < b) →
      ∃ hub : W, q < hub ∧ ∀ x : W, q < x →
        ∃ bridge : W, q < bridge ∧ (x ≤ bridge ∨ bridge ≤ x) ∧ (bridge ≤ hub ∨ hub ≤ bridge)) :
    FinitePLFrameCondition W := by
  constructor
  · intro q x y z noChain qx qy qz
    exact shallow q x y z (fun eq => noChain (eq ▸ rootChain : ∃ a b, _)) qx qy qz
  intro q tall x y qx qy
  obtain ⟨hub, qHub, reaches⟩ := deep q tall
  obtain ⟨a, qa, xa, aHub⟩ := reaches x qx
  obtain ⟨b, qb, yb, bHub⟩ := reaches y qy
  exact ((Relation.ReflTransGen.single ⟨qx, qa, xa⟩).tail ⟨qa, qHub, aHub⟩
    |>.tail ⟨qHub, qb, bHub.symm⟩).tail ⟨qb, qy, yb.symm⟩

variable [Fintype W] [DecidableEq W] [DecidableRel (α := W) (· ≤ ·)]

local instance : DecidableRel (α := W) (· < ·) := decidableLTOfDecidableLE

local instance (x : W) : Decidable (IsMax x) :=
  decidable_of_iff (∀ y : W, x ≤ y → y ≤ x) ⟨fun h y => h y, fun h y => @h y⟩

local instance (x y : W) : Decidable (x ⋖ y) :=
  decidable_of_iff (x < y ∧ ∀ z : W, x < z → ¬z < y)
    ⟨fun h => ⟨h.1, fun z => h.2 z⟩, fun h => ⟨h.1, fun z => @h.2 z⟩⟩

local instance (x y : W) : Decidable (maximalFutures x = maximalFutures y) :=
  decidable_of_iff (∀ m : W, (IsMax m ∧ x ≤ m) ↔ (IsMax m ∧ y ≤ m))
    ⟨fun h => Set.ext h, fun h m => Set.ext_iff.mp h m⟩

local instance (q c d : W) : Decidable (PairLoses q c d) := by
  unfold PairLoses
  infer_instance

theorem d6_satisfies_finitePLFrameCondition : FinitePLFrameCondition (Feasible d6Frame) := by
  letI : DecidableRel (α := Feasible d6Frame) (· < ·) := decidableLTOfDecidableLE
  exact finitePLFrameCondition_of_short_paths ⟨{0}, by decide⟩ (by decide) (by decide) (by decide)

theorem x6_satisfies_finitePLFrameCondition : FinitePLFrameCondition (Feasible x6Frame) := by
  letI : DecidableRel (α := Feasible x6Frame) (· < ·) := decidableLTOfDecidableLE
  exact finitePLFrameCondition_of_short_paths ⟨{0}, by decide⟩ (by decide) (by decide) (by decide)

theorem k6_satisfies_finitePLFrameCondition : FinitePLFrameCondition (Feasible k6Frame) := by
  letI : DecidableRel (α := Feasible k6Frame) (· < ·) := decidableLTOfDecidableLE
  exact finitePLFrameCondition_of_short_paths ⟨{0}, by decide⟩ (by decide) (by decide) (by decide)

theorem d6_losesAtMostOneMaximal : LosesAtMostOneMaximal (Feasible d6Frame) := by decide

theorem x6_losesAtMostOneMaximal : LosesAtMostOneMaximal (Feasible x6Frame) := by decide

theorem k6_losesAtMostOneMaximal : LosesAtMostOneMaximal (Feasible k6Frame) := by decide

theorem not_properCoverAmalgamation_d6 : ¬ProperCoverAmalgamation (Feasible d6Frame) := by
  rw [properCoverAmalgamation_iff_omit_one]
  decide

theorem x6_properCoverAmalgamation : ProperCoverAmalgamation (Feasible x6Frame) := by
  rw [properCoverAmalgamation_iff_omit_one]
  decide

theorem not_coverLossMatching_x6 : ¬CoverLossMatching (Feasible x6Frame) := by
  change ¬(LosesAtMostOneMaximal (Feasible x6Frame) ∧
    ∀ q c d m : Feasible x6Frame, q ⋖ c → q ⋖ d → IsMax m → q ≤ m → ¬c ≤ m → ¬d ≤ m → c = d)
  decide

theorem k6_properCoverAmalgamation : ProperCoverAmalgamation (Feasible k6Frame) := by
  rw [properCoverAmalgamation_iff_omit_one]
  decide

theorem k6_coverLossMatching : CoverLossMatching (Feasible k6Frame) := by
  change LosesAtMostOneMaximal (Feasible k6Frame) ∧
    ∀ q c d m : Feasible k6Frame, q ⋖ c → q ⋖ d → IsMax m → q ≤ m → ¬c ≤ m → ¬d ≤ m → c = d
  decide

theorem not_pairLossMatching_k6 : ¬PairLossMatching (Feasible k6Frame) := by
  intro matching
  let r : Feasible k6Frame := ⟨{0}, by decide⟩
  let a : Feasible k6Frame := ⟨{0, 1}, by decide⟩
  let b : Feasible k6Frame := ⟨{0, 2}, by decide⟩
  let c : Feasible k6Frame := ⟨{0, 3}, by decide⟩
  have ra : r ⋖ a := by decide
  have rb : r ⋖ b := by decide
  have rc : r ⋖ c := by decide
  have ab : PairLoses r a b := by decide
  have ac : PairLoses r a c := by decide
  exact (show b ≠ c by decide) (matching ra rb rc ab ac)

end FiniteChecks

section Nonimages

universe u

variable {α : Type u} [DecidableEq α] {A : Family α}

theorem not_isImage_upper_d6 (anti : Antimatroid A) {U : Set (FeasiblePunctured A)}
    (upper : IsUpperSet U) : ¬IsImage U (Feasible d6Frame) := fun image =>
  not_properCoverAmalgamation_d6 (coherentCoverCube_of_isImage_upper upper anti image).properCoverAmalgamation

theorem not_isImage_upper_x6 (anti : Antimatroid A) {U : Set (FeasiblePunctured A)}
    (upper : IsUpperSet U) : ¬IsImage U (Feasible x6Frame) := fun image =>
  not_coverLossMatching_x6 (coherentCoverCube_of_isImage_upper upper anti image).coverLossMatching

theorem not_isImage_upper_k6 (anti : Antimatroid A) {U : Set (FeasiblePunctured A)}
    (upper : IsUpperSet U) : ¬IsImage U (Feasible k6Frame) := fun image =>
  not_pairLossMatching_k6 (coherentCoverCube_of_isImage_upper upper anti image).pairLossMatching

theorem not_isImage_d6 (anti : Antimatroid A) : ¬IsImage (FeasiblePunctured A) (Feasible d6Frame) :=
  fun image => not_properCoverAmalgamation_d6 (coherentCoverCube_of_isImage anti image).properCoverAmalgamation

theorem not_isImage_x6 (anti : Antimatroid A) : ¬IsImage (FeasiblePunctured A) (Feasible x6Frame) :=
  fun image => not_coverLossMatching_x6 (coherentCoverCube_of_isImage anti image).coverLossMatching

theorem not_isImage_k6 (anti : Antimatroid A) : ¬IsImage (FeasiblePunctured A) (Feasible k6Frame) :=
  fun image => not_pairLossMatching_k6 (coherentCoverCube_of_isImage anti image).pairLossMatching

end Nonimages

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.d6_satisfies_finitePLFrameCondition' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.d6_satisfies_finitePLFrameCondition

/-- info: 'Minerva.Experiments.CutLogic.x6_satisfies_finitePLFrameCondition' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.x6_satisfies_finitePLFrameCondition

/-- info: 'Minerva.Experiments.CutLogic.k6_satisfies_finitePLFrameCondition' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.k6_satisfies_finitePLFrameCondition

/-- info: 'Minerva.Experiments.CutLogic.d6_losesAtMostOneMaximal' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.d6_losesAtMostOneMaximal

/-- info: 'Minerva.Experiments.CutLogic.x6_losesAtMostOneMaximal' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.x6_losesAtMostOneMaximal

/-- info: 'Minerva.Experiments.CutLogic.k6_losesAtMostOneMaximal' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.k6_losesAtMostOneMaximal

/-- info: 'Minerva.Experiments.CutLogic.not_properCoverAmalgamation_d6' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.not_properCoverAmalgamation_d6

/-- info: 'Minerva.Experiments.CutLogic.x6_properCoverAmalgamation' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.x6_properCoverAmalgamation

/-- info: 'Minerva.Experiments.CutLogic.not_coverLossMatching_x6' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.not_coverLossMatching_x6

/-- info: 'Minerva.Experiments.CutLogic.k6_properCoverAmalgamation' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.k6_properCoverAmalgamation

/-- info: 'Minerva.Experiments.CutLogic.k6_coverLossMatching' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.k6_coverLossMatching

/-- info: 'Minerva.Experiments.CutLogic.not_pairLossMatching_k6' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.not_pairLossMatching_k6

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_upper_d6' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.not_isImage_upper_d6

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_upper_x6' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.not_isImage_upper_x6

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_upper_k6' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.not_isImage_upper_k6

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_d6' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.not_isImage_d6

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_x6' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.not_isImage_x6

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_k6' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.not_isImage_k6

/- Exact lattice laws for canonical generated VersionVector results. -/
import VersionVector.Denotation
import VersionVector.Preservation

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace VersionVector.LatticeLaws

abbrev Vector := minerva.metis.version_vector.VersionVector

/-- Canonical vectors are equal when every zero-defaulting coordinate agrees. -/
theorem canonicalVector_eq_of_denote_eq (left right : Vector)
    (leftWellFormed : Wire.EncoderWellFormed left)
    (rightWellFormed : Wire.EncoderWellFormed right)
    (same : ∀ query,
      denoteNat left.counters.entries query =
        denoteNat right.counters.entries query) :
    left = right := by
  have entriesEqual := canonicalEntries_eq_of_denote_eq
    left.counters.entries right.counters.entries
    leftWellFormed.1 rightWellFormed.1 leftWellFormed.2 rightWellFormed.2 same
  cases left with
  | mk leftCounters =>
      cases right with
      | mk rightCounters =>
          cases leftCounters with
          | mk leftEntries =>
              cases rightCounters with
              | mk rightEntries =>
                  simp only at entriesEqual
                  subst rightEntries
                  rfl

/-- The denotational order is reflexive on every extracted vector. -/
theorem pointwiseLE_refl (vector : Vector) : PointwiseLE vector vector := by
  intro query
  exact le_rfl

/-- The denotational order composes without representation premises. -/
theorem pointwiseLE_trans {left middle right : Vector}
    (leftMiddle : PointwiseLE left middle)
    (middleRight : PointwiseLE middle right) :
    PointwiseLE left right := by
  intro query
  exact (leftMiddle query).trans (middleRight query)

/-- The denotational order is antisymmetric on canonical vectors. -/
theorem pointwiseLE_antisymm (left right : Vector)
    (leftWellFormed : Wire.EncoderWellFormed left)
    (rightWellFormed : Wire.EncoderWellFormed right)
    (leftRight : PointwiseLE left right)
    (rightLeft : PointwiseLE right left) :
    left = right := by
  apply canonicalVector_eq_of_denote_eq left right
    leftWellFormed rightWellFormed
  intro query
  exact Nat.le_antisymm (leftRight query) (rightLeft query)

private theorem merge_canonical_pointwise_max (left right : Vector)
    (leftWellFormed : Wire.EncoderWellFormed left)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
        left right
      ⦃ result => Wire.EncoderWellFormed result ∧ ∀ query,
        denoteNat result.counters.entries query =
          Nat.max (denoteNat left.counters.entries query)
            (denoteNat right.counters.entries query) ⦄ := by
  step with VersionVector.merge_fold
  unfold Wire.EncoderWellFormed
  rw [result_post]
  exact
    ⟨⟨positive_foldMax left.counters.entries right.counters.entries
          leftWellFormed.1 rightWellFormed.1,
        ordered_foldMax left.counters.entries right.counters.entries
          leftWellFormed.2⟩,
      denote_foldMax left.counters.entries right.counters.entries⟩

private theorem meet_canonical_pointwise_min (left right : Vector)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ result => Wire.EncoderWellFormed result ∧ ∀ query,
        denoteNat result.counters.entries query =
          Nat.min (denoteNat left.counters.entries query)
            (denoteNat right.counters.entries query) ⦄ := by
  step with VersionVector.meet_fold_exact
  unfold Wire.EncoderWellFormed
  rw [result_post]
  constructor
  · exact ⟨positive_meetFold _ _ _ trivial,
      ordered_meetFold _ _ _ (by simp [Ordered])⟩
  · intro query
    rw [denote_meetFold right.counters.entries left.counters.entries []
      (by simp [Ordered]) query,
      ← denote_getValue right.counters.entries rightWellFormed.2 query]
    simp [denoteNat]

/-! ## Universal order laws -/

/-- Generated merge returns the canonical least upper bound. -/
theorem merge_least_upper_bound (left right : Vector)
    (leftWellFormed : Wire.EncoderWellFormed left)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
        left right
      ⦃ result =>
        Wire.EncoderWellFormed result ∧
        PointwiseLE left result ∧
        PointwiseLE right result ∧
        ∀ upper, PointwiseLE left upper → PointwiseLE right upper →
          PointwiseLE result upper ⦄ := by
  refine WP.spec_mono
    (merge_canonical_pointwise_max left right leftWellFormed rightWellFormed) ?_
  intro result resultForm
  refine ⟨resultForm.1, ?_, ?_, ?_⟩
  · intro query
    rw [resultForm.2 query]
    exact Nat.le_max_left _ _
  · intro query
    rw [resultForm.2 query]
    exact Nat.le_max_right _ _
  · intro upper leftUpper rightUpper query
    rw [resultForm.2 query]
    exact Nat.max_le.mpr ⟨leftUpper query, rightUpper query⟩

/-- Generated meet returns the canonical greatest lower bound. -/
theorem meet_greatest_lower_bound (left right : Vector)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ result =>
        Wire.EncoderWellFormed result ∧
        PointwiseLE result left ∧
        PointwiseLE result right ∧
        ∀ lower, PointwiseLE lower left → PointwiseLE lower right →
          PointwiseLE lower result ⦄ := by
  refine WP.spec_mono
    (meet_canonical_pointwise_min left right rightWellFormed) ?_
  intro result resultForm
  refine ⟨resultForm.1, ?_, ?_, ?_⟩
  · intro query
    rw [resultForm.2 query]
    exact Nat.min_le_left _ _
  · intro query
    rw [resultForm.2 query]
    exact Nat.min_le_right _ _
  · intro lower lowerLeft lowerRight query
    rw [resultForm.2 query]
    exact Nat.le_min.mpr ⟨lowerLeft query, lowerRight query⟩

/-- A generated join equals its right input exactly under domination. -/
theorem merge_eq_right_iff_pointwiseLE (left right : Vector)
    (leftWellFormed : Wire.EncoderWellFormed left)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
        left right
      ⦃ result => result = right ↔ PointwiseLE left right ⦄ := by
  refine WP.spec_mono
    (merge_least_upper_bound left right leftWellFormed rightWellFormed) ?_
  intro result bounds
  constructor
  · intro resultEq
    simpa [resultEq] using bounds.2.1
  · intro leftRight
    apply pointwiseLE_antisymm result right bounds.1 rightWellFormed
    · exact bounds.2.2.2 right leftRight (pointwiseLE_refl right)
    · exact bounds.2.2.1

/-- A generated meet equals its left input exactly under domination. -/
theorem meet_eq_left_iff_pointwiseLE (left right : Vector)
    (leftWellFormed : Wire.EncoderWellFormed left)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ result => result = left ↔ PointwiseLE left right ⦄ := by
  refine WP.spec_mono
    (meet_greatest_lower_bound left right rightWellFormed) ?_
  intro result bounds
  constructor
  · intro resultEq
    simpa [resultEq] using bounds.2.2.1
  · intro leftRight
    apply pointwiseLE_antisymm result left bounds.1 leftWellFormed
    · exact bounds.2.1
    · exact bounds.2.2.2 left (pointwiseLE_refl left) leftRight

/-- Generated merge is commutative on canonical vectors. -/
theorem merge_commutative (left right : Vector)
    (leftWellFormed : Wire.EncoderWellFormed left)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
        left right
      ⦃ forward =>
        minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
            right left
          ⦃ reverse => forward = reverse ⦄ ⦄ := by
  refine WP.spec_mono
    (merge_canonical_pointwise_max left right leftWellFormed rightWellFormed) ?_
  intro forward forwardForm
  refine WP.spec_mono
    (merge_canonical_pointwise_max right left rightWellFormed leftWellFormed) ?_
  intro reverse reverseForm
  apply canonicalVector_eq_of_denote_eq forward reverse
    forwardForm.1 reverseForm.1
  intro query
  rw [forwardForm.2 query, reverseForm.2 query]
  exact Nat.max_comm _ _

/-- Generated merge is associative on canonical vectors. -/
theorem merge_associative (left middle right : Vector)
    (leftWellFormed : Wire.EncoderWellFormed left)
    (middleWellFormed : Wire.EncoderWellFormed middle)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
        left middle
      ⦃ leftMiddle =>
        minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
            leftMiddle right
          ⦃ leftResult =>
            minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
                middle right
              ⦃ middleRight =>
                minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
                    left middleRight
                  ⦃ rightResult => leftResult = rightResult ⦄ ⦄ ⦄ ⦄ := by
  refine WP.spec_mono
    (merge_canonical_pointwise_max left middle
      leftWellFormed middleWellFormed) ?_
  intro leftMiddle leftMiddleForm
  refine WP.spec_mono
    (merge_canonical_pointwise_max leftMiddle right
      leftMiddleForm.1 rightWellFormed) ?_
  intro leftResult leftResultForm
  refine WP.spec_mono
    (merge_canonical_pointwise_max middle right
      middleWellFormed rightWellFormed) ?_
  intro middleRight middleRightForm
  refine WP.spec_mono
    (merge_canonical_pointwise_max left middleRight
      leftWellFormed middleRightForm.1) ?_
  intro rightResult rightResultForm
  apply canonicalVector_eq_of_denote_eq leftResult rightResult
    leftResultForm.1 rightResultForm.1
  intro query
  rw [leftResultForm.2 query, leftMiddleForm.2 query,
    rightResultForm.2 query, middleRightForm.2 query]
  exact Nat.max_assoc _ _ _

/-- Generated merge is idempotent on canonical vectors. -/
theorem merge_idempotent (vector : Vector)
    (wellFormed : Wire.EncoderWellFormed vector) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
        vector vector
      ⦃ result => result = vector ⦄ := by
  refine WP.spec_mono
    (merge_canonical_pointwise_max vector vector wellFormed wellFormed) ?_
  intro result resultForm
  apply canonicalVector_eq_of_denote_eq result vector resultForm.1 wellFormed
  intro query
  rw [resultForm.2 query]
  exact Nat.max_self _

/-- Generated meet is commutative on canonical vectors. -/
theorem meet_commutative (left right : Vector)
    (leftWellFormed : Wire.EncoderWellFormed left)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ forward =>
        minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
            right left
          ⦃ reverse => forward = reverse ⦄ ⦄ := by
  refine WP.spec_mono (meet_canonical_pointwise_min left right rightWellFormed) ?_
  intro forward forwardForm
  refine WP.spec_mono (meet_canonical_pointwise_min right left leftWellFormed) ?_
  intro reverse reverseForm
  apply canonicalVector_eq_of_denote_eq forward reverse
    forwardForm.1 reverseForm.1
  intro query
  rw [forwardForm.2 query, reverseForm.2 query]
  exact Nat.min_comm _ _

/-- Generated meet is associative when each meet schedule is canonical. -/
theorem meet_associative (left middle right : Vector)
    (middleWellFormed : Wire.EncoderWellFormed middle)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left middle
      ⦃ leftMiddle =>
        minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
            leftMiddle right
          ⦃ leftResult =>
            minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
                middle right
              ⦃ middleRight =>
                minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
                    left middleRight
                  ⦃ rightResult => leftResult = rightResult ⦄ ⦄ ⦄ ⦄ := by
  refine WP.spec_mono (meet_canonical_pointwise_min left middle
    middleWellFormed) ?_
  intro leftMiddle leftMiddleForm
  refine WP.spec_mono (meet_canonical_pointwise_min leftMiddle right
    rightWellFormed) ?_
  intro leftResult leftResultForm
  refine WP.spec_mono (meet_canonical_pointwise_min middle right
    rightWellFormed) ?_
  intro middleRight middleRightForm
  refine WP.spec_mono (meet_canonical_pointwise_min left middleRight
    middleRightForm.1) ?_
  intro rightResult rightResultForm
  apply canonicalVector_eq_of_denote_eq leftResult rightResult
    leftResultForm.1 rightResultForm.1
  intro query
  rw [leftResultForm.2 query, leftMiddleForm.2 query,
    rightResultForm.2 query, middleRightForm.2 query]
  exact Nat.min_assoc _ _ _

/-- Generated meet is idempotent on canonical vectors. -/
theorem meet_idempotent (vector : Vector)
    (wellFormed : Wire.EncoderWellFormed vector) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        vector vector
      ⦃ result => result = vector ⦄ := by
  refine WP.spec_mono (meet_canonical_pointwise_min vector vector wellFormed) ?_
  intro result resultForm
  apply canonicalVector_eq_of_denote_eq result vector resultForm.1 wellFormed
  intro query
  rw [resultForm.2 query]
  exact Nat.min_self _

/-- Meet absorbs merge on canonical generated results. -/
theorem meet_merge_absorption (left right : Vector)
    (leftWellFormed : Wire.EncoderWellFormed left)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
        left right
      ⦃ joined =>
        minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
            left joined
          ⦃ result => result = left ⦄ ⦄ := by
  refine WP.spec_mono
    (merge_canonical_pointwise_max left right leftWellFormed rightWellFormed) ?_
  intro joined joinedForm
  refine WP.spec_mono (meet_canonical_pointwise_min left joined joinedForm.1) ?_
  intro result resultForm
  apply canonicalVector_eq_of_denote_eq result left resultForm.1 leftWellFormed
  intro query
  rw [resultForm.2 query, joinedForm.2 query]
  exact inf_sup_self

/-- Merge absorbs meet on canonical generated results. -/
theorem merge_meet_absorption (left right : Vector)
    (leftWellFormed : Wire.EncoderWellFormed left)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ met =>
        minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
            left met
          ⦃ result => result = left ⦄ ⦄ := by
  refine WP.spec_mono (meet_canonical_pointwise_min left right rightWellFormed) ?_
  intro met metForm
  refine WP.spec_mono
    (merge_canonical_pointwise_max left met leftWellFormed metForm.1) ?_
  intro result resultForm
  apply canonicalVector_eq_of_denote_eq result left resultForm.1 leftWellFormed
  intro query
  rw [resultForm.2 query, metForm.2 query]
  exact sup_inf_self

/-- Generated meet distributes over generated merge when both merge inputs are canonical. -/
theorem meet_merge_distributive (left middle right : Vector)
    (middleWellFormed : Wire.EncoderWellFormed middle)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
        middle right
      ⦃ middleRight =>
        minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
            left middleRight
          ⦃ leftResult =>
            minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
                left middle
              ⦃ leftMiddle =>
                minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
                    left right
                  ⦃ leftRight =>
                    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
                        leftMiddle leftRight
                      ⦃ rightResult => leftResult = rightResult ⦄ ⦄ ⦄ ⦄ ⦄ := by
  refine WP.spec_mono
    (merge_canonical_pointwise_max middle right
      middleWellFormed rightWellFormed) ?_
  intro middleRight middleRightForm
  refine WP.spec_mono
    (meet_canonical_pointwise_min left middleRight middleRightForm.1) ?_
  intro leftResult leftResultForm
  refine WP.spec_mono
    (meet_canonical_pointwise_min left middle middleWellFormed) ?_
  intro leftMiddle leftMiddleForm
  refine WP.spec_mono
    (meet_canonical_pointwise_min left right rightWellFormed) ?_
  intro leftRight leftRightForm
  refine WP.spec_mono
    (merge_canonical_pointwise_max leftMiddle leftRight
      leftMiddleForm.1 leftRightForm.1) ?_
  intro rightResult rightResultForm
  apply canonicalVector_eq_of_denote_eq leftResult rightResult
    leftResultForm.1 rightResultForm.1
  intro query
  rw [leftResultForm.2 query, middleRightForm.2 query,
    rightResultForm.2 query, leftMiddleForm.2 query, leftRightForm.2 query]
  exact min_max_distrib_left _ _ _

/-- Generated merge distributes over generated meet on canonical vectors. -/
theorem merge_meet_distributive (left middle right : Vector)
    (leftWellFormed : Wire.EncoderWellFormed left)
    (middleWellFormed : Wire.EncoderWellFormed middle)
    (rightWellFormed : Wire.EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        middle right
      ⦃ middleRight =>
        minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
            left middleRight
          ⦃ leftResult =>
            minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
                left middle
              ⦃ leftMiddle =>
                minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
                    left right
                  ⦃ leftRight =>
                    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
                        leftMiddle leftRight
                      ⦃ rightResult => leftResult = rightResult ⦄ ⦄ ⦄ ⦄ ⦄ := by
  refine WP.spec_mono
    (meet_canonical_pointwise_min middle right rightWellFormed) ?_
  intro middleRight middleRightForm
  refine WP.spec_mono
    (merge_canonical_pointwise_max left middleRight
      leftWellFormed middleRightForm.1) ?_
  intro leftResult leftResultForm
  refine WP.spec_mono
    (merge_canonical_pointwise_max left middle
      leftWellFormed middleWellFormed) ?_
  intro leftMiddle leftMiddleForm
  refine WP.spec_mono
    (merge_canonical_pointwise_max left right
      leftWellFormed rightWellFormed) ?_
  intro leftRight leftRightForm
  refine WP.spec_mono
    (meet_canonical_pointwise_min leftMiddle leftRight leftRightForm.1) ?_
  intro rightResult rightResultForm
  apply canonicalVector_eq_of_denote_eq leftResult rightResult
    leftResultForm.1 rightResultForm.1
  intro query
  rw [leftResultForm.2 query, middleRightForm.2 query,
    rightResultForm.2 query, leftMiddleForm.2 query, leftRightForm.2 query]
  exact max_min_distrib_left _ _ _

/-! ## Axiom footprint -/

/-- info: 'VersionVector.LatticeLaws.pointwiseLE_refl' does not depend on any axioms -/
#guard_msgs in #print axioms pointwiseLE_refl

/-- info: 'VersionVector.LatticeLaws.pointwiseLE_trans' does not depend on any axioms -/
#guard_msgs in #print axioms pointwiseLE_trans

/-- info: 'VersionVector.LatticeLaws.pointwiseLE_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pointwiseLE_antisymm

/-- info: 'VersionVector.LatticeLaws.merge_least_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms merge_least_upper_bound

/-- info: 'VersionVector.LatticeLaws.meet_greatest_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet_greatest_lower_bound

/-- info: 'VersionVector.LatticeLaws.merge_eq_right_iff_pointwiseLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms merge_eq_right_iff_pointwiseLE

/-- info: 'VersionVector.LatticeLaws.meet_eq_left_iff_pointwiseLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet_eq_left_iff_pointwiseLE

/-- info: 'VersionVector.LatticeLaws.canonicalVector_eq_of_denote_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms canonicalVector_eq_of_denote_eq

/-- info: 'VersionVector.LatticeLaws.merge_commutative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms merge_commutative

/-- info: 'VersionVector.LatticeLaws.merge_associative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms merge_associative

/-- info: 'VersionVector.LatticeLaws.merge_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms merge_idempotent

/-- info: 'VersionVector.LatticeLaws.meet_commutative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet_commutative

/-- info: 'VersionVector.LatticeLaws.meet_associative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet_associative

/-- info: 'VersionVector.LatticeLaws.meet_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet_idempotent

/-- info: 'VersionVector.LatticeLaws.meet_merge_absorption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet_merge_absorption

/-- info: 'VersionVector.LatticeLaws.merge_meet_absorption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms merge_meet_absorption

/-- info: 'VersionVector.LatticeLaws.meet_merge_distributive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet_merge_distributive

/-- info: 'VersionVector.LatticeLaws.merge_meet_distributive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms merge_meet_distributive

end VersionVector.LatticeLaws

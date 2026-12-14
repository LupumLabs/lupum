import Potentia.Funs
import ResultModel.Dependent

/-! Admission for actual finite ordinal maps. Vertex counts are positive sizes;
generated value equality asserts no native owner identity. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result ControlFlow WP
open MinervaExtract.ResultModel.Dependent

/-- A total image lookup; correspondence theorems restrict it to the source ordinal. -/
def simplexImage {SOURCE : Std.Usize} (images : Array Std.Usize SOURCE)
    (position : Nat) : Std.Usize :=
  images.val[position]?.getD 0#usize

/-- In-range lookup reads the exact declaration-ordered image. -/
theorem simplexImage_eq_getElem {SOURCE : Std.Usize} (images : Array Std.Usize SOURCE)
    (position : Nat) (bound : position < SOURCE.val) :
    simplexImage images position = images.val[position]'(by simpa using bound) := by
  have rawBound : position < images.val.length := by simpa using bound
  simp [simplexImage, List.getElem?_eq_getElem rawBound]

/-- The production admission checks nonempty ordinals, image bounds, and adjacent order. -/
structure SimplexMapValid {SOURCE TARGET : Std.Usize}
    (map : potentia.affectus.simplex.SimplexMap SOURCE TARGET) : Prop where
  sourcePositive : 0 < SOURCE.val
  targetPositive : 0 < TARGET.val
  imageBound : ∀ (position : Nat), position < SOURCE.val →
    (simplexImage map.images position).val < TARGET.val
  adjacentMonotone : ∀ (position : Nat), position + 1 < SOURCE.val →
    (simplexImage map.images position).val ≤ (simplexImage map.images (position + 1)).val

/-- Adjacent order checks imply order preservation for every pair in the source ordinal. -/
theorem simplexImage_monotone {SOURCE TARGET : Std.Usize}
    (map : potentia.affectus.simplex.SimplexMap SOURCE TARGET) (valid : SimplexMapValid map)
    {i j : Nat} (ordered : i ≤ j) (bound : j < SOURCE.val) :
    (simplexImage map.images i).val ≤ (simplexImage map.images j).val := by
  induction ordered with
  | refl => exact le_refl _
  | @step j ordered ih =>
      exact (ih (by omega)).trans (valid.adjacentMonotone j bound)

private def BoundsFrom {SOURCE : Std.Usize} (TARGET : Std.Usize)
    (images : Array Std.Usize SOURCE) (position : Nat) : Prop :=
  ∀ (i : Nat), i < SOURCE.val → position ≤ i → (simplexImage images i).val < TARGET.val

private def OrderFrom {SOURCE : Std.Usize} (images : Array Std.Usize SOURCE)
    (position : Nat) : Prop :=
  ∀ (i : Nat), i < SOURCE.val → position ≤ i →
    (simplexImage images (i - 1)).val ≤ (simplexImage images i).val

attribute [local instance] Classical.propDecidable

private theorem bounds_loop_eq {SOURCE : Std.Usize} (TARGET : Std.Usize)
    (images : Array Std.Usize SOURCE) (position : Std.Usize) :
    potentia.affectus.simplex.SimplexMap.validate_bounds_loop TARGET images position =
      ok (if BoundsFrom TARGET images position.val then .Ok () else
        .Err potentia.affectus.simplex.SimplexError.OutOfBounds) := by
  classical
  rw [potentia.affectus.simplex.SimplexMap.validate_bounds_loop, loop.eq_1]
  simp only [potentia.affectus.simplex.SimplexMap.validate_bounds_loop.body]
  by_cases before : position < SOURCE
  · have positionBound : position.val < SOURCE.val := by simpa using before
    have rawBound : position.val < images.val.length := by simpa using positionBound
    obtain ⟨image, lookup, imageEq⟩ := spec_imp_exists
      (Array.index_usize_spec images position (by simpa using positionBound))
    subst image
    simp only [if_pos before, lookup, bind_tc_ok]
    by_cases bad : images.val[position.val] ≥ TARGET
    · have invalid : ¬ BoundsFrom TARGET images position.val := by
        intro valid
        have := valid position.val positionBound (le_refl _)
        rw [simplexImage_eq_getElem images position.val positionBound] at this
        scalar_tac
      simp [bad, invalid]
    · obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
      have nextVal : next.val = position.val + 1 := by simpa using nextValue
      have remaining : BoundsFrom TARGET images position.val ↔ BoundsFrom TARGET images next.val := by
        constructor
        · intro valid i bound after
          exact valid i bound (by omega)
        · intro valid i bound after
          by_cases same : i = position.val
          · subst i
            rw [simplexImage_eq_getElem images position.val positionBound]
            simpa using bad
          · exact valid i bound (by omega)
      simp only [if_neg bad, increment, bind_tc_ok]
      change potentia.affectus.simplex.SimplexMap.validate_bounds_loop TARGET images next = _
      rw [bounds_loop_eq]
      simp only [remaining]
  · have valid : BoundsFrom TARGET images position.val := by
      intro i bound after
      have afterEnd : SOURCE.val ≤ position.val := by simpa using before
      omega
    simp [before, valid]
termination_by SOURCE.val - position.val
decreasing_by omega

private theorem order_loop_eq {SOURCE : Std.Usize}
    (images : Array Std.Usize SOURCE) (position : Std.Usize) (positive : 0 < position.val) :
    potentia.affectus.simplex.SimplexMap.validate_order_loop images position =
      ok (if OrderFrom images position.val then .Ok () else
        .Err potentia.affectus.simplex.SimplexError.NotMonotone) := by
  classical
  rw [potentia.affectus.simplex.SimplexMap.validate_order_loop, loop.eq_1]
  simp only [potentia.affectus.simplex.SimplexMap.validate_order_loop.body]
  by_cases before : position < SOURCE
  · have positionBound : position.val < SOURCE.val := by simpa using before
    have rawBound : position.val < images.val.length := by simpa using positionBound
    obtain ⟨previous, subtract, previousValue⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := position) (y := 1#usize) (by scalar_tac))
    have previousVal : previous.val = position.val - 1 := by simpa using previousValue.1
    have previousBound : previous < SOURCE := by scalar_tac
    have rawPreviousBound : previous.val < images.val.length := by simpa using previousBound
    obtain ⟨previousImage, previousLookup, previousEq⟩ := spec_imp_exists
      (Array.index_usize_spec images previous (by simpa using previousBound))
    subst previousImage
    obtain ⟨image, lookup, imageEq⟩ := spec_imp_exists
      (Array.index_usize_spec images position (by simpa using positionBound))
    subst image
    simp only [if_pos before, subtract, previousLookup, lookup, bind_tc_ok]
    by_cases bad : images.val[previous.val] > images.val[position.val]
    · have invalid : ¬ OrderFrom images position.val := by
        intro valid
        have := valid position.val positionBound (le_refl _)
        rw [← previousVal, simplexImage_eq_getElem images previous.val (by simpa using previousBound),
          simplexImage_eq_getElem images position.val positionBound] at this
        scalar_tac
      simp [bad, invalid]
    · obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
      have nextVal : next.val = position.val + 1 := by simpa using nextValue
      have remaining : OrderFrom images position.val ↔ OrderFrom images next.val := by
        constructor
        · intro valid i bound after
          exact valid i bound (by omega)
        · intro valid i bound after
          by_cases same : i = position.val
          · subst i
            rw [← previousVal, simplexImage_eq_getElem images previous.val (by simpa using previousBound),
              simplexImage_eq_getElem images position.val positionBound]
            simpa using bad
          · exact valid i bound (by omega)
      simp only [if_neg bad, increment, bind_tc_ok]
      change potentia.affectus.simplex.SimplexMap.validate_order_loop images next = _
      rw [order_loop_eq images next (by omega)]
      simp only [remaining]
  · have valid : OrderFrom images position.val := by
      intro i bound after
      have afterEnd : SOURCE.val ≤ position.val := by simpa using before
      omega
    simp [before, valid]
termination_by SOURCE.val - position.val
decreasing_by omega

private theorem validity_conditions {SOURCE TARGET : Std.Usize}
    (map : potentia.affectus.simplex.SimplexMap SOURCE TARGET) :
    SimplexMapValid map ↔ SOURCE ≠ 0#usize ∧ TARGET ≠ 0#usize ∧
      BoundsFrom TARGET map.images 0 ∧ OrderFrom map.images 1 := by
  constructor
  · intro valid
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := valid.sourcePositive
      scalar_tac
    · have := valid.targetPositive
      scalar_tac
    · intro i bound _
      exact valid.imageBound i bound
    · intro i bound after
      have adjacent := valid.adjacentMonotone (i - 1) (by omega)
      simpa only [Nat.sub_add_cancel after] using adjacent
  · rintro ⟨source, target, bounds, order⟩
    refine ⟨by scalar_tac, by scalar_tac, ?_, ?_⟩
    · intro i bound
      exact bounds i bound (Nat.zero_le _)
    · intro i bound
      simpa only [Nat.add_sub_cancel] using order (i + 1) bound (by omega)

private theorem simplex_new_eq {SOURCE : Std.Usize} (TARGET : Std.Usize)
    (images : Array Std.Usize SOURCE) :
    potentia.affectus.simplex.SimplexMap.new TARGET images =
      ok (if SOURCE = 0#usize ∨ TARGET = 0#usize then
          .Err potentia.affectus.simplex.SimplexError.EmptyOrdinal
        else if BoundsFrom TARGET images 0 then
          if OrderFrom images 1 then .Ok ⟨images⟩ else
            .Err potentia.affectus.simplex.SimplexError.NotMonotone
        else .Err potentia.affectus.simplex.SimplexError.OutOfBounds) := by
  have boundsRun := bounds_loop_eq TARGET images 0#usize
  have orderRun := order_loop_eq images 1#usize (by simp)
  by_cases sourceEmpty : SOURCE = 0#usize
  · simp [potentia.affectus.simplex.SimplexMap.new, sourceEmpty]
  · by_cases targetEmpty : TARGET = 0#usize
    · simp [potentia.affectus.simplex.SimplexMap.new, sourceEmpty, targetEmpty]
    · by_cases bounds : BoundsFrom TARGET images 0
      · by_cases order : OrderFrom images 1
        all_goals simp [potentia.affectus.simplex.SimplexMap.new, sourceEmpty, targetEmpty,
          potentia.affectus.simplex.SimplexMap.validate_bounds,
          potentia.affectus.simplex.SimplexMap.validate_order, boundsRun, orderRun, bounds, order,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
      · simp [potentia.affectus.simplex.SimplexMap.new, sourceEmpty, targetEmpty,
          potentia.affectus.simplex.SimplexMap.validate_bounds, boundsRun, bounds,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]

/-- Successful admission returns the exact input images and exactly the validity invariant. -/
theorem simplex_new_success_iff {SOURCE : Std.Usize} (TARGET : Std.Usize)
    (images : Array Std.Usize SOURCE)
    (map : potentia.affectus.simplex.SimplexMap SOURCE TARGET) :
    potentia.affectus.simplex.SimplexMap.new TARGET images = ok (.Ok map) ↔
      map.images = images ∧ SimplexMapValid map := by
  constructor
  · intro returned
    rw [simplex_new_eq] at returned
    split at returned
    · simp at returned
    · rename_i nonempty
      split at returned
      · rename_i bounds
        split at returned
        · rename_i order
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at returned
          subst map
          exact ⟨rfl, (validity_conditions _).mpr
            ⟨(not_or.mp nonempty).1, (not_or.mp nonempty).2, bounds, order⟩⟩
        · simp at returned
      · simp at returned
  · rintro ⟨retained, valid⟩
    obtain ⟨source, target, bounds, order⟩ := (validity_conditions map).mp valid
    have same : map = ⟨images⟩ := by
      cases map
      simpa only [potentia.affectus.simplex.SimplexMap.mk.injEq] using retained
    subst map
    simp only [simplex_new_eq, source, target, or_self, if_false, bounds, if_true, order]

/-- Both bounded traversals terminate normally, including every typed refusal. -/
theorem simplex_new_normal_total {SOURCE : Std.Usize} (TARGET : Std.Usize)
    (images : Array Std.Usize SOURCE) :
    ∃ result, potentia.affectus.simplex.SimplexMap.new TARGET images = ok result := by
  rw [simplex_new_eq]
  exact ⟨_, rfl⟩

/-- Evidence is attached to the actual constructor return, after its checks. -/
def certifySimplex {SOURCE : Std.Usize} (TARGET : Std.Usize)
    (images : Array Std.Usize SOURCE) :
    Computation {map : potentia.affectus.simplex.SimplexMap SOURCE TARGET // SimplexMapValid map}
      potentia.affectus.simplex.SimplexError :=
  certify SimplexMapValid (potentia.affectus.simplex.SimplexMap.new TARGET images)
    (fun map returned => ((simplex_new_success_iff TARGET images map).mp returned).2)

/-- Proof erasure preserves the exact inner result and both outer exceptional channels. -/
theorem certifySimplex_erases {SOURCE : Std.Usize} (TARGET : Std.Usize)
    (images : Array Std.Usize SOURCE) :
    chain (certifySimplex TARGET images) (fun map => ok (.Ok map.val)) =
      potentia.affectus.simplex.SimplexMap.new TARGET images := by
  exact certify_erases _ _ _

/-- Certification succeeds exactly at the same generated map. -/
theorem certifySimplex_success {SOURCE : Std.Usize} (TARGET : Std.Usize)
    (images : Array Std.Usize SOURCE)
    (map : {map : potentia.affectus.simplex.SimplexMap SOURCE TARGET // SimplexMapValid map}) :
    certifySimplex TARGET images = ok (.Ok map) ↔
      potentia.affectus.simplex.SimplexMap.new TARGET images = ok (.Ok map.val) := by
  exact certify_success _ _ _ _

/-- An empty source is refused even when the target is nonempty. -/
theorem simplex_empty_source_regression :
    potentia.affectus.simplex.SimplexMap.new 1#usize
      (⟨[], by simp⟩ : Array Std.Usize 0#usize) =
      ok (.Err potentia.affectus.simplex.SimplexError.EmptyOrdinal) := by
  simp [potentia.affectus.simplex.SimplexMap.new]

/-- An empty target is refused before the image bounds are checked. -/
theorem simplex_empty_target_regression :
    potentia.affectus.simplex.SimplexMap.new 0#usize
      (⟨[0#usize], by simp⟩ : Array Std.Usize 1#usize) =
      ok (.Err potentia.affectus.simplex.SimplexError.EmptyOrdinal) := by
  simp [potentia.affectus.simplex.SimplexMap.new]

/-- A decreasing array with an invalid image reports bounds before order. -/
theorem simplex_bounds_before_order_regression :
    potentia.affectus.simplex.SimplexMap.new 2#usize
      (⟨[2#usize, 0#usize], by simp⟩ : Array Std.Usize 2#usize) =
      ok (.Err potentia.affectus.simplex.SimplexError.OutOfBounds) := by
  have invalid : ¬ BoundsFrom 2#usize
      (⟨[2#usize, 0#usize], by simp⟩ : Array Std.Usize 2#usize) 0 := by
    intro valid
    have bad := valid 0 (by decide) (by decide)
    simp [simplexImage] at bad
  simp [simplex_new_eq, invalid]

/-- Repeated images are admitted: a simplex map need not be injective. -/
theorem simplex_repeated_images_regression :
    potentia.affectus.simplex.SimplexMap.new 2#usize
      (⟨[1#usize, 1#usize], by simp⟩ : Array Std.Usize 2#usize) =
      ok (.Ok ⟨⟨[1#usize, 1#usize], by simp⟩⟩) := by
  apply (simplex_new_success_iff _ _ _).mpr
  refine ⟨rfl, by decide, by decide, ?_, ?_⟩
  · intro i bound
    have possibilities : i = 0 ∨ i = 1 := by simp at bound; omega
    rcases possibilities with rfl | rfl <;> decide
  · intro i bound
    have zero : i = 0 := by simp at bound; omega
    subst i
    decide

end Minerva.Verification.Potentia

/-- info: 'potentia.affectus.simplex.SimplexMap.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms potentia.affectus.simplex.SimplexMap.new
/-- info: 'Minerva.Verification.Potentia.simplexImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.simplexImage
/-- info: 'Minerva.Verification.Potentia.simplexImage_eq_getElem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.simplexImage_eq_getElem
/-- info: 'Minerva.Verification.Potentia.SimplexMapValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.SimplexMapValid
/-- info: 'Minerva.Verification.Potentia.simplexImage_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.simplexImage_monotone
/-- info: 'Minerva.Verification.Potentia.simplex_new_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.simplex_new_success_iff
/-- info: 'Minerva.Verification.Potentia.simplex_new_normal_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.simplex_new_normal_total
/-- info: 'Minerva.Verification.Potentia.certifySimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifySimplex
/-- info: 'Minerva.Verification.Potentia.certifySimplex_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifySimplex_erases
/-- info: 'Minerva.Verification.Potentia.certifySimplex_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifySimplex_success
/-- info: 'Minerva.Verification.Potentia.simplex_empty_source_regression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.simplex_empty_source_regression
/-- info: 'Minerva.Verification.Potentia.simplex_empty_target_regression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.simplex_empty_target_regression
/-- info: 'Minerva.Verification.Potentia.simplex_bounds_before_order_regression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.simplex_bounds_before_order_regression
/-- info: 'Minerva.Verification.Potentia.simplex_repeated_images_regression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.simplex_repeated_images_regression

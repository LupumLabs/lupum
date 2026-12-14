import Minerva.Verification.Potentia.Path
import ResultModel.Dependent

/-! Admission of the production nerve's complete subdivision. Cuts count
generator offsets; equal cuts, rather than equal object labels, insert units. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result ControlFlow WP potentia nerve
open MinervaExtract.ResultModel.Dependent

/-- Stored generator offset, with zero used only outside the cut array. -/
def nerveCut {POINTS : Std.Usize} (cuts : Array Std.Usize POINTS) (position : Nat) : Std.Usize :=
  cuts.val[position]?.getD 0#usize

/-- In-range reads expose the actual array entry. -/
theorem nerveCut_eq {POINTS : Std.Usize} (cuts : Array Std.Usize POINTS) (position : Nat)
    (bound : position < POINTS.val) :
    nerveCut cuts position = cuts.val[position]'(by simpa using bound) := by
  have within : position < cuts.val.length := by simpa using bound
  simp only [nerveCut, List.getElem?_eq_getElem within, Option.getD_some]

/-- A nonempty, bounded, monotone subdivision covers the entire stored word.
The path's incidence invariant is separate and is not rechecked by the nerve. -/
structure NerveCutsValid {POINTS : Std.Usize} (length : Std.Usize) (cuts : Array Std.Usize POINTS) : Prop where
  nonempty : 0 < POINTS.val
  bounded : ∀ i, i < POINTS.val → (nerveCut cuts i).val ≤ length.val
  adjacent : ∀ i, i < POINTS.val → 0 < i → (nerveCut cuts (i - 1)).val ≤ (nerveCut cuts i).val
  first : nerveCut cuts 0 = 0#usize
  last : nerveCut cuts (POINTS.val - 1) = length

/-- Adjacent comparisons establish order for every pair of cuts. -/
theorem NerveCutsValid.monotone {POINTS : Std.Usize} {length : Std.Usize} {cuts : Array Std.Usize POINTS}
    (valid : NerveCutsValid length cuts) {i j : Nat} (ordered : i ≤ j) (bound : j < POINTS.val) :
    (nerveCut cuts i).val ≤ (nerveCut cuts j).val := by
  induction j, ordered using Nat.le_induction with
  | base => exact le_refl _
  | succ j ordered ih =>
    have step := valid.adjacent (j + 1) bound (by omega)
    simp only [Nat.add_sub_cancel] at step
    exact (ih (by omega)).trans step

private def CutsFrom {POINTS : Std.Usize} (length : Std.Usize) (cuts : Array Std.Usize POINTS)
    (position : Nat) : Prop :=
  ∀ i, position ≤ i → i < POINTS.val →
    (nerveCut cuts i).val ≤ length.val ∧
      (0 < i → (nerveCut cuts (i - 1)).val ≤ (nerveCut cuts i).val)

private theorem cutsFrom_step {POINTS : Std.Usize} (length : Std.Usize) (cuts : Array Std.Usize POINTS)
    (position : Nat) (bound : position < POINTS.val) :
    CutsFrom length cuts position ↔
      ((nerveCut cuts position).val ≤ length.val ∧
        (0 < position → (nerveCut cuts (position - 1)).val ≤ (nerveCut cuts position).val)) ∧
      CutsFrom length cuts (position + 1) := by
  constructor
  · intro valid
    exact ⟨valid position (le_refl _) bound, fun i after within => valid i (by omega) within⟩
  · rintro ⟨here, later⟩ i after within
    by_cases same : i = position
    · simpa [same] using here
    · exact later i (by omega) within

private theorem validate_cuts_loop_iff {POINTS : Std.Usize} (cuts : Array Std.Usize POINTS)
    (length position : Std.Usize) (nonempty : 0 < POINTS.val) :
    Nerve.validate_cuts_loop cuts length position = ok (.Ok ()) ↔
      CutsFrom length cuts position.val ∧ nerveCut cuts 0 = 0#usize ∧
        nerveCut cuts (POINTS.val - 1) = length := by
  rw [Nerve.validate_cuts_loop, loop.eq_1]
  simp only [Nerve.validate_cuts_loop.body]
  by_cases before : position < POINTS
  · have bound : position.val < POINTS.val := by simpa using before
    have arrayBound : position.val < cuts.val.length := by simpa using bound
    obtain ⟨cut, lookup, rfl⟩ := spec_imp_exists (Array.index_usize_spec cuts position arrayBound)
    rw [if_pos before, lookup]
    simp only [bind_tc_ok]
    rw [cutsFrom_step length cuts position.val bound, nerveCut_eq cuts position.val bound]
    by_cases over : cuts.val[position.val] > length
    · have tooLong : ¬ cuts.val[position.val].val ≤ length.val := by scalar_tac
      simp [over, tooLong]
    · have bounded : cuts.val[position.val].val ≤ length.val := by scalar_tac
      obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
      have nextVal : next.val = position.val + 1 := by simpa using nextValue
      have later := validate_cuts_loop_iff cuts length next nonempty
      rw [nextVal] at later
      rw [if_neg over]
      by_cases positive : position > 0#usize
      · have positiveVal : 0 < position.val := by simpa using positive
        obtain ⟨previous, subtract, previousValue⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := position) (y := 1#usize) (by scalar_tac))
        have previousVal : previous.val = position.val - 1 := by simpa using previousValue.1
        have previousBound : previous.val < cuts.val.length := by simp only [previousVal]; simp at arrayBound; omega
        obtain ⟨previousCut, previousRun, rfl⟩ := spec_imp_exists
          (Array.index_usize_spec cuts previous previousBound)
        rw [if_pos positive, subtract]
        simp only [bind_tc_ok, previousRun]
        rw [nerveCut_eq cuts (position.val - 1) (by omega)]
        by_cases decreases : cuts.val[previous.val] > cuts.val[position.val]
        · have bad : ¬ cuts.val[position.val - 1].val ≤ cuts.val[position.val].val := by
            have bad : ¬ cuts.val[previous.val].val ≤ cuts.val[position.val].val := by scalar_tac
            simpa only [previousVal] using bad
          simp [decreases, positiveVal, bad]
        · have ordered : cuts.val[position.val - 1].val ≤ cuts.val[position.val].val := by
            have ordered : cuts.val[previous.val].val ≤ cuts.val[position.val].val := by scalar_tac
            simpa only [previousVal] using ordered
          simpa only [Nerve.validate_cuts_loop, Nerve.validate_cuts_loop.body,
            if_neg decreases, increment, bind_tc_ok, bounded, positiveVal, ordered,
            true_implies, and_self, true_and] using later
      · have zero : position.val = 0 := by scalar_tac
        simp only [zero] at bounded
        simpa only [Nerve.validate_cuts_loop, Nerve.validate_cuts_loop.body,
          if_neg positive, increment, bind_tc_ok, zero, bounded, Nat.lt_irrefl,
          false_implies, and_self, true_and, and_true] using later
  · have after : POINTS.val ≤ position.val := by simpa using before
    have noSuffix : CutsFrom length cuts position.val := by intro i lower upper; omega
    have firstBound : 0 < cuts.val.length := by simpa using nonempty
    obtain ⟨first, firstRun, rfl⟩ := spec_imp_exists (Array.index_usize_spec cuts 0#usize firstBound)
    obtain ⟨last, lastSub, lastValue⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := POINTS) (y := 1#usize) (by scalar_tac))
    have lastVal : last.val = POINTS.val - 1 := by simpa using lastValue.1
    have lastBound : last.val < cuts.val.length := by simp only [lastVal]; simp; omega
    obtain ⟨lastCut, lastRun, rfl⟩ := spec_imp_exists (Array.index_usize_spec cuts last lastBound)
    simp only [if_neg before, firstRun, bind_tc_ok, lastSub, lastRun, noSuffix, true_and,
      nerveCut_eq cuts 0 nonempty, nerveCut_eq cuts (POINTS.val - 1) (by omega)]
    by_cases firstZero : cuts.val[0] = 0#usize <;>
      by_cases lastLength : cuts.val[last.val] = length <;>
      simp [firstZero, lastLength, ← lastVal]
termination_by POINTS.val - position.val
decreasing_by scalar_tac

/-- The production validator succeeds exactly for a complete admitted subdivision. -/
theorem validate_cuts_success_iff (T : Type) (V A CAP : Std.Usize) {POINTS : Std.Usize}
    (cuts : Array Std.Usize POINTS) (length : Std.Usize) :
    Nerve.validate_cuts T V A CAP cuts length = ok (.Ok ()) ↔ NerveCutsValid length cuts := by
  unfold Nerve.validate_cuts
  by_cases empty : POINTS = 0#usize
  · simp only [empty, ↓reduceIte, Result.ok.injEq, reduceCtorEq, false_iff]
    intro valid
    simpa [empty] using valid.nonempty
  · have nonempty : 0 < POINTS.val := by scalar_tac
    rw [if_neg empty, validate_cuts_loop_iff cuts length 0#usize nonempty]
    constructor
    · rintro ⟨valid, first, last⟩
      exact ⟨nonempty, fun i bound => (valid i (by simp) bound).1,
        fun i bound => (valid i (by simp) bound).2, first, last⟩
    · intro valid
      exact ⟨fun i _ bound => ⟨valid.bounded i bound, valid.adjacent i bound⟩, valid.first, valid.last⟩

/-- Actual constructor success retains the entire supplied path and cut array.
No path-incidence assumption is needed to characterize this subdivision check. -/
theorem nerve_new_success_iff {T : Type} {V A POINTS CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (cuts : Array Std.Usize POINTS)
    (output : Nerve T V A POINTS CAP) :
    Nerve.new path cuts = ok (.Ok output) ↔ output = ⟨path, cuts⟩ ∧ NerveCutsValid path.length cuts := by
  unfold Nerve.new
  simp only [potentia.path.Path.len, bind_tc_ok]
  cases run : Nerve.validate_cuts T V A CAP cuts path.length with
  | fail error =>
    have invalid : ¬ NerveCutsValid path.length cuts := by
      intro valid
      have returned := (validate_cuts_success_iff T V A CAP cuts path.length).mpr valid
      simp [run] at returned
    simp [invalid]
  | div =>
    have invalid : ¬ NerveCutsValid path.length cuts := by
      intro valid
      have returned := (validate_cuts_success_iff T V A CAP cuts path.length).mpr valid
      simp [run] at returned
    simp [invalid]
  | ok result => cases result with
    | Err error =>
      have invalid : ¬ NerveCutsValid path.length cuts := by
        intro valid
        have returned := (validate_cuts_success_iff T V A CAP cuts path.length).mpr valid
        simp [run] at returned
      simp [invalid, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    | Ok value =>
      cases value
      have valid := (validate_cuts_success_iff T V A CAP cuts path.length).mp run
      simp [valid, core.result.Result.Insts.CoreOpsTry.branch, eq_comm]

private theorem validate_cuts_loop_normal {POINTS : Std.Usize} (cuts : Array Std.Usize POINTS)
    (length position : Std.Usize) (nonempty : 0 < POINTS.val) :
    ∃ result, Nerve.validate_cuts_loop cuts length position = ok result := by
  rw [Nerve.validate_cuts_loop, loop.eq_1]
  simp only [Nerve.validate_cuts_loop.body]
  by_cases before : position < POINTS
  · have bound : position.val < cuts.val.length := by simpa using before
    obtain ⟨cut, lookup, rfl⟩ := spec_imp_exists (Array.index_usize_spec cuts position bound)
    rw [if_pos before, lookup]
    simp only [bind_tc_ok]
    by_cases over : cuts.val[position.val] > length
    · simp [over]
    · obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
      have nextVal : next.val = position.val + 1 := by simpa using nextValue
      have later := validate_cuts_loop_normal cuts length next nonempty
      rw [if_neg over]
      by_cases positive : position > 0#usize
      · obtain ⟨previous, subtract, previousValue⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := position) (y := 1#usize) (by scalar_tac))
        have previousBound : previous.val < cuts.val.length := by
          have : previous.val = position.val - 1 := by simpa using previousValue.1
          have : 0 < position.val := by simpa using positive
          omega
        obtain ⟨previousCut, previousRun, rfl⟩ := spec_imp_exists
          (Array.index_usize_spec cuts previous previousBound)
        rw [if_pos positive, subtract]
        simp only [bind_tc_ok, previousRun]
        by_cases decreases : cuts.val[previous.val] > cuts.val[position.val]
        · simp [decreases]
        · simpa only [Nerve.validate_cuts_loop, Nerve.validate_cuts_loop.body,
            if_neg decreases, increment, bind_tc_ok] using later
      · simpa only [Nerve.validate_cuts_loop, Nerve.validate_cuts_loop.body,
          if_neg positive, increment, bind_tc_ok] using later
  · have firstBound : 0 < cuts.val.length := by simpa using nonempty
    obtain ⟨first, firstRun, rfl⟩ := spec_imp_exists (Array.index_usize_spec cuts 0#usize firstBound)
    obtain ⟨last, lastSub, lastValue⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := POINTS) (y := 1#usize) (by scalar_tac))
    have lastBound : last.val < cuts.val.length := by
      have : last.val = POINTS.val - 1 := by simpa using lastValue.1
      simp at firstBound ⊢
      omega
    obtain ⟨lastCut, lastRun, rfl⟩ := spec_imp_exists (Array.index_usize_spec cuts last lastBound)
    simp only [if_neg before, firstRun, bind_tc_ok]
    by_cases firstZero : cuts.val[0] = 0#usize <;>
      by_cases lastLength : cuts.val[last.val] = length <;>
      simp_all
termination_by POINTS.val - position.val
decreasing_by scalar_tac

/-- Every validator run returns normally, including malformed subdivisions. -/
theorem validate_cuts_normal (T : Type) (V A CAP : Std.Usize) {POINTS : Std.Usize}
    (cuts : Array Std.Usize POINTS) (length : Std.Usize) :
    ∃ result, Nerve.validate_cuts T V A CAP cuts length = ok result := by
  unfold Nerve.validate_cuts
  by_cases empty : POINTS = 0#usize
  · simp [empty]
  · rw [if_neg empty]
    exact validate_cuts_loop_normal cuts length 0#usize (by scalar_tac)

/-- The complete constructor also returns normally for every supplied path. -/
theorem nerve_new_normal {T : Type} {V A POINTS CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (cuts : Array Std.Usize POINTS) :
    ∃ result, Nerve.new path cuts = ok result := by
  obtain ⟨result, run⟩ := validate_cuts_normal T V A CAP cuts path.length
  unfold Nerve.new
  simp only [potentia.path.Path.len, bind_tc_ok, run]
  cases result <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]

/-- Evidence on the complete generated value, retaining both supplied fields. -/
def NerveWitness {T : Type} {V A POINTS CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (cuts : Array Std.Usize POINTS)
    (output : Nerve T V A POINTS CAP) : Prop :=
  output = ⟨path, cuts⟩ ∧ NerveCutsValid output.path.length output.cuts

/-- Attach subdivision evidence only to an actual successful constructor return. -/
def certifyNerve {T : Type} {V A POINTS CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (cuts : Array Std.Usize POINTS) :
    Computation {output : Nerve T V A POINTS CAP // NerveWitness path cuts output} error.NerveError :=
  certify (NerveWitness path cuts) (Nerve.new path cuts) (fun output returned => by
    obtain ⟨rfl, valid⟩ := (nerve_new_success_iff path cuts output).mp returned
    exact ⟨rfl, valid⟩)

/-- Erasure preserves the entire return and every refusal, failure, or divergence. -/
theorem certifyNerve_erases {T : Type} {V A POINTS CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (cuts : Array Std.Usize POINTS) :
    chain (certifyNerve path cuts) (fun output => ok (.Ok output.val)) = Nerve.new path cuts := by
  exact certify_erases _ _ _

/-- Certified success is success of the same complete generated value. -/
theorem certifyNerve_success {T : Type} {V A POINTS CAP : Std.Usize}
    (path : potentia.path.Path T V A CAP) (cuts : Array Std.Usize POINTS)
    (output : {raw : Nerve T V A POINTS CAP // NerveWitness path cuts raw}) :
    certifyNerve path cuts = ok (.Ok output) ↔ Nerve.new path cuts = ok (.Ok output.val) := by
  exact certify_success _ _ _ _

/-- Read the retained cut as an offset bounded by the retained path's length. -/
def nerveCutOffset {T : Type} {V A POINTS CAP : Std.Usize}
    {path : potentia.path.Path T V A CAP} {cuts : Array Std.Usize POINTS}
    (output : {raw : Nerve T V A POINTS CAP // NerveWitness path cuts raw})
    (vertex : Fin POINTS.val) : Fin (output.val.path.length.val + 1) :=
  ⟨(nerveCut output.val.cuts vertex.val).val,
    Nat.lt_succ_of_le (output.property.2.bounded vertex.val vertex.isLt)⟩

/-- Admission supplies an actual final vertex, even for an empty path word. -/
def nerveLastVertex {T : Type} {V A POINTS CAP : Std.Usize}
    {path : potentia.path.Path T V A CAP} {cuts : Array Std.Usize POINTS}
    (output : {raw : Nerve T V A POINTS CAP // NerveWitness path cuts raw}) : Fin POINTS.val :=
  ⟨POINTS.val - 1, by have := output.property.2.nonempty; omega⟩

/-- The final retained cut reaches exactly the end of the complete path word. -/
theorem nerveCutOffset_last {T : Type} {V A POINTS CAP : Std.Usize}
    {path : potentia.path.Path T V A CAP} {cuts : Array Std.Usize POINTS}
    (output : {raw : Nerve T V A POINTS CAP // NerveWitness path cuts raw}) :
    (nerveCutOffset output (nerveLastVertex output)).val = output.val.path.length.val := by
  exact congrArg UScalar.val output.property.2.last

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.nerveCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.nerveCut
/-- info: 'Minerva.Verification.Potentia.nerveCut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.nerveCut_eq
/-- info: 'Minerva.Verification.Potentia.NerveCutsValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveCutsValid
/-- info: 'Minerva.Verification.Potentia.NerveCutsValid.monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveCutsValid.monotone
/-- info: 'Minerva.Verification.Potentia.validate_cuts_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.validate_cuts_success_iff
/-- info: 'Minerva.Verification.Potentia.nerve_new_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.nerve_new_success_iff
/-- info: 'Minerva.Verification.Potentia.validate_cuts_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.validate_cuts_normal
/-- info: 'Minerva.Verification.Potentia.nerve_new_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.nerve_new_normal
/-- info: 'Minerva.Verification.Potentia.NerveWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveWitness
/-- info: 'Minerva.Verification.Potentia.certifyNerve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyNerve
/-- info: 'Minerva.Verification.Potentia.certifyNerve_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyNerve_erases
/-- info: 'Minerva.Verification.Potentia.certifyNerve_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.certifyNerve_success
/-- info: 'Minerva.Verification.Potentia.nerveCutOffset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.nerveCutOffset
/-- info: 'Minerva.Verification.Potentia.nerveLastVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.nerveLastVertex
/-- info: 'Minerva.Verification.Potentia.nerveCutOffset_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.nerveCutOffset_last
/-- info: 'potentia.nerve.Nerve.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms potentia.nerve.Nerve.new
/-- info: 'potentia.nerve.Nerve.validate_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms potentia.nerve.Nerve.validate_cuts

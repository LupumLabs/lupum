import Anna.Shifts

/-! Correctness of a full const size expansion. The driver supplies
    static references and the order of calls on their slices. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.paths anna.prefix anna.wire
open Anna.Paths Anna.Nodes Anna.Routes Anna.Expansion Anna.Budgets
open Anna.Construct Anna.Columns Anna.Spread

namespace Anna.Sizing

structure Driver {S : Type} (src : Source S) where
  extend : Extend S
  record : Row src extend
  cases : Reverse.CasesRun src extend
  dispatch : ∀ s buf first inputs stop todo,
    anna.paths.end first inputs (src.count s) = ok stop →
    (src.kind s).expansion (src.size s) inputs = ok todo →
    extend s buf first inputs = match todo with
      | .Shared size => add_common buf first stop size
      | .Record fs state => record.run fs.val buf first stop state
      | .Tagged xs tag => cases.run xs.val buf first stop inputs >>= fun mid =>
          add_common mid first stop tag
      | .Frame v header => extend v buf first inputs >>= fun mid =>
          add_common mid first stop header

variable {S : Type} {src : Source S} {s : S} {l : Layout} {total : Size}
  {n : Std.U32} {d : Nat} {buf : Sizes} {first inputs : Std.Usize}

private theorem shared (driver : Driver src) {k : Kind S} {stop : Std.Usize}
    (good : Certified src.ops s l total 1#u32) (entry : Entry src s k total 1#u32)
    (step : k.expansion total inputs = ok (.Shared total))
    (run : anna.paths.end first inputs (src.count s) = ok stop)
    (endAt : stop.val = first.val + inputs.val * (1#u32).val) (space : stop.val ≤ buf.length)
    (safe : Ready buf first.val inputs.val total.max.val) :
    ∃ out, driver.extend s buf first inputs = ok out ∧
      Expanded buf out first.val inputs.val (1#u32).val (Widths l) := by
  rw [driver.dispatch _ _ _ _ _ (.Shared total) run (by rw [entry.kind, entry.size]; exact step),
    Deferred.singleton good rfl]
  exact safe.shift good.bounded le_rfl (by simpa using endAt) space

/-- Every input slot is translated by every size on the corresponding
    scanner path. Locations outside the output block are unchanged. -/
theorem correct (driver : Driver src) (built : Built src d s l total n) :
    Correct driver.extend s l total n := by
  induction d generalizing s l total n with
  | zero => exact False.elim built
  | succ d ih =>
    have good := certify built
    obtain ⟨storedSize, count⟩ := stored built
    intro buf first inputs space safe
    have capacity : buf.length ≤ UScalar.max .Usize := by scalar_tac
    obtain ⟨stop, bound, endAt⟩ := endpoint first inputs n (space.trans capacity)
    rw [← count] at bound
    have inside : stop.val ≤ buf.length := endAt.trans_le space
    cases built with
    | bytes entry _ | literal entry _ | uint entry _ _ | flags entry | counted entry _ _ _ _ _ =>
      exact shared driver good entry rfl bound endAt inside safe
    | @record _ fs _ _ _ entry parts fit =>
      obtain ⟨state, out, init, run, filled⟩ :=
        Spread.record driver.record parts (fun _ _ _ _ => ih) buf first stop inputs
          endAt inside fit safe
      refine ⟨out, ?_, filled⟩
      rw [driver.dispatch _ _ _ _ _ (.Record fs state) bound (by
        rw [entry.kind, storedSize]; simp [Kind.expansion, init])]
      exact run
    | @frame h _ v _ _ _ payload entry inner raised _ fit =>
      obtain ⟨width, measure, val, _, _⟩ := Encodings.header h
      have eq : total.max.val = width.val + payload.max.val := by rw [val, raised.2]
      have small : width.val ≤ sliceMax.val := by have le := good.bounded.2; omega
      obtain ⟨mid, run, filled⟩ := ih inner buf first inputs space
        (safe.less (by omega : payload.max.val ≤ total.max.val))
      have lang := Shifts.frame h (certify inner) fit
      rw [← val] at lang
      obtain ⟨out, add, shifted⟩ := Shifts.add good lang endAt inside safe filled
      refine ⟨out, ?_, shifted⟩
      rw [driver.dispatch _ _ _ _ _ (.Frame v (fixed width)) bound (by
        rw [entry.kind]; simp [Kind.expansion, measure, fixed_eq small])]
      simp only [run, bind_tc_ok, add]
    | @tagged _ xs label ns _ _ entry family =>
      have ne : xs.val ≠ [] := by
        intro eq
        have len := family.cases.length_eq
        rw [eq, List.length_nil] at len
        have zero := List.eq_nil_of_length_eq_zero len.symm
        have pos := family.positive
        rw [family.sum, zero] at pos
        simp [Routes.total] at pos
      obtain ⟨mid, run, filled⟩ := Reverse.cases_exact driver.cases (Blocks.group family) ne
        (fun _ _ _ _ => ih) buf first stop inputs (by rwa [← family.sum]) inside
        (safe.less (Nat.sub_le _ _))
      rw [← family.sum] at filled
      have lang := Blocks.tagged (Choices.tags xs.val) ns label
      obtain ⟨out, add, shifted⟩ := Shifts.add (h := 1#usize) good lang endAt inside safe filled
      have small : (1#usize).val ≤ sliceMax.val := by
        rw [slice_max]; cases System.Platform.numBits_eq <;> simp [*]
      refine ⟨out, ?_, shifted⟩
      rw [driver.dispatch _ _ _ _ _ (.Tagged xs (fixed 1#usize)) bound (by
        rw [entry.kind]; simp [Kind.expansion, fixed_eq small])]
      simp only [run, bind_tc_ok, add]

/-- info: 'Anna.Sizing.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms correct

end Anna.Sizing

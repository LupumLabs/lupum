/- Contract-relative proofs for the extracted Dot identity crossing. -/
import Dot.Funs

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Dot

abbrev ValidDot := minerva.metis.dot.Dot
abbrev RawDot := minerva.metis.dot.RawDot
abbrev InvalidDot := minerva.metis.dot.InvalidDot
abbrev NonzeroCounter :=
  core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner

@[simp] private theorem new_eq (counter : Std.U64) :
    core.num.nonzero.NonZero.new
      U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner counter =
      ok (if h : counter.val = 0 then (none : Option NonzeroCounter)
          else some ⟨counter, h⟩) := rfl

@[simp] private theorem get_eq (counter : NonzeroCounter) :
    core.num.nonzero.NonZero.get
      U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner counter =
      ok counter.val := rfl

/-- Exact policy of the source-selected identity crossing. Zero is refused
    with its station; a nonzero counter is carried by the validated Dot and is
    recovered exactly by surrender to RawDot. The station remains unrestricted. -/
theorem parts_policy (station : Std.U32) (counter : Std.U64) :
    minerva.metis.dot.dot_parts_extraction_root station counter =
      if h : counter.val = 0 then
        ok (core.result.Result.Err ({ station } : InvalidDot))
      else
        ok (core.result.Result.Ok
          (({ station, counter := ⟨counter, h⟩ } : ValidDot),
           ({ station, counter } : RawDot))) := by
  unfold minerva.metis.dot.dot_parts_extraction_root
    minerva.metis.dot.Dot.from_parts minerva.metis.dot.Dot.raw
  by_cases h : counter.val = 0 <;> simp [h]

/-- The non-dot counter zero is refused for every station, including station
    zero: station authentication is deliberately not Dot's law. -/
theorem parts_refuses_zero (station : Std.U32) :
    minerva.metis.dot.dot_parts_extraction_root station 0#u64 =
      ok (core.result.Result.Err ({ station } : InvalidDot)) := by
  rw [parts_policy]
  simp

/-- Every nonzero word crosses successfully and surrenders to the exact raw
    coordinate offered by the caller. -/
theorem parts_accepts_nonzero (station : Std.U32) (counter : Std.U64)
    (h : counter.val ≠ 0) :
    minerva.metis.dot.dot_parts_extraction_root station counter =
      ok (core.result.Result.Ok
        (({ station, counter := ⟨counter, h⟩ } : ValidDot),
         ({ station, counter } : RawDot))) := by
  rw [parts_policy]
  simp [h]

/-- info: 'Dot.parts_policy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Dot.parts_policy

/-- info: 'Dot.parts_refuses_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Dot.parts_refuses_zero

/-- info: 'Dot.parts_accepts_nonzero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Dot.parts_accepts_nonzero

end Dot

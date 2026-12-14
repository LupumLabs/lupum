import Vav.Certified

namespace Vav.CertifiedExamples

open Aeneas Aeneas.Std Result vav_core
open MinervaExtract.ResultModel

private def emptyBytes : Slice U8 := ⟨[], by scalar_tac⟩

example : CheckedLowering.lower (.Literal true) ⟨0, by decide⟩ 1#usize emptyBytes trivial =
    ok (.Err { kind := .Arity, offset := 0#usize }) :=
  CheckedLowering.lower_refusal (.Literal true) ⟨0, by decide⟩ (.Literal true)
    1#usize emptyBytes trivial (by simp [core.lower]) _
    (Checker.arity_refused _ _ _ _ (by simp [emptyBytes]) (by decide))

example (bytes : Slice U8) (oversized : Slice.len bytes > 262144#usize) :
    CheckedLowering.lower (.Literal true) ⟨0, by decide⟩ 1#usize bytes trivial =
      ok (.Err { kind := .ByteLimit, offset := 0#usize }) :=
  CheckedLowering.lower_refusal (.Literal true) ⟨0, by decide⟩ (.Literal true)
    1#usize bytes trivial (by simp [core.lower]) _ (Checker.oversized_refused _ _ _ _ oversized)

example (bytes : Slice U8)
    (accepted : check.validate (.Literal true) 0#usize 0#usize bytes = ok (.Ok ())) :
    CheckedLowering.lower (.Literal true) ⟨0, by decide⟩ 0#usize bytes trivial =
      ok (.Ok ⟨.Literal true, CheckedLowering.ofResults (.Literal true) ⟨0, by decide⟩
        (.Literal true) 0#usize bytes trivial (by simp [core.lower]) accepted⟩) :=
  CheckedLowering.lower_return _ _ _ _ _ _ _ accepted

/-- A downstream witness belongs to the particular checked return and retains its payload. -/
example (bytes : Slice U8)
    (accepted : check.validate (.Literal true) 0#usize 0#usize bytes = ok (.Ok ())) (tag : Nat) :
    let checked := CheckedLowering.ofResults (.Literal true) ⟨0, by decide⟩
      (.Literal true) 0#usize bytes trivial (by simp [core.lower]) accepted
    Dependent.certifyType (fun _ => Nat)
      (CheckedLowering.lower (.Literal true) ⟨0, by decide⟩ 0#usize bytes trivial)
      (fun _ _ => tag) = ok (.Ok ⟨⟨.Literal true, checked⟩, tag⟩) := by
  apply Dependent.certifyType_of_return
  exact CheckedLowering.lower_return _ _ _ _ _ _ _ accepted

end Vav.CertifiedExamples

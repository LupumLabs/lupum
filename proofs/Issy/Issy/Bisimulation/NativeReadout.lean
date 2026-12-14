import Issy.Bisimulation.Native
import Issy.Bisimulation.Readout

/-! The extracted checker supplies validity on the machine systems.
Use only that postcondition, without assuming the stronger exact graph. -/

namespace Issy.Bisimulation.Native

open Aeneas Aeneas.Std Result WP MinervaOrder.Spine

/-- The accepted graph itself supplies a separator of at most the reported
depth. This reads the denoted graph, without evaluating Rust's DAG writer. -/
theorem accepted_separator (left right : Slice Rel) (challenges : Slice Chal)
    (replies : Slice Std.Usize) (root depth : Std.Usize)
    (accepted : issy.bisimulation.spoiler_check_extraction_root left right challenges replies root =
      ok (issy.bisimulation.Verdict.Apart depth)) :
    let graph := toGraph challenges.val replies.val root
    let φ := Readout.formula graph Readout.aligned root.val
    ∃ hr : root.val < challenges.length, Readout.depth φ ≤ depth.val ∧
      Sat (machine left.val) challenges.val[root.val].left.val φ ∧
      ¬Sat (machine right.val) challenges.val[root.val].right.val φ := by
  have hs := check_parts_spec left right challenges replies root
  unfold issy.bisimulation.spoiler_check_extraction_root at accepted
  rw [accepted, spec_ok] at hs
  obtain ⟨hr, valid, hd⟩ := hs depth rfl
  refine ⟨hr, ?_, ?_⟩
  · simpa [toGraph, toRecord, hd] using Readout.depth_le valid Readout.aligned _ valid.2
  · simpa [toGraph, toRecord] using Readout.separates valid Readout.aligned (by intros; rfl) _ valid.2

/-- info: 'Issy.Bisimulation.Native.accepted_separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.accepted_separator

end Issy.Bisimulation.Native

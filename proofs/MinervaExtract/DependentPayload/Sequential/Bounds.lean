import DependentPayload.Sequential.Admission
import DependentPayload.Dispatcher.Bounds

/-! Represented source plus finite depth/work bounds suffices for successful admission. -/

namespace DependentPayload.Sequential

open Aeneas Aeneas.Std Result dependent_sequential
open Dispatcher (next next_val)

def sourceHeight : Source → Nat
  | .Identity | .Collect _ _ | .Select _ | .Advance => 1
  | .Sequence p q => 1 + max (sourceHeight p) (sourceHeight q)
  | .Branch g p q => 1 + max (Dispatcher.guardHeight g) (max (sourceHeight p) (sourceHeight q))

def sourceNodes : Source → Nat
  | .Identity | .Collect _ _ | .Select _ | .Advance => 1
  | .Sequence p q => 1 + sourceNodes p + sourceNodes q
  | .Branch g p q => 1 + Vav.targetNodes g + sourceNodes p + sourceNodes q

theorem enter_enough (depth remaining : Usize) (hd : 0 < depth.val) (hr : 0 < remaining.val) :
    enterModel depth remaining = (.Ok (next depth), next remaining) := by
  rw [enterModel, Dispatcher.enter_enough depth remaining hd hr]
  rfl

theorem validate_complete (captures : Usize) {source : Source} {i j : RetainedSource.Stage}
    {p : RetainedSource.Command (captures.val + 1) i j} (rep : Represents source p)
    (depth remaining : Usize) (height : sourceHeight source ≤ depth.val)
    (work : sourceNodes source ≤ remaining.val) :
    ∃ after, validateModel source (encodeStage i) captures depth remaining = (.Ok (encodeStage j), after) ∧
      after.val + sourceNodes source = remaining.val := by
  induction rep generalizing depth remaining with
  | identity | collect | select | advance =>
      refine ⟨next remaining, ?_, ?_⟩
      · rw [validateModel, enter_enough depth remaining (by simp only [sourceHeight] at height; omega)
          (by simp only [sourceNodes] at work; omega)]
        simp [andThen, transitionModel, encodeStage]
      · simp only [next_val, sourceNodes] at *; omega
  | sequence hp hq ihp ihq =>
      simp only [sourceHeight, sourceNodes] at height work ⊢
      have hd : 0 < depth.val := by omega
      have hr : 0 < remaining.val := by omega
      obtain ⟨sp, hp, wp⟩ := ihp (next depth) (next remaining)
        (by simp only [next_val]; omega) (by simp only [next_val]; omega)
      obtain ⟨sq, hq, wq⟩ := ihq (next depth) sp
        (by simp only [next_val]; omega) (by simp only [next_val] at wp; omega)
      refine ⟨sq, ?_, ?_⟩
      · simp only [validateModel, enter_enough depth remaining hd hr, andThen, hp, hq]
      · simp only [next_val] at wp; omega
  | branch encoded hp hq ihp ihq =>
      simp only [sourceHeight, sourceNodes] at height work ⊢
      have hd : 0 < depth.val := by omega
      have hr : 0 < remaining.val := by omega
      obtain ⟨sg, hg, wg⟩ := Dispatcher.guard_complete _ captures (next depth) (next remaining) encoded.inScope
        (by simp only [next_val]; omega) (by simp only [next_val]; omega)
      obtain ⟨sp, hp, wp⟩ := ihp (next depth) sg
        (by simp only [next_val]; omega) (by simp only [next_val] at wg; omega)
      obtain ⟨sq, hq, wq⟩ := ihq (next depth) sp
        (by simp only [next_val]; omega) (by simp only [next_val] at wg; omega)
      refine ⟨sq, ?_, ?_⟩
      · simp only [validateModel, enter_enough depth remaining hd hr, andThen, guardModel, hg, liftAdmission, hp, hq,
          ↓reduceIte]
      · simp only [next_val] at wg; omega

theorem new_complete {source : Source} (captures : Slice Bool)
    {p : RetainedSource.Command (captures.val.length + 1) .start .advanced} (rep : Represents source p)
    (remaining : Usize) (height : sourceHeight source ≤ 32) (work : sourceNodes source ≤ remaining.val) :
    ∃ after, Program.new source captures remaining = ok (.Ok ⟨source, captures⟩, after) ∧
      after.val + sourceNodes source = remaining.val := by
  obtain ⟨after, accepted, cost⟩ := validate_complete captures.len rep 32#usize remaining height work
  refine ⟨after, ?_, cost⟩
  rw [new_exact]
  change validateModel source .Start captures.len 32#usize remaining = (.Ok .Advanced, after) at accepted
  simp [newModel, accepted, andThen]

end DependentPayload.Sequential

/-- info: 'DependentPayload.Sequential.sourceHeight' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.sourceHeight

/-- info: 'DependentPayload.Sequential.sourceNodes' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.sourceNodes

/-- info: 'DependentPayload.Sequential.enter_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.enter_enough

/-- info: 'DependentPayload.Sequential.validate_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.validate_complete

/-- info: 'DependentPayload.Sequential.new_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.new_complete

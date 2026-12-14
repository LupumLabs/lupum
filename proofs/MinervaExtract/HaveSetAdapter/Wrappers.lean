/- Exact delegation and provenance for the public have-set decoder wrappers. -/
import HaveSetAdapter.Reachability

open Aeneas Aeneas.Std Result
open minerva

namespace HaveSetAdapter

/-- The public default budget is exactly the input length. -/
def defaultBudget (bytes : Slice Std.U8) : PublicBudget := Slice.len bytes

/-- The default prefix wrapper delegates without changing the decoder result. -/
theorem fromPrefix_delegates (bytes : Slice Std.U8) :
    metis.dot_set.wire.dot_set_from_prefix_extraction_root bytes =
      metis.dot_set.wire.dot_set_from_prefix_with_budget_extraction_root
        bytes (defaultBudget bytes) := by
  rfl

/-- The default whole-frame wrapper delegates with the input-length budget. -/
theorem fromBytes_delegates (bytes : Slice Std.U8) :
    metis.dot_set.wire.dot_set_from_bytes_extraction_root bytes =
      metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
        bytes (defaultBudget bytes) := by
  rfl

/-- Exact outcomes of whole-frame tail enforcement. Decoder refusals pass
    through unchanged; only a successful prefix with a nonempty tail creates
    `UnexpectedLength`. -/
inductive WholeFrameRelation (bytes : Slice Std.U8) (budget : PublicBudget) :
    core.result.Result WholeState PublicError → Prop where
  | prefixError (error : PublicError)
      (step : metis.dot_set.wire.DotSet.from_prefix_with_budget bytes budget =
        ok (.Err error)) : WholeFrameRelation bytes budget (.Err error)
  | success (dots : WholeState) (tail : Slice Std.U8)
      (step : metis.dot_set.wire.DotSet.from_prefix_with_budget bytes budget =
        ok (.Ok (dots, tail)))
      (empty : tail.val = []) :
      WholeFrameRelation bytes budget (.Ok dots)
  | trailing (dots : WholeState) (tail : Slice Std.U8) (expected : Std.Usize)
      (step : metis.dot_set.wire.DotSet.from_prefix_with_budget bytes budget =
        ok (.Ok (dots, tail)))
      (nonempty : tail.val ≠ [])
      (difference : Slice.len bytes - Slice.len tail = ok expected) :
      WholeFrameRelation bytes budget
        (.Err (.UnexpectedLength expected (Slice.len bytes)))

/-- The caller-budget whole-frame wrapper has exactly `WholeFrameRelation`. -/
theorem fromBytesWithBudget_relation (bytes : Slice Std.U8)
    (budget : PublicBudget) (outcome)
    (returned :
      metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
          bytes budget = ok outcome) :
    WholeFrameRelation bytes budget outcome := by
  unfold metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
    metis.dot_set.wire.DotSet.from_bytes_with_budget at returned
  generalize prefixEq :
    metis.dot_set.wire.DotSet.from_prefix_with_budget bytes budget =
      prefixResult at returned
  cases prefixResult with
  | fail error => simp at returned
  | div => simp at returned
  | ok result =>
      cases result with
      | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
              at returned
          subst outcome
          exact .prefixError error prefixEq
      | Ok pair =>
          rcases pair with ⟨dots, tail⟩
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.slice.Slice.is_empty] at returned
          split at returned
          · have outcomeEq : outcome = .Ok dots := by simpa using returned.symm
            subst outcome
            exact .success dots tail prefixEq (by assumption)
          · generalize differenceEq : Slice.len bytes - Slice.len tail =
                differenceResult at returned
            cases differenceResult with
            | fail error => simp at returned
            | div => simp at returned
            | ok expected =>
                have outcomeEq : outcome =
                    .Err (.UnexpectedLength expected (Slice.len bytes)) := by
                  simpa using returned.symm
                subst outcome
                exact .trailing dots tail expected prefixEq (by assumption)
                  differenceEq

/-- The default whole-frame wrapper has the same relation at its derived
    input-length budget. -/
theorem fromBytes_relation (bytes : Slice Std.U8) (outcome)
    (returned : metis.dot_set.wire.dot_set_from_bytes_extraction_root bytes =
      ok outcome) : WholeFrameRelation bytes (defaultBudget bytes) outcome := by
  rw [fromBytes_delegates] at returned
  exact fromBytesWithBudget_relation bytes (defaultBudget bytes) outcome returned

/-- A successful default prefix result inherits decoder provenance. -/
theorem fromPrefix_success_reachable (bytes tail : Slice Std.U8)
    (dots : WholeState)
    (returned : metis.dot_set.wire.dot_set_from_prefix_extraction_root bytes =
      ok (.Ok (dots, tail))) : DecodedReachable dots := by
  rw [fromPrefix_delegates] at returned
  exact .decode bytes (defaultBudget bytes) returned

/-- A successful caller-budget whole-frame result inherits decoder provenance.
    Failure branches receive no such provenance constructor. -/
theorem fromBytesWithBudget_success_reachable (bytes : Slice Std.U8)
    (budget : PublicBudget) (dots : WholeState)
    (returned :
      metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
          bytes budget = ok (.Ok dots)) : DecodedReachable dots := by
  have related := fromBytesWithBudget_relation bytes budget (.Ok dots) returned
  cases related with
  | success _ tail step empty =>
      exact .decode bytes budget step

/-- A successful default whole-frame result inherits decoder provenance. -/
theorem fromBytes_success_reachable (bytes : Slice Std.U8) (dots : WholeState)
    (returned : metis.dot_set.wire.dot_set_from_bytes_extraction_root bytes =
      ok (.Ok dots)) : DecodedReachable dots := by
  rw [fromBytes_delegates] at returned
  exact fromBytesWithBudget_success_reachable bytes (defaultBudget bytes) dots returned

end HaveSetAdapter

/-! Wrapper closure adds no axioms beyond the generated source contacts. -/

/-- info: 'HaveSetAdapter.fromPrefix_delegates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetAdapter.fromPrefix_delegates

/-- info: 'HaveSetAdapter.fromBytes_delegates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetAdapter.fromBytes_delegates

/-- info: 'HaveSetAdapter.fromBytesWithBudget_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetAdapter.fromBytesWithBudget_relation

/-- info: 'HaveSetAdapter.fromBytes_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetAdapter.fromBytes_relation

/-- info: 'HaveSetAdapter.fromPrefix_success_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetAdapter.fromPrefix_success_reachable

/-- info: 'HaveSetAdapter.fromBytesWithBudget_success_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetAdapter.fromBytesWithBudget_success_reachable

/-- info: 'HaveSetAdapter.fromBytes_success_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetAdapter.fromBytes_success_reachable

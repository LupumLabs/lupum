/- Source-derived flat-to-map adapter relation. -/
import HaveSetAdapter.Funs
import Pure.Reachability
import ScalarCasts

open Aeneas Aeneas.Std Result WP
open minerva

namespace HaveSetAdapter

abbrev PublicError := metis.dot_set.wire.error.HaveSetDecodeError
abbrev PublicBudget := metis.dot_set.wire.error.HaveSetDecodeBudget
abbrev WholeState := minerva.metis.dot_set.DotSet

/-- Exact concrete collection fold selected from the production adapter. -/
def FlatToMap (decoded : pure.PureDecoded) (dots : WholeState) : Prop :=
  metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0
      { slice := alloc.vec.Vec.deref decoded.stations, i := 0 }
      decoded.runs ({ entries := [] }) 0#usize =
    ok dots.stations

/-- The source adapter's machine-word budget represented as its decoder word. -/
def decoderBudget (budget : PublicBudget) : Std.U64 :=
  UScalar.cast .U64 budget

@[simp]
theorem decoderBudget_val (budget : PublicBudget) :
    (decoderBudget budget).val = budget.val := by
  unfold decoderBudget
  exact MinervaExtract.ScalarCasts.usize_to_u64_val budget

theorem budget_conversion (budget : PublicBudget) :
    U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from budget =
      ok (.Ok (decoderBudget budget)) := by
  simp [U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    core.num.tryFromUScalar, decoderBudget]
  have bound := budget.hBounds
  cases System.Platform.numBits_eq <;>
    simp_all [Std.U64.max, Std.U64.numBits, UScalarTy.numBits] <;> omega

/-- The public error is the exact constructor-preserving source lift. -/
def LiftedError (source : pure.PureDecodeError) (outward : PublicError) : Prop :=
  metis.dot_set.wire.lift source = ok outward

theorem lift_total (source : pure.PureDecodeError) :
    ∃ outward, LiftedError source outward := by
  cases source <;> simp [LiftedError, metis.dot_set.wire.lift]

theorem lift_injective {left right : pure.PureDecodeError}
    {outward : PublicError} (leftLifted : LiftedError left outward)
    (rightLifted : LiftedError right outward) : left = right := by
  have liftedEq := leftLifted.trans rightLifted.symm
  clear leftLifted rightLifted
  cases left <;> cases right <;>
    simp [metis.dot_set.wire.lift] at liftedEq ⊢
  all_goals exact liftedEq

/-- Successful adaptation preserves the canonical frame and untouched tail. -/
def SuccessRelation (bytes : Slice Std.U8) (budget : PublicBudget)
    (dots : WholeState) (tail : Slice Std.U8) : Prop :=
  ∃ (success : pure.PureDecodeSuccess) (frame : pure.CanonicalFrame),
    pure.decode_prefix_with_budget bytes (decoderBudget budget) =
        ok (.Ok success) ∧
      pure.flatStationValues success.decoded.stations.val = frame.headers ∧
      pure.flatRunValues success.decoded.runs.val = frame.flatRuns ∧
      frame.cost + success.remaining_budget.val = (decoderBudget budget).val ∧
      FlatToMap success.decoded dots ∧
      tail.val = bytes.val.drop success.decoded.consumed.val

/-- Refusal preserves the exact pure error through the public lift. -/
def ErrorRelation (bytes : Slice Std.U8) (budget : PublicBudget)
    (outward : PublicError) : Prop :=
  ∃ source : pure.PureDecodeError,
    pure.decode_prefix_with_budget bytes (decoderBudget budget) =
        ok (.Err source) ∧
      LiftedError source outward

/-- The public result is related to the exact decoder and adapter source paths. -/
def Relation (bytes : Slice Std.U8) (budget : PublicBudget) :
    core.result.Result (WholeState × Slice Std.U8) PublicError → Prop
  | .Ok (dots, tail) => SuccessRelation bytes budget dots tail
  | .Err error => ErrorRelation bytes budget error

theorem SuccessRelation.provenance {bytes : Slice Std.U8}
    {budget : PublicBudget} {dots : WholeState} {tail : Slice Std.U8}
    (related : SuccessRelation bytes budget dots tail) :
    ∃ success : pure.PureDecodeSuccess,
      pure.ProductionReachable success ∧
        FlatToMap success.decoded dots ∧
        tail.val = bytes.val.drop success.decoded.consumed.val := by
  rcases related with
    ⟨success, _frame, decoded, _stations, _runs, _allowance,
      collection, tailExact⟩
  exact ⟨success, .decode bytes (decoderBudget budget) decoded,
    collection, tailExact⟩

theorem extraction_root_relation (bytes : Slice Std.U8)
    (budget : PublicBudget) (outcome)
    (returned :
      metis.dot_set.wire.dot_set_from_prefix_with_budget_extraction_root
        bytes budget = ok outcome) :
    Relation bytes budget outcome := by
  unfold metis.dot_set.wire.dot_set_from_prefix_with_budget_extraction_root
    metis.dot_set.wire.DotSet.from_prefix_with_budget
    metis.dot_set.wire.error.HaveSetDecodeBudget.max_dots at returned
  simp only [bind_tc_ok] at returned
  rw [budget_conversion] at returned
  simp only [bind_tc_ok, core.result.Result.unwrap_or] at returned
  generalize hDecoded :
    pure.decode_prefix_with_budget bytes (decoderBudget budget) = decodedResult
      at returned
  have decoderSpec :=
    pure.decode_prefix_with_budget_frame bytes (decoderBudget budget)
  rw [hDecoded] at decoderSpec
  cases decodedResult with
  | fail error => simp at decoderSpec
  | div => simp at decoderSpec
  | ok decodedResult =>
      cases decodedResult with
      | Err source =>
          cases source <;>
            simp [core.result.Result.map_err, BuiltinFnOnce,
              metis.dot_set.wire.lift,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              Relation, ErrorRelation, LiftedError] at returned ⊢
          all_goals
            subst outcome
            exact ⟨_, hDecoded, rfl⟩
      | Ok success =>
          rcases decoderSpec with
            ⟨cursorBound, ⟨frame, _, stations, runs, allowance, _⟩,
              _accepted⟩
          simp only [core.result.Result.map_err, BuiltinFnOnce, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTry.branch,
            alloc.collections.btree.map.BTreeMapKVGlobal.new,
            SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter]
              at returned
          generalize hFold :
            metis.dot_set.wire.DotSet.from_prefix_with_budget_loop0
              { slice := alloc.vec.Vec.deref success.decoded.stations, i := 0 }
              success.decoded.runs { entries := [] } 0#usize = foldResult
                at returned
          cases foldResult with
          | fail error => simp at returned
          | div => simp at returned
          | ok outputStations =>
              simp [core.slice.Slice.get,
                core.slice.index.SliceIndexRangeFromUsizeSlice.get,
                cursorBound, Aeneas.Std.lift]
                  at returned
              subst outcome
              exact ⟨success, frame, hDecoded, stations, runs, allowance,
                hFold, rfl⟩

end HaveSetAdapter

/-! The adapter relation adds no axioms beyond the generated source contacts. -/

/-- info: 'HaveSetAdapter.decoderBudget_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetAdapter.decoderBudget_val

/-- info: 'HaveSetAdapter.budget_conversion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HaveSetAdapter.budget_conversion

/-- info: 'HaveSetAdapter.lift_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HaveSetAdapter.lift_total

/-- info: 'HaveSetAdapter.lift_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms HaveSetAdapter.lift_injective

/-- info: 'HaveSetAdapter.extraction_root_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.extraction_root_relation

/-- info: 'HaveSetAdapter.SuccessRelation.provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.SuccessRelation.provenance

/- Production provenance for map-backed have-set decoder results. -/
import HaveSetAdapter.Materialize

open Aeneas Aeneas.Std Result
open minerva

namespace HaveSetAdapter

/-- Map-backed values enter through an exact successful invocation of the
    public budgeted prefix adapter. -/
inductive DecodedReachable : WholeState → Prop where
  | decode (bytes : Slice Std.U8) (budget : PublicBudget)
      {dots : WholeState} {tail : Slice Std.U8}
      (step :
        metis.dot_set.wire.dot_set_from_prefix_with_budget_extraction_root
            bytes budget = ok (.Ok (dots, tail))) :
      DecodedReachable dots

/-- Every reachable value retains one exact public adapter invocation. -/
theorem DecodedReachable.origin {dots : WholeState}
    (reachable : DecodedReachable dots) :
    ∃ bytes budget tail,
      metis.dot_set.wire.dot_set_from_prefix_with_budget_extraction_root
          bytes budget = ok (.Ok (dots, tail)) := by
  cases reachable with
  | decode bytes budget step =>
      exact ⟨bytes, budget, _, step⟩

/-- Adapter provenance exposes the canonical flat frame, exact allowance,
    concrete collection fold, and untouched suffix. -/
theorem DecodedReachable.contract {dots : WholeState}
    (reachable : DecodedReachable dots) :
    ∃ (bytes : Slice Std.U8) (budget : PublicBudget) (tail : Slice Std.U8)
        (success : pure.PureDecodeSuccess) (frame : pure.CanonicalFrame),
      metis.dot_set.wire.dot_set_from_prefix_with_budget_extraction_root
          bytes budget = ok (.Ok (dots, tail)) ∧
        pure.decode_prefix_with_budget bytes (decoderBudget budget) =
          ok (.Ok success) ∧
        pure.flatStationValues success.decoded.stations.val = frame.headers ∧
        pure.flatRunValues success.decoded.runs.val = frame.flatRuns ∧
        frame.cost + success.remaining_budget.val =
          (decoderBudget budget).val ∧
        FlatToMap success.decoded dots ∧
        tail.val = bytes.val.drop success.decoded.consumed.val := by
  cases reachable with
  | decode bytes budget step =>
      have related := extraction_root_relation bytes budget _ step
      change SuccessRelation bytes budget dots _ at related
      rcases related with
        ⟨success, frame, decoded, stations, runs, allowance, collection,
          tailExact⟩
      exact ⟨bytes, budget, _, success, frame, step, decoded, stations, runs,
        allowance, collection, tailExact⟩

/-- Map-backed provenance retains the source-derived decoder origin. -/
theorem DecodedReachable.decoderProvenance {dots : WholeState}
    (reachable : DecodedReachable dots) :
    ∃ success : pure.PureDecodeSuccess,
      pure.ProductionReachable success ∧ FlatToMap success.decoded dots := by
  rcases reachable.contract with
    ⟨bytes, budget, _tail, success, _frame, _adapter, decoded, _stations,
      _runs, _allowance, collection, _tailExact⟩
  exact ⟨success, .decode bytes (decoderBudget budget) decoded, collection⟩

/-- Every production-decoded map has the exact canonical frame retained by
    the source decoder. -/
theorem DecodedReachable.refinesFrame {dots : WholeState}
    (reachable : DecodedReachable dots) :
    ∃ frame : pure.CanonicalFrame, Station.RefinesFrame dots frame := by
  rcases reachable.contract with
    ⟨_bytes, _budget, _tail, success, frame, _adapter, _decoded, stations,
      runs, _allowance, collection, _tailExact⟩
  exact ⟨frame,
    FlatToMap.refinesFrame stations runs collection⟩

end HaveSetAdapter

/-! Provenance adds no axioms beyond the source-derived adapter relation. -/

/-- info: 'HaveSetAdapter.DecodedReachable.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.DecodedReachable.origin

/-- info: 'HaveSetAdapter.DecodedReachable.contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.DecodedReachable.contract

/-- info: 'HaveSetAdapter.DecodedReachable.decoderProvenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.DecodedReachable.decoderProvenance

/-- info: 'HaveSetAdapter.DecodedReachable.refinesFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HaveSetAdapter.DecodedReachable.refinesFrame

/- Production provenance for the map-free have-set decoder. -/
import Pure.Prefix.Decoder

open Aeneas Aeneas.Std Result WP

namespace pure

/-- Successful generated decoder values enter through an exact source-derived
    invocation. This relation does not cover the public map-backed adapter. -/
inductive ProductionReachable : PureDecodeSuccess → Prop where
  | decode (bytes : Slice Std.U8) (initialBudget : Std.U64)
      {success : PureDecodeSuccess}
      (step : decode_prefix_with_budget bytes initialBudget =
        .ok (.Ok success)) :
      ProductionReachable success

/-- Every reachable success retains one exact generated invocation. -/
theorem ProductionReachable.origin {success : PureDecodeSuccess}
    (reachable : ProductionReachable success) :
    ∃ bytes initialBudget,
      decode_prefix_with_budget bytes initialBudget = .ok (.Ok success) := by
  cases reachable with
  | decode bytes initialBudget step =>
      exact ⟨bytes, initialBudget, step⟩

/-- Production provenance supplies the canonical frame, exact allowance,
    cursor bound, accepted bytes, and untouched suffix. -/
theorem ProductionReachable.contract {success : PureDecodeSuccess}
    (reachable : ProductionReachable success) :
    ∃ (bytes : Slice Std.U8) (initialBudget : Std.U64)
        (frame : CanonicalFrame),
      decode_prefix_with_budget bytes initialBudget = .ok (.Ok success) ∧
        success.decoded.consumed.val ≤ bytes.length ∧
        flatStationValues success.decoded.stations.val = frame.headers ∧
        flatRunValues success.decoded.runs.val = frame.flatRuns ∧
        frame.cost + success.remaining_budget.val = initialBudget.val ∧
        bytes.val = encodedFrameBytes success.decoded ++
          bytes.val.drop success.decoded.consumed.val := by
  obtain ⟨bytes, initialBudget, step⟩ := reachable.origin
  have frameSpec := decode_prefix_with_budget_frame bytes initialBudget
  rw [step] at frameSpec
  rcases frameSpec with
    ⟨cursorBound, ⟨frame, _, stations, runs, allowance, _⟩,
      acceptedPrefix⟩
  refine ⟨bytes, initialBudget, frame, step, cursorBound, stations, runs,
    allowance, ?_⟩
  rw [← acceptedPrefix]
  exact (List.take_append_drop success.decoded.consumed.val bytes.val).symm

/-- Generated encoding agrees with the accepted prefix of one origin input. -/
def ReencodesPrefix (success : PureDecodeSuccess) (bytes : Slice Std.U8) :
    Prop :=
  WP.spec success.decoded.encode fun encoded =>
    encoded.val = bytes.val.take success.decoded.consumed.val

/-- Every reachable success re-encodes to its exact accepted prefix. -/
theorem ProductionReachable.reencodes {success : PureDecodeSuccess}
    (reachable : ProductionReachable success) :
    ∃ bytes initialBudget,
      decode_prefix_with_budget bytes initialBudget = .ok (.Ok success) ∧
        ReencodesPrefix success bytes := by
  obtain ⟨bytes, initialBudget, step⟩ := reachable.origin
  refine ⟨bytes, initialBudget, step, ?_⟩
  have reencodes := decode_prefix_with_budget_reencode bytes initialBudget
  unfold ReencodesPrefix
  rw [step] at reencodes
  simpa only [WP.spec_ok] using reencodes

end pure

/-! Provenance adds no axioms beyond the generated decoder contract. -/

/-- info: 'pure.ProductionReachable.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.ProductionReachable.origin

/-- info: 'pure.ProductionReachable.contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.ProductionReachable.contract

/-- info: 'pure.ProductionReachable.reencodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.ProductionReachable.reencodes

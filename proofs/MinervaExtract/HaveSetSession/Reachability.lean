/- Provenance closure for source-linked `DotSet` producers. -/
import HaveSetAdapter.Wrappers
import Station.Normalize
import Station.Restriction

open Aeneas Aeneas.Std Result
open minerva

namespace HaveSetSession

abbrev State := Station.WholeState

/-- Ghost ownership of a Rust `Cut`. Aeneas erases the nominal newtype to a
    `VersionVector` alias, so the private constructor restores that capability
    boundary without admitting a raw vector producer. -/
structure WitnessedCut where
  private mk ::
  value : minerva.metis.attest.Cut
  wellFormed : Station.CutWellFormed value

/-- Values produced by the source-linked constructors, decoders, point update,
    and whole-set algebra contacts. -/
inductive ProductionReachable : State → Prop where
  | decoded {dots : State} (origin : HaveSetAdapter.DecodedReachable dots) :
      ProductionReachable dots
  | decodePrefix {bytes tail : Slice Std.U8} {dots : State}
      (step :
        minerva.metis.dot_set.wire.dot_set_from_prefix_extraction_root bytes =
          ok (.Ok (dots, tail))) : ProductionReachable dots
  | decodeBytesWithBudget {bytes : Slice Std.U8}
      {budget : HaveSetAdapter.PublicBudget} {dots : State}
      (step :
        minerva.metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
            bytes budget = ok (.Ok dots)) : ProductionReachable dots
  | decodeBytes {bytes : Slice Std.U8} {dots : State}
      (step :
        minerva.metis.dot_set.wire.dot_set_from_bytes_extraction_root bytes =
          ok (.Ok dots)) : ProductionReachable dots
  | new {dots : State}
      (step : minerva.metis.dot_set.dot_set_new_extraction_root = ok dots) :
      ProductionReachable dots
  | default {dots : State}
      (step : minerva.metis.dot_set.dot_set_default_extraction_root = ok dots) :
      ProductionReachable dots
  | witnessed {cut : WitnessedCut} {dots : State}
      (step :
        minerva.metis.dot_set.dot_set_from_witnessed_extraction_root cut.value =
          ok (cut.value, dots)) : ProductionReachable dots
  | cloned {before after : State} (source : ProductionReachable before)
      (step : minerva.metis.dot_set.dot_set_clone_extraction_root before =
        ok after) : ProductionReachable after
  | insert {before after : State} {dot : minerva.metis.dot.Dot}
      {inserted : Bool} (source : ProductionReachable before)
      (step : minerva.metis.dot_set.dot_set_insert_extraction_root before dot =
        ok (after, inserted)) : ProductionReachable after
  | restrict {before after : State} {schedule : List Std.U32}
      (source : ProductionReachable before)
      (step : Station.restrictSchedule before schedule = ok after) :
      ProductionReachable after
  | merge {left right result : State}
      (leftSource : ProductionReachable left)
      (rightSource : ProductionReachable right)
      (step :
        minerva.metis.dot_set.algebra.dot_set_merge_extraction_root left right =
          ok result) : ProductionReachable result
  | intersect {left right result : State}
      (leftSource : ProductionReachable left)
      (rightSource : ProductionReachable right)
      (step :
        minerva.metis.dot_set.algebra.dot_set_intersect_extraction_root left right =
          ok result) : ProductionReachable result

/-- Every admitted producer preserves the concrete whole-set invariant. -/
theorem productionReachable_canonical {dots : State}
    (reachable : ProductionReachable dots) : Station.WholeCanonical dots := by
  induction reachable with
  | decoded origin =>
      obtain ⟨_, refines⟩ := origin.refinesFrame
      exact refines.1
  | decodePrefix step =>
      obtain ⟨_, refines⟩ :=
        (HaveSetAdapter.fromPrefix_success_reachable _ _ _ step).refinesFrame
      exact refines.1
  | decodeBytesWithBudget step =>
      obtain ⟨_, refines⟩ :=
        (HaveSetAdapter.fromBytesWithBudget_success_reachable _ _ _ step).refinesFrame
      exact refines.1
  | decodeBytes step =>
      obtain ⟨_, refines⟩ :=
        (HaveSetAdapter.fromBytes_success_reachable _ _ step).refinesFrame
      exact refines.1
  | new step =>
      have produced := Station.dot_set_new_spec
      rw [step] at produced
      exact produced.1
  | default step =>
      have produced := Station.dot_set_default_spec
      rw [step] at produced
      exact produced.1
  | @witnessed cut dots step =>
      have produced :=
        Station.dot_set_from_witnessed_spec cut.value cut.wellFormed
      rw [step] at produced
      exact produced.2.1
  | cloned source step canonical =>
      rw [Station.dot_set_clone_exact] at step
      exact Result.ok.inj step ▸ canonical
  | @insert before after dot inserted source step canonical =>
      have produced := Station.dot_set_insert_spec before dot canonical
      rw [step] at produced
      exact produced.1
  | @restrict before after schedule source step canonical =>
      have preserved :=
        Station.restrictSchedule_canonical before schedule canonical
      rw [step] at preserved
      exact preserved
  | merge leftSource rightSource step leftCanonical rightCanonical =>
      have produced := Station.dot_set_merge_spec _ _ leftCanonical rightCanonical
      rw [step] at produced
      exact produced.1
  | intersect leftSource rightSource step leftCanonical rightCanonical =>
      have produced :=
        Station.dot_set_intersect_spec _ _ leftCanonical rightCanonical
      rw [step] at produced
      exact produced.1

/-- Every admitted producer has an exact canonical frame representative. -/
theorem ProductionReachable.refinesFrame {dots : State}
    (reachable : ProductionReachable dots) :
    ∃ frame : pure.CanonicalFrame, Station.RefinesFrame dots frame :=
  ⟨Station.canonicalFrame dots (productionReachable_canonical reachable),
    Station.canonicalFrame_refines dots
      (productionReachable_canonical reachable)⟩

end HaveSetSession

/-! Session closure adds no axioms beyond executable collection models. -/

/-- info: 'HaveSetSession.productionReachable_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.productionReachable_canonical

/-- info: 'HaveSetSession.ProductionReachable.refinesFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.ProductionReachable.refinesFrame

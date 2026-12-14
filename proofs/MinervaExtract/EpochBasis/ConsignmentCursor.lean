/- Exact placement and state transitions of the production consignment cursor. -/
import EpochBasis.RefoundMap
import EpochBasis.Placement

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.Materialization

abbrev Dot := metis.dot.Dot
abbrev Locus := metis.rhapsody.placement.Locus
abbrev Cursor := metis.rhapsody.refound.consignment.ConsignmentCursor
abbrev Map := metis.rhapsody.refound.RefoundMap

def place (previous : Option (Dot × Locus)) (dot : Dot) : Locus :=
  match previous with
  | none => { anchor := .Origin, rank := Placement.baseRank dot.station }
  | some (held, locus) =>
      let rank := if held.station = dot.station ∧
          held.counter.val.val + 1 = dot.counter.val.val then
        Placement.successor locus.rank else Placement.baseRank dot.station
      { anchor := .After ⟨held.station, held.counter.val⟩, rank }

def transition (before : Cursor) (map : Map) (old : Dot) (visible : Bool) :
    Option Dot → Option (Dot × Locus) × Cursor
  | none => (none, before)
  | some dot =>
      if !visible && (Refound.ceiling map old).val < old.counter.val.val then
        (none, before)
      else
        let placement := (dot, place before.previous dot)
        (some placement, { previous := some placement })

private theorem checked_adjacent (left right : Std.U64) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
        (Std.U64.checked_add left 1#u64) (some right) =
      ok (decide (left.val + 1 = right.val)) := by
  have spec := Std.U64.checked_add_bv_spec left 1#u64
  cases computed : Std.U64.checked_add left 1#u64 with
  | none =>
      simp only [computed, show (1#u64).val = 1 from rfl] at spec
      have different : left.val + 1 ≠ right.val := by scalar_tac
      simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, different]
  | some sum =>
      simp only [computed, show (1#u64).val = 1 from rfl] at spec
      simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        core.cmp.impls.PartialEqU64.eq, liftFun2,
        UScalar.eq_equiv, spec.2.1]

/-- The actual constructor starts without an emitted predecessor. -/
theorem new_exact :
    metis.rhapsody.refound.consignment.consignment_cursor_new_extraction_root =
      ok ({ previous := none } : Cursor) := rfl

/-- After the actual image read, placement and cursor update introduce no new failure. -/
theorem carry_exact (before : Cursor) (map : Map) (old : Dot) (visible : Bool) :
    metis.rhapsody.refound.consignment.consignment_cursor_extraction_root
        before map old visible =
      (do
        let image ← metis.rhapsody.refound.RefoundMap.translate map old
        ok (transition before map old visible image)) := by
  unfold metis.rhapsody.refound.consignment.consignment_cursor_extraction_root
    metis.rhapsody.refound.consignment.ConsignmentCursor.carry
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  cases metis.rhapsody.refound.RefoundMap.translate map old with
  | fail error => simp
  | div => simp
  | ok image =>
      cases image with
      | none => simp [transition]
      | some dot =>
          simp only [bind_tc_ok, metis.dot.Dot.impl.station,
            metis.dot.Dot.impl.counter, core.num.nonzero.NonZero.get,
            MinervaExtract.NonZeroModel.denote, VersionVector.get_eq_pure,
            Placement.base_rank_exact, checked_adjacent, lift]
          cases previous : before.previous with
          | none =>
              cases visible with
              | true => simp [transition, place, previous]
              | false =>
                  simp [transition, place, previous, Refound.ceiling]
                  split <;> rfl
          | some pair =>
              rcases pair with ⟨held, locus⟩
              cases visible <;>
                by_cases same : held.station = dot.station <;>
                by_cases adjacent : held.counter.val.val + 1 = dot.counter.val.val
              all_goals simp [transition, place, previous, Refound.ceiling,
                core.num.nonzero.NonZero.get, MinervaExtract.NonZeroModel.denote,
                same, adjacent, Placement.chain_step_exact,
                core.convert.IntoFrom.into,
                PairU32U64.Insts.CoreConvertFromDot.from,
                metis.dot.RawDot.Insts.CoreConvertFromDot.from, metis.dot.Dot.raw]
              all_goals split <;> rfl

/-- The queried station's bound makes the cursor total with its exact image decision. -/
theorem carry_spec (before : Cursor) (map : Map) (old : Dot) (visible : Bool)
    (bounded : (Refound.live map old).val ≤ (Refound.ceiling map old).val) :
    metis.rhapsody.refound.consignment.consignment_cursor_extraction_root before map old visible
      ⦃ result => ∃ image, Refound.Image map old image ∧
        result = transition before map old visible image ⦄ := by
  rw [carry_exact]
  obtain ⟨image, returned, admitted⟩ := WP.spec_imp_exists (Refound.translate_spec map old bounded)
  simp only [returned, bind_tc_ok, spec_ok]
  exact ⟨image, admitted, rfl⟩

def Retained (before : Cursor) : Option (Dot × Locus) × Cursor → Prop
  | (none, after) => after = before
  | (some placement, after) => after.previous = some placement

/-- Every normal return preserves the omitted cursor or retains the emitted placement. -/
theorem carry_retains (before : Cursor) (map : Map) (old : Dot) (visible : Bool)
    (result : Option (Dot × Locus) × Cursor)
    (returned : metis.rhapsody.refound.consignment.consignment_cursor_extraction_root
      before map old visible = ok result) : Retained before result := by
  rw [carry_exact] at returned
  cases read : metis.rhapsody.refound.RefoundMap.translate map old with
  | fail error => simp [read] at returned
  | div => simp [read] at returned
  | ok image =>
      simp only [read, bind_tc_ok, Result.ok.injEq] at returned
      rw [← returned]
      cases image with
      | none => rfl
      | some dot => simp only [transition]; split <;> rfl

/-- An emitted slot carries the actual image and the exact position after its predecessor. -/
theorem emitted_spec (before after : Cursor) (map : Map) (old : Dot) (visible : Bool)
    (placement : Dot × Locus)
    (returned : metis.rhapsody.refound.consignment.consignment_cursor_extraction_root
      before map old visible = ok (some placement, after)) :
    metis.rhapsody.refound.RefoundMap.translate map old = ok (some placement.1) ∧
      (visible = true ∨ old.counter.val.val ≤ (Refound.ceiling map old).val) ∧
      placement.2 = place before.previous placement.1 ∧ after.previous = some placement := by
  rw [carry_exact] at returned
  cases read : metis.rhapsody.refound.RefoundMap.translate map old with
  | fail error => simp [read] at returned
  | div => simp [read] at returned
  | ok image =>
      cases image with
      | none => simp [read, transition] at returned
      | some dot =>
          simp only [read, bind_tc_ok, transition] at returned
          split at returned
          · simp at returned
          · rename_i kept
            simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at returned
            rcases returned with ⟨rfl, rfl⟩
            refine ⟨rfl, ?_, rfl, rfl⟩
            cases visible <;> simp_all

end EpochBasis.Materialization

/-- info: 'EpochBasis.Materialization.new_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms EpochBasis.Materialization.new_exact

/-- info: 'EpochBasis.Materialization.carry_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Materialization.carry_exact

/-- info: 'EpochBasis.Materialization.carry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Materialization.carry_spec

/-- info: 'EpochBasis.Materialization.carry_retains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Materialization.carry_retains

/-- info: 'EpochBasis.Materialization.emitted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Materialization.emitted_spec

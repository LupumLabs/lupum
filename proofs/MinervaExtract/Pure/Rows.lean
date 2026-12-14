/- Flat decoder blocks refined into the canonical row carrier. -/
import Pure.Format
import ListChain

open Aeneas Aeneas.Std
open MinervaExtract.CanonicalRows

namespace pure

/-- Embed every flat record's local validity into the bounded run type. -/
def refinedRuns (station : Std.U32) (runs : List FlatRun)
    (valid : ∀ run ∈ runs, run.ValidFor station) :
    List (Run Std.U64.max) :=
  runs.pmap
    (P := fun run => run.ValidFor station)
    (fun run runValid => checkedRun run.2.1 run.2.2 runValid.2)
    valid

@[simp]
theorem refinedRuns_nil (station : Std.U32)
    (valid : ∀ run ∈ ([] : List FlatRun), run.ValidFor station) :
    refinedRuns station [] valid = [] := by
  simp [refinedRuns]

@[simp]
theorem refinedRuns_cons
    (station : Std.U32) (run : FlatRun) (runs : List FlatRun)
    (valid : ∀ member ∈ run :: runs, member.ValidFor station) :
    refinedRuns station (run :: runs) valid =
      checkedRun run.2.1 run.2.2 (valid run (by simp)).2 ::
        refinedRuns station runs (fun member hMember =>
          valid member (by simp [hMember])) := by
  simp [refinedRuns]

/-- Refinement preserves each accepted wire spelling. -/
theorem refinedRuns_toWire
    (station : Std.U32) (runs : List FlatRun)
    (valid : ∀ run ∈ runs, run.ValidFor station) :
    (refinedRuns station runs valid).map Run.toWire =
      runs.map fun run => wireRun run.2.1 run.2.2 := by
  unfold refinedRuns
  rw [List.map_pmap]
  calc
    runs.pmap
        (fun run runValid =>
          Run.toWire (checkedRun run.2.1 run.2.2 runValid.2)) valid =
      runs.pmap
        (fun run _ => wireRun run.2.1 run.2.2) valid := by
          apply List.pmap_congr_left
          intro run _ runValid _
          exact checkedRun_toWire run.2.1 run.2.2 runValid.2
    _ = runs.map (fun run => wireRun run.2.1 run.2.2) :=
      List.pmap_eq_map _

/-- Refinement preserves the number of run records. -/
theorem refinedRuns_length
    (station : Std.U32) (runs : List FlatRun)
    (valid : ∀ run ∈ runs, run.ValidFor station) :
    (refinedRuns station runs valid).length = runs.length := by
  unfold refinedRuns
  exact List.length_pmap

/-- Refinement preserves the exact sum of run lengths. -/
theorem refinedRuns_cost
    (station : Std.U32) (runs : List FlatRun)
    (valid : ∀ run ∈ runs, run.ValidFor station) :
    Row.cost (refinedRuns station runs valid) = blockCost runs := by
  rw [Row.cost_eq_sum]
  calc
    ((refinedRuns station runs valid).map fun run => run.val.cost).sum =
        ((refinedRuns station runs valid).map fun run => run.toWire.len).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro run _
      exact run.toWire_len.symm
    _ = ((runs.map fun run => wireRun run.2.1 run.2.2).map
          WireRun.len).sum := by
      have wireLengths :=
        congrArg (fun wireRuns => (wireRuns.map WireRun.len).sum)
          (refinedRuns_toWire station runs valid)
      change
        (List.map (WireRun.len ∘ Run.toWire)
          (refinedRuns station runs valid)).sum =
        (List.map WireRun.len
          (runs.map fun run => wireRun run.2.1 run.2.2)).sum
      simpa only [List.map_map] using wireLengths
    _ = blockCost runs := by
      rw [List.map_map]
      rfl

/-- The flat adjacency relation is unchanged by bounded-run refinement. -/
theorem checkedRun_separated_of_flat
    {station : Std.U32} (left right : FlatRun)
    (leftValid : left.ValidFor station)
    (rightValid : right.ValidFor station)
    (separated : left.Separated right) :
    Run.Separated
      (checkedRun left.2.1 left.2.2 leftValid.2)
      (checkedRun right.2.1 right.2.2 rightValid.2) := by
  unfold Run.Separated checkedRun wireRun WireRun.toClosed
  exact separated

/-- A station row whose relational invariant is carried with the value. -/
structure CanonicalStationRow where
  station : Std.U32
  row : Row Std.U64.max
  canonical : row.Canonical

namespace CanonicalBlock

/-- Construct the proof-side row represented by one accepted flat block. -/
def toRow {station : Std.U32} {floor : Std.U64} {runs : List FlatRun}
    (canonical : CanonicalBlock station floor runs) : Row Std.U64.max where
  floor := ⟨floor.val, by scalar_tac⟩
  runs := refinedRuns station runs canonical.1

/-- The constructed row retains the flat block's canonicality. -/
theorem toRow_canonical
    {station : Std.U32} {floor : Std.U64} {runs : List FlatRun}
    (canonical : CanonicalBlock station floor runs) :
    (toRow canonical).Canonical := by
  constructor
  · cases runs with
    | nil => simp [toRow, refinedRuns]
    | cons first rest =>
        intro run hHead
        have hRun :
            run = checkedRun first.2.1 first.2.2
              (canonical.1 first (by simp)).2 := by
          simpa [toRow, refinedRuns_cons] using hHead.symm
        subst run
        change floor.val + 2 ≤ first.2.1.val
        exact canonical.2.1 first (by simp)
  · unfold toRow refinedRuns
    apply MinervaExtract.ListChain.pmap
      (R := FlatRun.Separated) (S := Run.Separated)
      (preserves := fun left right leftValid rightValid separated =>
        checkedRun_separated_of_flat left right leftValid rightValid separated)
      canonical.2.2 canonical.1

/-- Package station identity and row canonicality into one proof-side value. -/
def toStationRow
    {station : Std.U32} {floor : Std.U64} {runs : List FlatRun}
    (canonical : CanonicalBlock station floor runs) : CanonicalStationRow where
  station := station
  row := toRow canonical
  canonical := toRow_canonical canonical

/-- The constructed row's exceptional cost is the decoder's exact block cost. -/
theorem toRow_cost
    {station : Std.U32} {floor : Std.U64} {runs : List FlatRun}
    (canonical : CanonicalBlock station floor runs) :
    Row.cost (toRow canonical).runs = blockCost runs :=
  refinedRuns_cost station runs canonical.1

/-- The packaged row reproduces every accepted flat run spelling. -/
theorem toStationRow_toWire
    {station : Std.U32} {floor : Std.U64} {runs : List FlatRun}
    (canonical : CanonicalBlock station floor runs) :
    ((toStationRow canonical).row.runs.map Run.toWire) =
      runs.map fun run => wireRun run.2.1 run.2.2 :=
  refinedRuns_toWire station runs canonical.1

end CanonicalBlock

/-- An accepted generated station block constructs a canonical typed row with
    the same wire spelling and exact exceptional cost. -/
theorem decode_station_runs_row_format
    (bytes : Slice Std.U8) (pos : Std.Usize) (station : Std.U32)
    (floor : Std.U64) (runCount : Std.U32) (dotBudget : Std.U64)
    (runs : alloc.vec.Vec FlatRun)
    (hPos : pos.val ≤ bytes.length) (hRuns : runs.length < pos.val) :
    decode_station_runs bytes pos station floor runCount dotBudget runs ⦃
      blockResult newRuns =>
        match blockResult with
        | .Advanced newPos newBudget =>
            ∃ block,
              ∃ canonical : CanonicalBlock station floor block,
                newRuns.val = runs.val ++ block ∧
                  pos.val ≤ newPos.val ∧
                  newPos.val ≤ bytes.length ∧
                  newRuns.length < newPos.val ∧
                  block.length = runCount.val ∧
                  newBudget.val + blockCost block = dotBudget.val ∧
                  let row := canonical.toStationRow
                  row.station = station ∧
                    row.row.floor.val = floor.val ∧
                    row.row.runs.map Run.toWire =
                      block.map (fun run => wireRun run.2.1 run.2.2) ∧
                    Row.cost row.row.runs = blockCost block
        | .Refused _ => True ⦄ := by
  apply WP.spec_mono (decode_station_runs_format bytes pos station floor
    runCount dotBudget runs hPos hRuns)
  rintro ⟨blockResult, newRuns⟩ state
  cases blockResult with
  | Refused => trivial
  | Advanced newPos newBudget =>
      rcases state with
        ⟨block, hValue, canonical, hMonotone, hNewPos, hCapacity, hLength,
          hBudget⟩
      refine ⟨block, canonical, hValue, hMonotone, hNewPos, hCapacity,
        hLength, hBudget, rfl, rfl, canonical.toStationRow_toWire,
        canonical.toRow_cost⟩

end pure

/-! The flat-to-row bridge reaches no generated external. -/

/-- info: 'pure.refinedRuns_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.refinedRuns_nil

/-- info: 'pure.refinedRuns_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.refinedRuns_cons

/-- info: 'pure.checkedRun_separated_of_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.checkedRun_separated_of_flat

/-- info: 'pure.refinedRuns_toWire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.refinedRuns_toWire

/-- info: 'pure.refinedRuns_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.refinedRuns_cost

/-- info: 'pure.refinedRuns_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.refinedRuns_length

/-- info: 'pure.CanonicalBlock.toRow_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalBlock.toRow_canonical

/-- info: 'pure.CanonicalBlock.toRow_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalBlock.toRow_cost

/-- info: 'pure.CanonicalBlock.toStationRow_toWire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalBlock.toStationRow_toWire

/-- info: 'pure.decode_station_runs_row_format' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_station_runs_row_format

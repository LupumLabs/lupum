/- Semantic frame state for the generated outer station loop. -/
import Pure.Frame
import Pure.Prefix.WireState

open Aeneas Aeneas.Std Result

namespace pure

/-- Semantic state retained while the generated loop has not refused. -/
def SemanticFrameState (initialBudget : Std.U64)
    (stations : alloc.vec.Vec (Std.U32 × Std.U64))
    (runs : alloc.vec.Vec FlatRun) (previous : Option Std.U32)
    (budget : Std.U64) (count : Std.U32)
    (refusal : Option PureDecodeError) : Prop :=
  refusal.isNone = true →
    ∃ frame : CanonicalFrame,
      flatStationValues stations.val = frame.headers ∧
        flatRunValues runs.val = frame.flatRuns ∧
        budget.val + frame.cost = initialBudget.val ∧
        frame.rows.length = count.val ∧
        previous = frame.lastStation

/-- One accepted block extends every active whole-frame view exactly once. -/
theorem SemanticFrameState.advance
    (initialBudget : Std.U64)
    (stations : alloc.vec.Vec (Std.U32 × Std.U64))
    (runs : alloc.vec.Vec FlatRun) (previous : Option Std.U32)
    (budget : Std.U64) (count : Std.U32)
    (active : SemanticFrameState initialBudget stations runs previous budget
      count none)
    {station : Std.U32} {floor : Std.U64} {block : List FlatRun}
    (canonical : CanonicalBlock station floor block)
    (nonempty : floor.val ≠ 0 ∨ block ≠ [])
    (after : ∀ frame : CanonicalFrame,
      previous = frame.lastStation →
        ∀ prior ∈ frame.rows.getLast?, prior.station.val < station.val)
    (newStations : alloc.vec.Vec (Std.U32 × Std.U64))
    (newRuns : alloc.vec.Vec FlatRun) (newBudget : Std.U64)
    (newCount : Std.U32)
    (hStations : newStations.val = stations.val ++ [(station, floor)])
    (hRuns : newRuns.val = runs.val ++ block)
    (hBudget : newBudget.val + blockCost block = budget.val)
    (hCount : newCount.val = count.val + 1) :
    SemanticFrameState initialBudget newStations newRuns (some station)
      newBudget newCount none := by
  intro _
  rcases active (by simp) with
    ⟨frame, hFrameStations, hFrameRuns, hFrameBudget, hFrameCount,
      hPrevious⟩
  let next := frame.appendBlock canonical nonempty (after frame hPrevious)
  refine ⟨next, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      flatStationValues newStations.val =
          flatStationValues stations.val ++ [(station.val, floor.val)] := by
        simp [hStations, flatStationValues]
      _ = frame.headers ++ [(station.val, floor.val)] := by
        rw [hFrameStations]
      _ = next.headers := by simp [next]
  · calc
      flatRunValues newRuns.val =
          flatRunValues runs.val ++ flatRunValues block := by
        simp [hRuns, flatRunValues]
      _ = frame.flatRuns ++ flatRunValues block := by rw [hFrameRuns]
      _ = next.flatRuns := by simp [next]
  · simp only [next, CanonicalFrame.appendBlock_cost]
    omega
  · simp only [next, CanonicalFrame.appendBlock, CanonicalFrame.append]
    simp [hFrameCount, hCount]
  · symm
    simp [next, CanonicalFrame.appendBlock, CanonicalBlock.toStationRow]

/-- Semantic and exact-wire state retained while the outer loop is active. -/
def ActiveFrameState (bytes : Slice Std.U8) (framePrefix : List Std.U8)
    (initialBudget : Std.U64)
    (stations : alloc.vec.Vec (Std.U32 × Std.U64))
    (runs : alloc.vec.Vec FlatRun) (previous : Option Std.U32)
    (budget : Std.U64) (pos : Std.Usize) (count : Std.U32)
    (refusal : Option PureDecodeError) : Prop :=
  SemanticFrameState initialBudget stations runs previous budget count refusal ∧
    ActiveWireState bytes framePrefix stations runs previous pos count refusal

/-- One accepted block advances semantic and exact-wire state together. -/
theorem ActiveFrameState.advance
    (bytes : Slice Std.U8) (framePrefix : List Std.U8)
    (initialBudget : Std.U64)
    (stations : alloc.vec.Vec (Std.U32 × Std.U64))
    (runs : alloc.vec.Vec FlatRun) (previous : Option Std.U32)
    (budget : Std.U64) (pos : Std.Usize) (count : Std.U32)
    (active : ActiveFrameState bytes framePrefix initialBudget stations runs
      previous budget pos count none)
    {station : Std.U32} {floor : Std.U64} {block : List FlatRun}
    (canonical : CanonicalBlock station floor block)
    (nonempty : floor.val ≠ 0 ∨ block ≠ [])
    (afterRows : ∀ frame : CanonicalFrame,
      previous = frame.lastStation →
        ∀ prior ∈ frame.rows.getLast?, prior.station.val < station.val)
    (afterStation : ∀ prior, previous = some prior →
      prior.val < station.val)
    (runCount : Std.U32)
    (newStations : alloc.vec.Vec (Std.U32 × Std.U64))
    (newRuns : alloc.vec.Vec FlatRun) (newBudget : Std.U64)
    (newPos : Std.Usize) (newCount : Std.U32)
    (hStations : newStations.val = stations.val ++ [(station, floor)])
    (hRuns : newRuns.val = runs.val ++ block)
    (hBudget : newBudget.val + blockCost block = budget.val)
    (hRunCount : block.length = runCount.val)
    (hCount : newCount.val = count.val + 1)
    (hBytes : bytes.val.take newPos.val =
      bytes.val.take pos.val ++
        encodedStationHeaderBytes station floor runCount ++
        encodedRuns block) :
    ActiveFrameState bytes framePrefix initialBudget newStations newRuns
      (some station) newBudget newPos newCount none := by
  rcases active with ⟨semantic, wire⟩
  constructor
  · exact SemanticFrameState.advance initialBudget stations runs previous
      budget count semantic canonical nonempty afterRows newStations
      newRuns newBudget newCount hStations hRuns hBudget hCount
  · exact ActiveWireState.advance bytes framePrefix stations runs previous pos
      count wire canonical nonempty afterStation runCount newStations newRuns
      newPos newCount hStations hRuns hRunCount hCount hBytes

end pure

/-! The semantic state reaches no generated external. -/

/-- info: 'pure.SemanticFrameState.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.SemanticFrameState.advance

/-- info: 'pure.ActiveFrameState.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.ActiveFrameState.advance

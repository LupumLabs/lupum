/- Decoder-side format invariants for the generated have-set wire core. -/
import Pure.Proofs
import Span.Rows

open Aeneas Aeneas.Std Result
open MinervaExtract.CanonicalRows

namespace pure

/-- The proof-side wire spelling of one generated flat run. -/
def wireRun (start len : Std.U64) : WireRun where
  start := start.val
  len := len.val

/-- Refine a generated run once the decoder's local checks are proved. -/
def checkedRun (start len : Std.U64)
    (valid : (wireRun start len).Valid Std.U64.max) : Run Std.U64.max :=
  ⟨(wireRun start len).toClosed, WireRun.toClosed_valid valid⟩

/-- Refinement preserves the generated `(start, len)` spelling exactly. -/
theorem checkedRun_toWire (start len : Std.U64)
    (valid : (wireRun start len).Valid Std.U64.max) :
    Run.toWire (checkedRun start len valid) = wireRun start len :=
  WireRun.toWire_toClosed valid

/-- The decoder's next-run bound is exactly two past the accepted endpoint,
    unless the word ceiling makes another canonical run impossible. -/
def SuccessorBound (start len : Std.U64) (next : Option Std.U64) : Prop :=
  let last := start.val + (len.val - 1)
  (Std.U64.max - 2 < last ∧ next = none) ∨
    (last ≤ Std.U64.max - 2 ∧
      ∃ bound, next = some bound ∧ bound.val = last + 2)

/-- The first-run bound computed from a station floor. -/
def InitialBound (floor : Std.U64) (next : Option Std.U64) : Prop :=
  (Std.U64.max - 2 < floor.val ∧ next = none) ∨
    (floor.val ≤ Std.U64.max - 2 ∧
      ∃ bound, next = some bound ∧ bound.val = floor.val + 2)

/-- A successful successor-bound handoff is precisely canonical separation
    between the two refined runs. -/
theorem separated_of_successorBound
    (leftStart leftLen rightStart rightLen bound : Std.U64)
    (leftValid : (wireRun leftStart leftLen).Valid Std.U64.max)
    (rightValid : (wireRun rightStart rightLen).Valid Std.U64.max)
    (hBound : SuccessorBound leftStart leftLen (some bound))
    (hStart : bound.val ≤ rightStart.val) :
    Run.Separated (checkedRun leftStart leftLen leftValid)
      (checkedRun rightStart rightLen rightValid) := by
  simp only [SuccessorBound, Option.some.injEq] at hBound
  rcases hBound with ⟨_, hNone⟩ | ⟨_, next, _, hNext⟩
  · contradiction
  · subst next
    unfold Run.Separated checkedRun wireRun WireRun.toClosed
    change leftStart.val + (leftLen.val - 1) + 2 ≤ rightStart.val
    omega

/-! ## Flat station blocks -/

/-- One generated flat run record. -/
abbrev FlatRun := Std.U32 × Std.U64 × Std.U64

namespace FlatRun

/-- The record belongs to `station` and refines to a bounded nonempty run. -/
def ValidFor (station : Std.U32) (run : FlatRun) : Prop :=
  run.1 = station ∧ (wireRun run.2.1 run.2.2).Valid Std.U64.max

/-- Adjacent flat records spell canonically separated closed runs. -/
def Separated (left right : FlatRun) : Prop :=
  left.2.1.val + (left.2.2.val - 1) + 2 ≤ right.2.1.val

end FlatRun

/-- The scalar successor witness implies the flat relation directly. -/
theorem flatSeparated_of_successorBound
    (left right : FlatRun) (bound : Std.U64)
    (hBound : SuccessorBound left.2.1 left.2.2 (some bound))
    (hStart : bound.val ≤ right.2.1.val) :
    left.Separated right := by
  simp only [SuccessorBound, Option.some.injEq] at hBound
  rcases hBound with ⟨_, hNone⟩ | ⟨_, next, _, hNext⟩
  · contradiction
  · subst next
    unfold FlatRun.Separated
    omega

/-- The proof-side invariant for one station's contiguous flat run block. -/
def CanonicalBlock (station : Std.U32) (floor : Std.U64)
    (runs : List FlatRun) : Prop :=
  (∀ run ∈ runs, run.ValidFor station) ∧
    (∀ run ∈ runs.head?, floor.val + 2 ≤ run.2.1.val) ∧
    runs.IsChain FlatRun.Separated

/-- The bound state is initial for an empty block and follows the last
    accepted run otherwise. -/
def BlockBound (floor : Std.U64) (runs : List FlatRun)
    (next : Option Std.U64) : Prop :=
  (runs = [] → InitialBound floor next) ∧
    ∀ run ∈ runs.getLast?, SuccessorBound run.2.1 run.2.2 next

/-- Number of dots represented by a flat run block. -/
def blockCost (runs : List FlatRun) : Nat :=
  (runs.map fun run => run.2.2.val).sum

@[simp]
theorem blockCost_append (left right : List FlatRun) :
    blockCost (left ++ right) = blockCost left + blockCost right := by
  simp [blockCost]

@[simp]
theorem blockCost_singleton (run : FlatRun) :
    blockCost [run] = run.2.2.val := by
  simp [blockCost]

/-- Every concrete bound emitted by the canonical handoff is positive. -/
theorem successorBound_positive
    (start len bound : Std.U64)
    (state : SuccessorBound start len (some bound)) :
    1 ≤ bound.val := by
  simp only [SuccessorBound, Option.some.injEq] at state
  rcases state with ⟨_, impossible⟩ | ⟨_, next, _, hNext⟩
  · contradiction
  · subst next
    omega

/-- A concrete initial station bound is positive. -/
theorem initialBound_positive
    (floor bound : Std.U64) (state : InitialBound floor (some bound)) :
    1 ≤ bound.val := by
  simp [InitialBound] at state
  omega

/-- Appending one locally valid, properly bounded record preserves the flat
    station-block invariant. -/
theorem CanonicalBlock.concat
    {station : Std.U32} {floor : Std.U64} {runs : List FlatRun}
    (canonical : CanonicalBlock station floor runs) (run : FlatRun)
    (valid : run.ValidFor station)
    (first : runs = [] → floor.val + 2 ≤ run.2.1.val)
    (next : ∀ previous ∈ runs.getLast?, previous.Separated run) :
    CanonicalBlock station floor (runs ++ [run]) := by
  unfold CanonicalBlock at canonical ⊢
  refine ⟨?_, ?_, canonical.2.2.append (.singleton _) ?_⟩
  · intro member hMember
    simp only [List.mem_append, List.mem_singleton] at hMember
    exact hMember.elim (canonical.1 member) (fun h => h ▸ valid)
  · cases runs with
    | nil => simpa using first rfl
    | cons head tail => simpa using canonical.2.1
  · intro previous hPrevious successor hSuccessor
    have : run = successor := by simpa using hSuccessor
    subst successor
    exact next previous hPrevious

/-- The generated bound handoff supplies exactly the premises needed to
    extend a canonical flat block. -/
theorem CanonicalBlock.concat_of_bound
    {station : Std.U32} {floor bound : Std.U64} {runs : List FlatRun}
    (canonical : CanonicalBlock station floor runs)
    (state : BlockBound floor runs (some bound))
    (start len : Std.U64)
    (valid : (wireRun start len).Valid Std.U64.max)
    (hStart : bound.val ≤ start.val)
    {next : Option Std.U64} (hNext : SuccessorBound start len next) :
    CanonicalBlock station floor (runs ++ [(station, start, len)]) ∧
      BlockBound floor (runs ++ [(station, start, len)]) next := by
  let run : FlatRun := (station, start, len)
  have hFirst : runs = [] → floor.val + 2 ≤ run.2.1.val := by
    intro hEmpty
    have hInitial : bound.val = floor.val + 2 := by
      have initial := state.1 hEmpty
      simp only [InitialBound, Option.some.injEq] at initial
      simp_all
    simp only [run]
    omega
  have hLast : ∀ previous ∈ runs.getLast?, previous.Separated run := by
    intro previous hPrevious
    exact flatSeparated_of_successorBound previous run bound
      (state.2 previous hPrevious) hStart
  constructor
  · apply canonical.concat run
    · exact ⟨rfl, valid⟩
    · exact hFirst
    · exact hLast
  · constructor
    · simp
    · intro last hLastMember
      have : last = run := by simpa [run] using hLastMember.symm
      subst last
      exact hNext

/-- One successful generated run transition carries all local format and
    accounting facts needed by the station loop. -/
theorem decode_run_format
    (bytes : Slice Std.U8) (pos : Std.Usize) (station : Std.U32)
    (minStart : Option Std.U64) (dotBudget : Std.U64)
    (hPos : pos.val ≤ bytes.length)
    (hBound : ∀ bound, minStart = some bound → 1 ≤ bound.val) :
    decode_run bytes pos station minStart dotBudget ⦃ result =>
      match result with
      | .Advanced newPos newBudget newMinStart start len =>
          newPos.val ≤ bytes.length ∧ newPos.val = pos.val + 16 ∧
            (wireRun start len).Valid Std.U64.max ∧
            (∃ bound, minStart = some bound ∧ bound.val ≤ start.val) ∧
            newBudget.val + len.val = dotBudget.val ∧
            SuccessorBound start len newMinStart
      | .Refused _ => True ⦄ := by
  unfold decode_run
  step* +splitIte +splitMatch <;>
    simp only [run_len_eq, wireRun, WireRun.Valid, SuccessorBound,
      core.num.U64.MAX, Std.U64.rMax, Std.U64.max, Std.U64.numBits] at * <;>
    simp_all <;> scalar_tac

/-- Successful station-loop states are canonical suffixes of the input vector. -/
def StationLoopState
    (bytes : Slice Std.U8) (station : Std.U32) (floor : Std.U64)
    (runCount : Std.U32) (base : List FlatRun) (budget : Std.U64)
    (startPos : Std.Usize) (runs : alloc.vec.Vec FlatRun) (pos : Std.Usize)
    (remaining : Std.U64) (minStart : Option Std.U64) (r : Std.U32)
    (refusal : Option PureDecodeError) : Prop :=
  ∃ block,
    runs.val = base ++ block ∧
      CanonicalBlock station floor block ∧
      startPos.val ≤ pos.val ∧
      pos.val ≤ bytes.length ∧
      runs.length < pos.val ∧
      r.val ≤ runCount.val ∧
      remaining.val + blockCost block = budget.val ∧
      (refusal.isNone = true →
        BlockBound floor block minStart ∧
          (∀ bound, minStart = some bound → 1 ≤ bound.val) ∧
          block.length = r.val)

/-- A successful generated station loop returns exactly `runCount` canonical
    records and conserves the dot budget. -/
theorem decode_station_runs_loop_format
    (bytes : Slice Std.U8) (station runCount : Std.U32)
    (runs : alloc.vec.Vec FlatRun) (pos : Std.Usize)
    (floor dotBudget : Std.U64) (minStart : Option Std.U64)
    (hPos : pos.val ≤ bytes.length) (hRuns : runs.length < pos.val)
    (hInitial : InitialBound floor minStart) :
    decode_station_runs_loop bytes station runCount runs pos dotBudget
      minStart 0#u32 none ⦃ newRuns newPos newBudget refusal =>
        match refusal with
        | none =>
            ∃ block,
              newRuns.val = runs.val ++ block ∧
                CanonicalBlock station floor block ∧
                pos.val ≤ newPos.val ∧
                newPos.val ≤ bytes.length ∧
                newRuns.length < newPos.val ∧
                block.length = runCount.val ∧
                newBudget.val + blockCost block = dotBudget.val
        | some _ => True ⦄ := by
  unfold decode_station_runs_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, _, next, _) => runCount.val - next.val)
    (inv := fun (nextRuns, nextPos, nextBudget, nextMin, next, nextRefusal) =>
      StationLoopState bytes station floor runCount runs.val dotBudget
        pos nextRuns nextPos nextBudget nextMin next nextRefusal)
    (post := fun (nextRuns, nextPos, nextBudget, nextRefusal) =>
      match nextRefusal with
      | none =>
          ∃ block,
            nextRuns.val = runs.val ++ block ∧
              CanonicalBlock station floor block ∧
              pos.val ≤ nextPos.val ∧
              nextPos.val ≤ bytes.length ∧
              nextRuns.length < nextPos.val ∧
              block.length = runCount.val ∧
              nextBudget.val + blockCost block = dotBudget.val
      | some _ => True)
    (body := fun (nextRuns, nextPos, nextBudget, nextMin, next, nextRefusal) =>
      decode_station_runs_loop.body bytes station runCount nextRuns nextPos
        nextBudget nextMin next nextRefusal)
    (x := (runs, pos, dotBudget, minStart, 0#u32, none))
  · intro state hInv
    rcases state with
      ⟨nextRuns, nextPos, nextBudget, nextMin, next, nextRefusal⟩
    simp only at hInv
    unfold decode_station_runs_loop.body
    simp only
    split
    · split
      · rcases hInv with
          ⟨block, hValue, hCanonical, hMonotone, hNextPos, hCapacity,
            hCount, hBudget, hActive⟩
        have active := hActive (by simp_all)
        step with decode_run_format
        cases rs with
        | Advanced newPos newBudget newMin start len =>
          simp only at rs_post ⊢
          step
          step
          rcases rs_post.2.2.2.1 with ⟨bound, hBound, hStart⟩
          rw [hBound] at active
          have extended := CanonicalBlock.concat_of_bound hCanonical active.1
            start len rs_post.2.2.1 hStart rs_post.2.2.2.2.2
          apply And.intro
          · unfold StationLoopState
            refine ⟨block ++ [(station, start, len)], ?_, extended.1,
              by omega, rs_post.1, ?_, ?_, ?_, ?_⟩
            · rw [pos1, hValue, List.append_assoc]
            · change runs1.val.length < newPos.val
              rw [pos1, List.length_append, List.length_singleton]
              change nextRuns.val.length < nextPos.val at hCapacity
              omega
            · scalar_tac
            · simp only [blockCost_append, blockCost_singleton]
              omega
            · intro _
              refine ⟨extended.2, ?_, ?_⟩
              · intro nextBound hNextBound
                rw [hNextBound] at rs_post
                exact successorBound_positive start len nextBound
                  rs_post.2.2.2.2.2
              · simp only [List.length_append, List.length_singleton]
                scalar_tac
          · scalar_tac
        | Refused error =>
          simp only at rs_post ⊢
          step
          apply And.intro
          · unfold StationLoopState
            refine ⟨block, hValue, hCanonical, hMonotone, hNextPos,
              hCapacity, by scalar_tac, hBudget, by simp⟩
          · scalar_tac
      · cases nextRefusal <;> simp_all [StationLoopState]
    · cases nextRefusal with
      | some => simp
      | none =>
          rename_i hDone
          rcases hInv with
            ⟨block, hValue, hCanonical, hMonotone, hNextPos, hCapacity,
              hCount, hBudget, hActive⟩
          refine ⟨block, hValue, hCanonical, hMonotone, hNextPos,
            hCapacity, ?_, hBudget⟩
          have active := hActive (by simp)
          have hDone' : runCount.val ≤ next.val := by scalar_tac
          calc
            block.length = next.val := active.2.2
            _ = runCount.val := Nat.le_antisymm hCount hDone'
  · unfold StationLoopState
    refine ⟨[], by simp, ?_, Nat.le_refl _, hPos, hRuns, by scalar_tac,
      by simp [blockCost], ?_⟩
    · simp [CanonicalBlock]
    · intro _
      refine ⟨?_, ?_, by simp⟩
      · exact ⟨fun _ => hInitial, by simp⟩
      intro bound hBound
      subst minStart
      exact initialBound_positive floor bound hInitial

/-- Project the loop's acceptance-only invariant through the generated
    refusal wrapper. -/
theorem station_finish_format
    (bytes : Slice Std.U8) (station : Std.U32) (floor : Std.U64)
    (runCount : Std.U32) (base : alloc.vec.Vec FlatRun)
    (dotBudget : Std.U64) (startPos : Std.Usize)
    (newRuns : alloc.vec.Vec FlatRun)
    (newPos : Std.Usize) (newBudget : Std.U64)
    (refusal : Option PureDecodeError)
    (state :
      match refusal with
      | none =>
          ∃ block,
            newRuns.val = base.val ++ block ∧
              CanonicalBlock station floor block ∧
              startPos.val ≤ newPos.val ∧
              newPos.val ≤ bytes.length ∧
              newRuns.length < newPos.val ∧
              block.length = runCount.val ∧
              newBudget.val + blockCost block = dotBudget.val
      | some _ => True) :
    (match refusal with
      | none => ok (RunBlock.Advanced newPos newBudget, newRuns)
      | some error => ok (RunBlock.Refused error, newRuns)) ⦃
        blockResult outputRuns =>
          match blockResult with
          | .Advanced outputPos outputBudget =>
              ∃ block,
                outputRuns.val = base.val ++ block ∧
                  CanonicalBlock station floor block ∧
                  startPos.val ≤ outputPos.val ∧
                  outputPos.val ≤ bytes.length ∧
                  outputRuns.length < outputPos.val ∧
                  block.length = runCount.val ∧
                  outputBudget.val + blockCost block = dotBudget.val
          | .Refused _ => True ⦄ := by
  cases refusal <;> simp_all [WP.spec, WP.theta, WP.wp_return, WP.uncurry']

/-- The generated station decoder exposes the canonical suffix only on
    acceptance. -/
theorem decode_station_runs_format
    (bytes : Slice Std.U8) (pos : Std.Usize) (station : Std.U32)
    (floor : Std.U64) (runCount : Std.U32) (dotBudget : Std.U64)
    (runs : alloc.vec.Vec FlatRun)
    (hPos : pos.val ≤ bytes.length) (hRuns : runs.length < pos.val) :
    decode_station_runs bytes pos station floor runCount dotBudget runs ⦃
      blockResult newRuns =>
        match blockResult with
        | .Advanced newPos newBudget =>
            ∃ block,
              newRuns.val = runs.val ++ block ∧
                CanonicalBlock station floor block ∧
                pos.val ≤ newPos.val ∧
                newPos.val ≤ bytes.length ∧
                newRuns.length < newPos.val ∧
                block.length = runCount.val ∧
                newBudget.val + blockCost block = dotBudget.val
        | .Refused _ => True ⦄ := by
  unfold decode_station_runs
  step by simp [core.num.U64.MAX, Std.U64.rMax]
  split
  · have initial : InitialBound floor none := by
      left
      constructor
      · simp [Std.U64.rMax, Std.U64.max, Std.U64.numBits] at *
        scalar_tac
      · rfl
    step with decode_station_runs_loop_format (floor := floor)
    apply station_finish_format
    assumption
  · step by
      simp [Std.U64.rMax, Std.U64.max, Std.U64.numBits] at *
      scalar_tac
    have initial : InitialBound floor (some min_start) := by
      right
      refine ⟨by scalar_tac, min_start, rfl, ?_⟩
      scalar_tac
    step with decode_station_runs_loop_format (floor := floor)
    apply station_finish_format
    assumption

end pure

/-! The local format theorem reaches no generated external. -/

/-- info: 'pure.checkedRun_toWire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.checkedRun_toWire

/-- info: 'pure.blockCost_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.blockCost_append

/-- info: 'pure.blockCost_singleton' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.blockCost_singleton

/-- info: 'pure.successorBound_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.successorBound_positive

/-- info: 'pure.initialBound_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.initialBound_positive

/-- info: 'pure.station_finish_format' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.station_finish_format

/-- info: 'pure.separated_of_successorBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.separated_of_successorBound

/-- info: 'pure.flatSeparated_of_successorBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.flatSeparated_of_successorBound

/-- info: 'pure.CanonicalBlock.concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalBlock.concat

/-- info: 'pure.CanonicalBlock.concat_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.CanonicalBlock.concat_of_bound

/-- info: 'pure.decode_run_format' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_run_format

/-- info: 'pure.decode_station_runs_loop_format' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_station_runs_loop_format

/-- info: 'pure.decode_station_runs_format' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_station_runs_format

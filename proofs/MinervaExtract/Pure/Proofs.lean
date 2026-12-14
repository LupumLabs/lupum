/- Totality of the generated pure have-set decoder. -/
import Pure.Funs

open Aeneas Aeneas.Std Result

namespace pure

/-- Aeneas's Rust spelling of the word ceiling has the scalar ceiling value. -/
@[simp]
theorem core_u64_max_val : core.num.U64.MAX.val = Std.U64.max := by
  simp [core.num.U64.MAX, Std.U64.rMax, Std.U64.max, Std.U64.numBits]

@[simp] theorem wire_header_len_eq : HAVE_SET_WIRE_HEADER_LEN = 5#usize := by
  unfold HAVE_SET_WIRE_HEADER_LEN
  rfl

@[simp] theorem station_header_len_eq :
    HAVE_SET_WIRE_STATION_HEADER_LEN = 16#usize := by
  unfold HAVE_SET_WIRE_STATION_HEADER_LEN
  rfl

@[simp] theorem run_len_eq : HAVE_SET_WIRE_RUN_LEN = 16#usize := by
  unfold HAVE_SET_WIRE_RUN_LEN
  rfl

/-- Big-endian word assembly is total inside its fixed-width slice. -/
@[step]
theorem be_u32_total (bytes : Slice Std.U8) (offset : Std.Usize)
    (h : offset.val + 4 ≤ bytes.length) :
    be_u32 bytes offset ⦃ value => value.val ≤ Std.U32.max ⦄ := by
  unfold be_u32
  step*

/-- Eight-byte assembly is total inside its fixed-width slice. -/
@[step]
theorem be_u64_total (bytes : Slice Std.U8) (offset : Std.Usize)
    (h : offset.val + 8 ≤ bytes.length) :
    be_u64 bytes offset ⦃ value => value.val ≤ Std.U64.max ⦄ := by
  unfold be_u64
  step*

/-- Saturating expected-length reporting is total. -/
@[step]
theorem expected_at_total (pos need : Std.Usize) :
    expected_at pos need ⦃ _ => True ⦄ := by
  unfold expected_at
  step*

/-- A successful run transition preserves the input cursor bound. -/
@[local step]
theorem decode_run_total
    (bytes : Slice Std.U8) (pos : Std.Usize) (station : Std.U32)
    (minStart : Option Std.U64) (dotBudget : Std.U64)
    (hPos : pos.val ≤ bytes.length) :
    decode_run bytes pos station minStart dotBudget ⦃ result =>
      match result with
      | .Advanced newPos _ _ _ _ =>
          newPos.val ≤ bytes.length ∧ newPos.val = pos.val + 16
      | .Refused _ => True ⦄ := by
  unfold decode_run
  step* <;>
    simp only [run_len_eq, core_u64_max_val, Std.U64.rMax, Std.U64.max,
      Std.U64.numBits] at * <;>
    scalar_tac

/-- The run loop terminates by its encoded counter and preserves its cursor. -/
@[local step]
theorem decode_station_runs_loop_total
    (bytes : Slice Std.U8) (station runCount : Std.U32)
    (runs : alloc.vec.Vec (Std.U32 × Std.U64 × Std.U64))
    (pos : Std.Usize) (dotBudget : Std.U64)
    (minStart : Option Std.U64) (r : Std.U32)
    (refusal : Option PureDecodeError)
    (hPos : pos.val ≤ bytes.length) (hCount : r.val ≤ runCount.val)
    (hRuns : runs.length < pos.val) :
    decode_station_runs_loop bytes station runCount runs pos dotBudget
      minStart r refusal ⦃ newRuns newPos _newBudget _newRefusal =>
        pos.val ≤ newPos.val ∧ newPos.val ≤ bytes.length ∧
          newRuns.length < newPos.val ⦄ := by
  unfold decode_station_runs_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, _, next, _) => runCount.val - next.val)
    (inv := fun (nextRuns, nextPos, _, _, next, _) =>
      pos.val ≤ nextPos.val ∧ nextPos.val ≤ bytes.length ∧
        next.val ≤ runCount.val ∧
        nextRuns.length < nextPos.val)
    (post := fun (nextRuns, nextPos, _, _) =>
      pos.val ≤ nextPos.val ∧ nextPos.val ≤ bytes.length ∧
        nextRuns.length < nextPos.val)
    (body := fun (nextRuns, nextPos, nextBudget, nextMin, next, nextRefusal) =>
      decode_station_runs_loop.body bytes station runCount nextRuns nextPos
        nextBudget nextMin next nextRefusal)
    (x := (runs, pos, dotBudget, minStart, r, refusal))
  · intro state hInv
    rcases state with ⟨nextRuns, nextPos, nextBudget, nextMin, next, nextRefusal⟩
    simp only at hInv
    unfold decode_station_runs_loop.body
    step* +splitIte +splitMatch
    all_goals
      cases rs <;> simp only at rs_post ⊢
      · step* +splitIte +splitMatch; scalar_tac
      · step* +splitIte +splitMatch
  · exact ⟨Nat.le_refl _, hPos, hCount, hRuns⟩

/-- The final refusal projection preserves the run-loop bounds. -/
theorem station_finish_total
    (bytes : Slice Std.U8)
    (runs : alloc.vec.Vec (Std.U32 × Std.U64 × Std.U64))
    (startPos pos : Std.Usize) (budget : Std.U64)
    (refusal : Option PureDecodeError) (hStart : startPos.val ≤ pos.val)
    (hPos : pos.val ≤ bytes.length)
    (hRuns : runs.length < pos.val) :
    (match refusal with
      | none => ok (RunBlock.Advanced pos budget, runs)
      | some error => ok (RunBlock.Refused error, runs)) ⦃ rb newRuns =>
        match rb with
        | RunBlock.Advanced newPos _ =>
            startPos.val ≤ newPos.val ∧ newPos.val ≤ bytes.length ∧
              newRuns.length < newPos.val
        | RunBlock.Refused _ => True ⦄ := by
  exact match refusal with
    | none => by
        simp [WP.spec, WP.theta, WP.wp_return, WP.uncurry', hStart, hPos,
          hRuns]
    | some _ => by simp [WP.spec, WP.theta, WP.wp_return, WP.uncurry']

/-- A station block either refuses or returns an in-bounds cursor. -/
@[local step]
theorem decode_station_runs_total
    (bytes : Slice Std.U8) (pos : Std.Usize) (station : Std.U32)
    (floor : Std.U64) (runCount : Std.U32) (dotBudget : Std.U64)
    (runs : alloc.vec.Vec (Std.U32 × Std.U64 × Std.U64))
    (hPos : pos.val ≤ bytes.length) (hRuns : runs.length < pos.val) :
    decode_station_runs bytes pos station floor runCount dotBudget runs ⦃ rb _newRuns =>
      match rb with
      | .Advanced newPos _ =>
          pos.val ≤ newPos.val ∧ newPos.val ≤ bytes.length ∧
            _newRuns.length < newPos.val
      | .Refused _ => True ⦄ := by
  unfold decode_station_runs
  step by simp [core.num.U64.MAX, Std.U64.rMax]
  split
  · step with decode_station_runs_loop_total
    apply station_finish_total
    assumption
    assumption
    assumption
  · step by
      simp [Std.U64.rMax, Std.U64.max, Std.U64.numBits] at *
      scalar_tac
    step with decode_station_runs_loop_total
    apply station_finish_total
    assumption
    assumption
    assumption

/-- The station loop terminates by its encoded counter and preserves its
    cursor independently of whether the frame is accepted. -/
@[local step]
theorem decode_prefix_with_budget_loop_total
    (bytes : Slice Std.U8) (stationCount : Std.U32) (pos : Std.Usize)
    (stations : alloc.vec.Vec (Std.U32 × Std.U64))
    (runs : alloc.vec.Vec (Std.U32 × Std.U64 × Std.U64))
    (previousStation : Option Std.U32) (dotBudget : Std.U64)
    (s : Std.U32) (refusal : Option PureDecodeError)
    (hPos : pos.val ≤ bytes.length) (hCount : s.val ≤ stationCount.val)
    (hStations : stations.length < pos.val) (hRuns : runs.length < pos.val) :
    decode_prefix_with_budget_loop bytes stationCount pos stations runs
      previousStation dotBudget s refusal ⦃ newPos _newStations _newRuns _newRefusal =>
        newPos.val ≤ bytes.length ⦄ := by
  unfold decode_prefix_with_budget_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, _, _, next, _) => stationCount.val - next.val)
    (inv := fun (nextPos, nextStations, nextRuns, _, _, next, nextRefusal) =>
      nextPos.val ≤ bytes.length ∧ next.val ≤ stationCount.val ∧
        (nextRefusal.isNone = true →
          nextStations.length < nextPos.val ∧ nextRuns.length < nextPos.val))
    (post := fun (nextPos, _, _, _) => nextPos.val ≤ bytes.length)
    (body := fun
      (nextPos, nextStations, nextRuns, nextPrevious, nextBudget, next,
        nextRefusal) =>
      decode_prefix_with_budget_loop.body bytes stationCount nextPos
        nextStations nextRuns nextPrevious nextBudget next nextRefusal)
    (x := (pos, stations, runs, previousStation, dotBudget, s, refusal))
  · intro state hInv
    rcases state with
      ⟨nextPos, nextStations, nextRuns, nextPrevious, nextBudget, next,
        nextRefusal⟩
    simp only at hInv
    unfold decode_prefix_with_budget_loop.body
    simp only
    split
    · split
      · have hActive := hInv.2.2 (by simp_all)
        step
        split
        · step with expected_at_total
          step* +splitIte +splitMatch
        · rename_i hShort
          rw [Slice.len_val] at i1_post1
          rw [station_header_len_eq] at hShort
          have hRoom : 16 ≤ i1.val := by scalar_tac
          have h4 : nextPos.val + 4 ≤ bytes.length := by omega
          have h12 : nextPos.val + 12 ≤ bytes.length := by omega
          have h16 : nextPos.val + 16 ≤ bytes.length := by omega
          have hBytesMax : bytes.length ≤ Std.Usize.max := bytes.property
          have hAdd16Max :
              nextPos.val + HAVE_SET_WIRE_STATION_HEADER_LEN.val ≤
                Std.Usize.max := by
            rw [station_header_len_eq]
            simpa using h16.trans hBytesMax
          step with be_u32_total
          step
          step with be_u64_total
          step
          step with be_u32_total
          step
          rename_i hNext hNone posAfter4 hAfter4 floor hFloorBound
            posAfter12 hAfter12 runCount hRunCountBound
          rw [station_header_len_eq] at x_post
          have hCursor : x.val ≤ bytes.length := by scalar_tac
          have hStationCapacity : nextStations.length < Std.Usize.max := by
            scalar_tac
          have hRunsCapacity : nextRuns.length < x.val := by scalar_tac
          cases hPrevious : nextPrevious with
          | none =>
            by_cases hFloor : floor = 0#u64
            · simp only [if_pos hFloor]
              by_cases hRunCount : runCount = 0#u32
              · simp only [if_pos hRunCount]
                step* +splitMatch
              · simp only [if_neg hRunCount]
                step
                step with decode_station_runs_total
                  (hPos := hCursor) (hRuns := hRunsCapacity)
                rcases x with ⟨rb, decodedRuns⟩
                cases rb <;> simp only at x_post ⊢ <;>
                  step* +splitMatch <;> simp_all <;> scalar_tac
            · simp only [if_neg hFloor]
              step
              step with decode_station_runs_total
                (hPos := hCursor) (hRuns := hRunsCapacity)
              rcases x with ⟨rb, decodedRuns⟩
              cases rb <;> simp only at x_post ⊢ <;>
                step* +splitMatch <;> simp_all <;> scalar_tac
          | some previous =>
            by_cases hOrder : pos1 ≤ previous
            · simp only [if_pos hOrder]
              step* +splitMatch
            · simp only [if_neg hOrder]
              by_cases hFloor : floor = 0#u64
              · simp only [if_pos hFloor]
                by_cases hRunCount : runCount = 0#u32
                · simp only [if_pos hRunCount]
                  step* +splitMatch
                · simp only [if_neg hRunCount]
                  step
                  step with decode_station_runs_total
                    (hPos := hCursor) (hRuns := hRunsCapacity)
                  rcases x with ⟨rb, decodedRuns⟩
                  cases rb <;> simp only at x_post ⊢ <;>
                    step* +splitMatch <;> simp_all <;> scalar_tac
              · simp only [if_neg hFloor]
                step
                step with decode_station_runs_total
                  (hPos := hCursor) (hRuns := hRunsCapacity)
                rcases x with ⟨rb, decodedRuns⟩
                cases rb <;> simp only at x_post ⊢ <;>
                  step* +splitMatch <;> simp_all <;> scalar_tac
      · change nextPos.val ≤ bytes.length
        exact hInv.1
    · change nextPos.val ≤ bytes.length
      exact hInv.1
  · simp only
    exact ⟨hPos, hCount, fun _ => ⟨hStations, hRuns⟩⟩

/-- The translated decoder returns through Aeneas's success effect on every
    byte slice and semantic budget. Its inner result retains wire refusal. -/
theorem decode_prefix_with_budget_total
    (bytes : Slice Std.U8) (dotBudget : Std.U64) :
    decode_prefix_with_budget bytes dotBudget ⦃ _ => True ⦄ := by
  unfold decode_prefix_with_budget
  simp only
  split
  · simp
  · rename_i hLength
    rw [wire_header_len_eq] at hLength
    step
    split
    · simp
    · step with be_u32_total
      step with decode_prefix_with_budget_loop_total by
        simp only [wire_header_len_eq]
        scalar_tac
      exact match refusal with
        | none => by simp
        | some _ => by simp

end pure

/-! ## Axiom footprint

These guards cover every theorem in this file. They reject admissions and
any dependency on the quarantined generated externals. -/

/-- info: 'pure.core_u64_max_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.core_u64_max_val

/-- info: 'pure.wire_header_len_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.wire_header_len_eq

/-- info: 'pure.station_header_len_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.station_header_len_eq

/-- info: 'pure.run_len_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.run_len_eq

/-- info: 'pure.be_u32_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.be_u32_total

/-- info: 'pure.be_u64_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.be_u64_total

/-- info: 'pure.expected_at_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.expected_at_total

/-- info: 'pure.decode_run_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_run_total

/-- info: 'pure.decode_station_runs_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_station_runs_loop_total

/-- info: 'pure.station_finish_total' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.station_finish_total

/-- info: 'pure.decode_station_runs_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_station_runs_total

/-- info: 'pure.decode_prefix_with_budget_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_prefix_with_budget_loop_total

/-- info: 'pure.decode_prefix_with_budget_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_prefix_with_budget_total

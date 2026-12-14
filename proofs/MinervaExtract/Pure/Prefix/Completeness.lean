/- Reverse acceptance for bounded canonical have-set frames. -/
import Pure.Prefix.Codec

open Aeneas Aeneas.Std Result
open MinervaExtract.CanonicalRows

namespace pure

/-- One canonical run spelling is accepted when its local ordering,
    endpoint, and allowance obligations hold. -/
theorem decode_run_complete
    (bytes : Slice Std.U8) (pos : Std.Usize) (station : Std.U32)
    (afterStart : Std.Usize) (bound start len dotBudget : Std.U64)
    (room : pos.val + 16 ≤ bytes.length)
    (afterStartEq : afterStart.val = pos.val + 8)
    (startBytes : core.num.U64.to_be_bytes start =
      u64BytesAt bytes pos)
    (lenBytes : core.num.U64.to_be_bytes len =
      u64BytesAt bytes afterStart)
    (ordered : bound.val ≤ start.val)
    (valid : (wireRun start len).Valid Std.U64.max)
    (affordable : len.val ≤ dotBudget.val) :
    decode_run bytes pos station (some bound) dotBudget ⦃ result =>
      ∃ newPos newBudget newMin,
        result = .Advanced newPos newBudget newMin start len ∧
          newPos.val = pos.val + 16 ∧
          newBudget.val + len.val = dotBudget.val ∧
          SuccessorBound start len newMin ⦄ := by
  unfold decode_run
  step
  split
  · simp only [run_len_eq] at *
    scalar_tac
  · rename_i enough
    have roomStart : pos.val + 8 ≤ bytes.length := by omega
    step with (be_u64_of_bytes bytes pos start roomStart startBytes)
    rw [start_post]
    step
    have generatedAfterStart : i2.val = pos.val + 8 := by scalar_tac
    have i2Eq : i2 = afterStart := by
      apply UScalar.eq_of_val_eq
      omega
    subst i2
    have roomLen : afterStart.val + 8 ≤ bytes.length := by omega
    step with (be_u64_of_bytes bytes afterStart len roomLen lenBytes)
    rw [len_post]
    step* +splitIte +splitMatch <;>
      simp only [wireRun, WireRun.Valid, SuccessorBound, core.num.U64.MAX,
        Std.U64.rMax, Std.U64.max, Std.U64.numBits,
        UScalarTy.numBits] at * <;>
      simp_all <;> try scalar_tac

/-- A canonical run at the decoder cursor supplies its own word windows. -/
theorem decode_run_spelling_complete
    (bytes : Slice Std.U8) (pos : Std.Usize)
    (station : Std.U32) (bound start len dotBudget : Std.U64)
    (suffix : List Std.U8)
    (room : pos.val + 16 ≤ bytes.length)
    (remaining : bytes.val.drop pos.val =
      encodedRunBytes (station, start, len) ++ suffix)
    (ordered : bound.val ≤ start.val)
    (valid : (wireRun start len).Valid Std.U64.max)
    (affordable : len.val ≤ dotBudget.val) :
    decode_run bytes pos station (some bound) dotBudget ⦃ result =>
      ∃ newPos newBudget newMin,
        result = .Advanced newPos newBudget newMin start len ∧
          newPos.val = pos.val + 16 ∧
          newBudget.val + len.val = dotBudget.val ∧
          SuccessorBound start len newMin ⦄ := by
  let afterStart : Std.Usize := UScalar.ofNatCore (pos.val + 8) (by
    scalar_tac)
  have afterStartEq : afterStart.val = pos.val + 8 := by
    simp [afterStart]
  have startBytes : core.num.U64.to_be_bytes start =
      u64BytesAt bytes pos := by
    apply u64BytesAt_of_drop bytes pos start
      ((core.num.U64.to_be_bytes len).val ++ suffix) (by omega)
    simpa [encodedRunBytes, List.append_assoc] using remaining
  have lenRemaining : bytes.val.drop afterStart.val =
      (core.num.U64.to_be_bytes len).val ++ suffix := by
    calc
      bytes.val.drop afterStart.val =
          (bytes.val.drop pos.val).drop 8 := by
        rw [List.drop_drop]
        congr
      _ = (core.num.U64.to_be_bytes len).val ++ suffix := by
        rw [remaining]
        simp [encodedRunBytes]
  have lenBytes : core.num.U64.to_be_bytes len =
      u64BytesAt bytes afterStart :=
    u64BytesAt_of_drop bytes afterStart len suffix (by omega) lenRemaining
  exact decode_run_complete bytes pos station afterStart bound start len
    dotBudget room afterStartEq startBytes lenBytes ordered valid affordable

/-- The current decoder bound admits the first remaining canonical run. -/
private def HeadBound (runs : List FlatRun) (next : Option Std.U64) : Prop :=
  ∀ run ∈ runs.head?,
    ∃ bound, next = some bound ∧ bound.val ≤ run.2.1.val

private theorem headBound_of_initial
    {station : Std.U32} {floor : Std.U64} {runs : List FlatRun}
    {next : Option Std.U64}
    (canonical : CanonicalBlock station floor runs)
    (initial : InitialBound floor next) : HeadBound runs next := by
  intro run hRun
  cases runs with
  | nil => simp at hRun
  | cons first rest =>
      have runExact : run = first := by simpa using hRun.symm
      subst run
      have firstBound : floor.val + 2 ≤ first.2.1.val := by
        exact canonical.2.1 first (by simp)
      rcases initial with ⟨floorHigh, rfl⟩ | ⟨_, bound, rfl, boundExact⟩
      · have firstWithin := first.2.1.hBounds
        simp [Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
          at floorHigh firstWithin
        omega
      · exact ⟨bound, rfl, by omega⟩

private theorem headBound_of_successor
    {run : FlatRun} {rest : List FlatRun} {next : Option Std.U64}
    (successor : SuccessorBound run.2.1 run.2.2 next)
    (chain : (run :: rest).IsChain FlatRun.Separated) :
    HeadBound rest next := by
  intro following hFollowing
  cases rest with
  | nil => simp at hFollowing
  | cons first tail =>
      have followingExact : following = first := by simpa using hFollowing.symm
      subst following
      have separated : run.Separated first := by
        exact (List.isChain_cons_cons.mp chain).1
      simp only [SuccessorBound] at successor
      rcases successor with ⟨lastHigh, rfl⟩ |
          ⟨_, bound, rfl, boundExact⟩
      · have firstWithin := first.2.1.hBounds
        simp [FlatRun.Separated, Std.U64.max, Std.U64.numBits,
          UScalarTy.numBits] at lastHigh separated firstWithin
        omega
      · exact ⟨bound, rfl, by
          unfold FlatRun.Separated at separated
          omega⟩

/-- Exact state for accepting a prescribed canonical run suffix. -/
private def CompleteStationState
    (bytes : Slice Std.U8) (station : Std.U32) (floor : Std.U64)
    (target : List FlatRun) (suffix : List Std.U8)
    (base : List FlatRun) (startPos : Std.Usize) (budget : Std.U64)
    (runs : alloc.vec.Vec FlatRun) (pos : Std.Usize)
    (remaining : Std.U64) (minStart : Option Std.U64) (r : Std.U32)
    (refusal : Option PureDecodeError) : Prop :=
  ∃ consumed pending,
    target = consumed ++ pending ∧
      runs.val = base ++ consumed ∧
      pos.val = startPos.val + 16 * consumed.length ∧
      pos.val ≤ bytes.length ∧
      runs.length < pos.val ∧
      r.val = consumed.length ∧
      remaining.val + blockCost consumed = budget.val ∧
      bytes.val.drop pos.val = encodedRuns pending ++ suffix ∧
      CanonicalBlock station floor consumed ∧
      BlockBound floor consumed minStart ∧
      (∀ run ∈ pending, run.ValidFor station) ∧
      pending.IsChain FlatRun.Separated ∧
      HeadBound pending minStart ∧
      refusal = none

/-- The generated counted loop accepts an exact canonical run block before
    an arbitrary suffix. -/
theorem decode_station_runs_loop_complete
    (bytes : Slice Std.U8) (station runCount : Std.U32)
    (runs : alloc.vec.Vec FlatRun) (pos : Std.Usize)
    (floor dotBudget : Std.U64) (minStart : Option Std.U64)
    (target : List FlatRun) (suffix : List Std.U8)
    (hPos : pos.val ≤ bytes.length) (hRuns : runs.length < pos.val)
    (hCount : target.length = runCount.val)
    (canonical : CanonicalBlock station floor target)
    (initial : InitialBound floor minStart)
    (remaining : bytes.val.drop pos.val = encodedRuns target ++ suffix)
    (affordable : blockCost target ≤ dotBudget.val) :
    decode_station_runs_loop bytes station runCount runs pos dotBudget
      minStart 0#u32 none ⦃ newRuns newPos newBudget refusal =>
        ∃ finalBound,
          newRuns.val = runs.val ++ target ∧
            newPos.val = pos.val + 16 * target.length ∧
            newPos.val ≤ bytes.length ∧
            newRuns.length < newPos.val ∧
            newBudget.val + blockCost target = dotBudget.val ∧
            bytes.val.drop newPos.val = suffix ∧
            BlockBound floor target finalBound ∧
            refusal = none ⦄ := by
  unfold decode_station_runs_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, _, next, _) => runCount.val - next.val)
    (inv := fun (nextRuns, nextPos, nextBudget, nextMin, next, nextRefusal) =>
      CompleteStationState bytes station floor target suffix runs.val pos
        dotBudget nextRuns nextPos nextBudget nextMin next nextRefusal)
    (post := fun (nextRuns, nextPos, nextBudget, nextRefusal) =>
      ∃ finalBound,
        nextRuns.val = runs.val ++ target ∧
          nextPos.val = pos.val + 16 * target.length ∧
          nextPos.val ≤ bytes.length ∧
          nextRuns.length < nextPos.val ∧
          nextBudget.val + blockCost target = dotBudget.val ∧
          bytes.val.drop nextPos.val = suffix ∧
          BlockBound floor target finalBound ∧
          nextRefusal = none)
    (body := fun (nextRuns, nextPos, nextBudget, nextMin, next, nextRefusal) =>
      decode_station_runs_loop.body bytes station runCount nextRuns nextPos
        nextBudget nextMin next nextRefusal)
    (x := (runs, pos, dotBudget, minStart, 0#u32, none))
  · intro state invariant
    rcases state with
      ⟨nextRuns, nextPos, nextBudget, nextMin, next, nextRefusal⟩
    rcases invariant with
      ⟨consumed, pending, targetSplit, runsExact, posExact, nextPosWithin,
        nextRunsWithin, nextExact, budgetExact, bytesExact,
        consumedCanonical, boundState, pendingValid, pendingChain,
        headBound, refusalExact⟩
    unfold decode_station_runs_loop.body
    simp only
    split
    · split
      · cases pending with
        | nil =>
            simp only [List.append_nil] at targetSplit
            have targetLength : target.length = consumed.length := by
              rw [targetSplit]
            scalar_tac
        | cons run rest =>
            rcases run with ⟨runStation, start, len⟩
            have runValid := pendingValid (runStation, start, len) (by simp)
            have stationExact : runStation = station := runValid.1
            subst runStation
            rcases headBound (station, start, len) (by simp) with
              ⟨bound, minExact, startBound⟩
            subst nextMin
            have runRemaining : bytes.val.drop nextPos.val =
                encodedRunBytes (station, start, len) ++
                  (encodedRuns rest ++ suffix) := by
              simpa [encodedRuns, List.append_assoc] using bytesExact
            have room : nextPos.val + 16 ≤ bytes.length := by
              simp only [Slice.length] at nextPosWithin ⊢
              have lengths := congrArg List.length runRemaining
              simp [encodedRunBytes] at lengths
              omega
            have targetCost : blockCost target =
                blockCost consumed + len.val + blockCost rest := by
              rw [targetSplit, blockCost_append]
              simp only [blockCost, List.map_cons, List.sum_cons]
              omega
            have runAffordable : len.val ≤ nextBudget.val := by
              omega
            step with (decode_run_spelling_complete bytes nextPos station
              bound start len nextBudget (encodedRuns rest ++ suffix) room
              runRemaining startBound runValid.2 runAffordable)
            rename_i newBudget newMin result
            rw [rs_post1]
            simp only
            step
            step
            have extended := CanonicalBlock.concat_of_bound
              consumedCanonical boundState start len runValid.2 startBound
                rs_post4
            apply And.intro
            · unfold CompleteStationState
              refine ⟨consumed ++ [(station, start, len)], rest, ?_, ?_,
                ?_, ?_, ?_, ?_, ?_, ?_, extended.1, extended.2,
                ?_, ?_, ?_, refusalExact⟩
              · simpa only [List.append_assoc, List.singleton_append]
                  using targetSplit
              · rw [pos1, runsExact, List.append_assoc]
              · simp only [List.length_append, List.length_singleton]
                omega
              · omega
              · change runs1.val.length < rs.val
                rw [pos1, List.length_append, List.length_singleton]
                change nextRuns.val.length < nextPos.val at nextRunsWithin
                omega
              · simp only [List.length_append, List.length_singleton]
                scalar_tac
              · simp only [blockCost_append, blockCost_singleton]
                omega
              · calc
                  bytes.val.drop rs.val =
                      (bytes.val.drop nextPos.val).drop 16 := by
                    rw [List.drop_drop]
                    congr
                  _ = encodedRuns rest ++ suffix := by
                    rw [runRemaining]
                    have runBytesLength :
                        (encodedRunBytes (station, start, len)).length = 16 := by
                      have length := encodedRuns_length
                        [(station, start, len)]
                      simpa [encodedRuns] using length
                    rw [← runBytesLength, List.drop_left]
              · intro member hMember
                exact pendingValid member (by simp [hMember])
              · exact pendingChain.of_cons
              · exact headBound_of_successor rs_post4 pendingChain
            · scalar_tac
      · simp_all
    · have done : runCount.val ≤ next.val := by scalar_tac
      have pendingEmpty : pending = [] := by
        have targetLength : target.length = consumed.length + pending.length := by
          rw [targetSplit, List.length_append]
        have : pending.length = 0 := by omega
        simpa using this
      subst pending
      simp only [List.append_nil, encodedRuns, List.nil_append] at targetSplit bytesExact
      refine ⟨nextMin, ?_, ?_, nextPosWithin, nextRunsWithin, ?_,
        bytesExact, ?_, refusalExact⟩
      · simpa [targetSplit] using runsExact
      · simpa [targetSplit] using posExact
      · simpa [targetSplit] using budgetExact
      · simpa [targetSplit] using boundState
  · unfold CompleteStationState
    refine ⟨[], target, by simp, by simp, by simp, hPos, hRuns, by simp,
      ?_, remaining, ?_, ?_, canonical.1, canonical.2.2, ?_, rfl⟩
    · simp [blockCost]
    · simp [CanonicalBlock]
    · exact ⟨fun _ => initial, by simp⟩
    · exact headBound_of_initial canonical initial

private theorem station_finish_complete
    (bytes : Slice Std.U8) (floor : Std.U64)
    (target : List FlatRun) (suffix : List Std.U8)
    (base : alloc.vec.Vec FlatRun) (startPos : Std.Usize)
    (dotBudget : Std.U64) (newRuns : alloc.vec.Vec FlatRun)
    (newPos : Std.Usize) (newBudget : Std.U64)
    (refusal : Option PureDecodeError)
    (state :
      ∃ finalBound,
        newRuns.val = base.val ++ target ∧
          newPos.val = startPos.val + 16 * target.length ∧
          newPos.val ≤ bytes.length ∧
          newRuns.length < newPos.val ∧
          newBudget.val + blockCost target = dotBudget.val ∧
          bytes.val.drop newPos.val = suffix ∧
          BlockBound floor target finalBound ∧
          refusal = none) :
    (match refusal with
      | none => ok (RunBlock.Advanced newPos newBudget, newRuns)
      | some error => ok (RunBlock.Refused error, newRuns))
      ⦃ blockResult outputRuns =>
        ∃ outputPos outputBudget finalBound,
          blockResult = .Advanced outputPos outputBudget ∧
            outputRuns.val = base.val ++ target ∧
            outputPos.val = startPos.val + 16 * target.length ∧
            outputPos.val ≤ bytes.length ∧
            outputRuns.length < outputPos.val ∧
            outputBudget.val + blockCost target = dotBudget.val ∧
            bytes.val.drop outputPos.val = suffix ∧
            BlockBound floor target finalBound ⦄ := by
  rcases state with
    ⟨finalBound, runsExact, posExact, posWithin, capacity, budgetExact,
      suffixExact, boundState, refusalExact⟩
  rw [refusalExact]
  simp only [WP.spec, WP.theta, WP.wp_return, WP.uncurry']
  exact ⟨newPos, newBudget, finalBound, rfl, runsExact, posExact,
    posWithin, capacity, budgetExact, suffixExact, boundState⟩

/-- The generated station decoder accepts an exact canonical run block before
    an arbitrary suffix. -/
theorem decode_station_runs_complete
    (bytes : Slice Std.U8) (pos : Std.Usize) (station : Std.U32)
    (floor : Std.U64) (runCount : Std.U32) (dotBudget : Std.U64)
    (runs : alloc.vec.Vec FlatRun) (target : List FlatRun)
    (suffix : List Std.U8)
    (hPos : pos.val ≤ bytes.length) (hRuns : runs.length < pos.val)
    (hCount : target.length = runCount.val)
    (canonical : CanonicalBlock station floor target)
    (remaining : bytes.val.drop pos.val = encodedRuns target ++ suffix)
    (affordable : blockCost target ≤ dotBudget.val) :
    decode_station_runs bytes pos station floor runCount dotBudget runs
      ⦃ blockResult outputRuns =>
        ∃ outputPos outputBudget finalBound,
          blockResult = .Advanced outputPos outputBudget ∧
            outputRuns.val = runs.val ++ target ∧
            outputPos.val = pos.val + 16 * target.length ∧
            outputPos.val ≤ bytes.length ∧
            outputRuns.length < outputPos.val ∧
            outputBudget.val + blockCost target = dotBudget.val ∧
            bytes.val.drop outputPos.val = suffix ∧
            BlockBound floor target finalBound ⦄ := by
  unfold decode_station_runs
  step by simp [core.num.U64.MAX, Std.U64.rMax]
  split
  · have initial : InitialBound floor none := by
      left
      constructor
      · simp [Std.U64.rMax, Std.U64.max, Std.U64.numBits] at *
        scalar_tac
      · rfl
    step with (decode_station_runs_loop_complete bytes station runCount runs
      pos floor dotBudget none target suffix hPos hRuns hCount canonical
      initial remaining affordable)
    apply station_finish_complete
    exact ⟨_, min_start_post1, min_start_post2, min_start_post3,
      min_start_post4, min_start_post5, min_start_post6, min_start_post7,
      min_start_post8⟩
  · step by
      simp [Std.U64.rMax, Std.U64.max, Std.U64.numBits] at *
      scalar_tac
    have initial : InitialBound floor (some min_start) := by
      right
      refine ⟨by scalar_tac, min_start, rfl, ?_⟩
      scalar_tac
    step with (decode_station_runs_loop_complete bytes station runCount runs
      pos floor dotBudget (some min_start) target suffix hPos hRuns hCount
      canonical initial remaining affordable)
    apply station_finish_complete
    exact ⟨_, runs1_post1, runs1_post2, runs1_post3, runs1_post4,
      runs1_post5, runs1_post6, runs1_post7, runs1_post8⟩

private def blockHeaders (blocks : List WireStationBlock) :
    List (Std.U32 × Std.U64) :=
  blocks.map WireStationBlock.header

private def blockRuns (blocks : List WireStationBlock) : List FlatRun :=
  blocks.flatMap WireStationBlock.runs

private def blockBytes (blocks : List WireStationBlock) : List Std.U8 :=
  blocks.flatMap WireStationBlock.bytes

private def lastBlockStation (blocks : List WireStationBlock) :
    Option Std.U32 :=
  blocks.getLast?.map WireStationBlock.station

@[simp]
private theorem blockHeaders_append (left right : List WireStationBlock) :
    blockHeaders (left ++ right) = blockHeaders left ++ blockHeaders right := by
  simp [blockHeaders]

@[simp]
private theorem blockRuns_append (left right : List WireStationBlock) :
    blockRuns (left ++ right) = blockRuns left ++ blockRuns right := by
  simp [blockRuns]

@[simp]
private theorem blockBytes_append (left right : List WireStationBlock) :
    blockBytes (left ++ right) = blockBytes left ++ blockBytes right := by
  simp [blockBytes]

/-- Exact state for accepting a prescribed canonical station suffix. -/
private def CompleteFrameState
    (bytes : Slice Std.U8) (frame : WireFrame) (suffix : List Std.U8)
    (startPos : Std.Usize) (initialBudget : Std.U64)
    (pos : Std.Usize) (stations : alloc.vec.Vec (Std.U32 × Std.U64))
    (runs : alloc.vec.Vec FlatRun) (previous : Option Std.U32)
    (budget : Std.U64) (count : Std.U32)
    (refusal : Option PureDecodeError) : Prop :=
  ∃ consumed pending,
    frame.blocks = consumed ++ pending ∧
      stations.val = blockHeaders consumed ∧
      runs.val = blockRuns consumed ∧
      previous = lastBlockStation consumed ∧
      pos.val = startPos.val + (blockBytes consumed).length ∧
      pos.val ≤ bytes.length ∧
      stations.length < pos.val ∧
      runs.length < pos.val ∧
      count.val = consumed.length ∧
      budget.val + blockCost (blockRuns consumed) = initialBudget.val ∧
      bytes.val.drop pos.val = blockBytes pending ++ suffix ∧
      refusal = none

private theorem consumed_before_next (frame : WireFrame)
    (consumed rest : List WireStationBlock) (block : WireStationBlock)
    (split : frame.blocks = consumed ++ block :: rest) :
    ∀ prior ∈ consumed, prior.station.val < block.station.val := by
  have ordered := frame.ordered
  rw [split] at ordered
  have cross := (List.pairwise_append.mp ordered).2.2
  intro prior hPrior
  exact cross prior hPrior block (by simp)

private theorem lastBlockStation_before_next (frame : WireFrame)
    (consumed rest : List WireStationBlock) (block : WireStationBlock)
    (split : frame.blocks = consumed ++ block :: rest) :
    ∀ prior, lastBlockStation consumed = some prior →
      prior.val < block.station.val := by
  intro prior selected
  cases consumed with
  | nil => simp [lastBlockStation] at selected
  | cons first more =>
      let last := (first :: more).getLast (by simp)
      have lastMember : last ∈ first :: more := List.getLast_mem _
      have before := consumed_before_next frame (first :: more) rest block split
        last lastMember
      have lastOption : (first :: more).getLast? = some last :=
        List.getLast?_eq_some_getLast (by simp)
      have stationExact : prior = last.station := by
        simp [lastBlockStation, lastOption] at selected
        exact selected.symm
      subst prior
      exact before

private theorem advance_complete_station
    {bytes : Slice Std.U8} {frame : WireFrame} {suffix : List Std.U8}
    {startPos : Std.Usize} {initialBudget : Std.U64}
    {block : WireStationBlock} {consumed rest : List WireStationBlock}
    {nextPos : Std.Usize}
    {nextStations : alloc.vec.Vec (Std.U32 × Std.U64)}
    {nextRuns : alloc.vec.Vec FlatRun}
    {nextBudget : Std.U64} {nextCount : Std.U32}
    (frameSplit : frame.blocks = consumed ++ block :: rest)
    (stationsExact : nextStations.val = blockHeaders consumed)
    (runsExact : nextRuns.val = blockRuns consumed)
    (posExact : nextPos.val =
      startPos.val + (blockBytes consumed).length)
    (nextCountExact : nextCount.val = consumed.length)
    (nextBudgetExact : nextBudget.val + blockCost (blockRuns consumed) =
      initialBudget.val)
    {headerPos : Std.Usize}
    (headerPosExact : headerPos.val = nextPos.val + 16)
    {decodedStations : alloc.vec.Vec (Std.U32 × Std.U64)}
    {decodedRuns : alloc.vec.Vec FlatRun}
    {outputPos : Std.Usize} {outputBudget : Std.U64}
    {outputCount : Std.U32}
    (stationsAppend : decodedStations.val =
      nextStations.val ++ [(block.station, block.floor)])
    (runsAppend : decodedRuns.val = nextRuns.val ++ block.runs)
    (outputPosExact : outputPos.val =
      headerPos.val + 16 * block.runs.length)
    (outputWithin : outputPos.val ≤ bytes.length)
    (stationCapacity : nextStations.length + 1 < headerPos.val)
    (runOutputCapacity : decodedRuns.length < outputPos.val)
    (budgetConserved : outputBudget.val + blockCost block.runs =
      nextBudget.val)
    (outputRemaining : bytes.val.drop outputPos.val =
      blockBytes rest ++ suffix)
    (countIncrement : outputCount.val = nextCount.val + 1) :
    CompleteFrameState bytes frame suffix startPos initialBudget outputPos
      decodedStations decodedRuns (some block.station) outputBudget
      outputCount none := by
  have stationOutputCapacity : decodedStations.length < outputPos.val := by
    change decodedStations.val.length < outputPos.val
    rw [stationsAppend, List.length_append, List.length_singleton]
    change nextStations.val.length + 1 < headerPos.val at stationCapacity
    omega
  unfold CompleteFrameState
  refine ⟨consumed ++ [block], rest, ?_, ?_, ?_, ?_, ?_, outputWithin,
    stationOutputCapacity, runOutputCapacity, ?_, ?_, outputRemaining, rfl⟩
  · simpa only [List.append_assoc, List.singleton_append] using frameSplit
  · rw [stationsAppend, stationsExact, blockHeaders_append]
    simp [blockHeaders, WireStationBlock.header]
  · rw [runsAppend, runsExact, blockRuns_append]
    simp [blockRuns]
  · simp [lastBlockStation]
  · rw [outputPosExact, headerPosExact, posExact, blockBytes_append]
    simp [blockBytes, WireStationBlock.bytes,
      encodedStationHeaderBytes_length, encodedRuns_length]
    omega
  · simp only [List.length_append, List.length_singleton]
    omega
  · have singletonRuns : blockRuns [block] = block.runs := by
      simp [blockRuns]
    rw [blockRuns_append, singletonRuns, blockCost_append]
    omega

/-- info: '_private.Pure.Prefix.Completeness.0.pure.advance_complete_station' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms advance_complete_station

set_option maxHeartbeats 1000000 in
/-- The generated outer loop accepts an exact canonical frame suffix. -/
theorem decode_prefix_with_budget_loop_complete
    (bytes : Slice Std.U8) (stationCount : Std.U32) (pos : Std.Usize)
    (dotBudget : Std.U64) (frame : WireFrame) (suffix : List Std.U8)
    (hPos : pos.val ≤ bytes.length) (hPositive : 0 < pos.val)
    (hCount : frame.blocks.length = stationCount.val)
    (hRunCounts : ∀ block ∈ frame.blocks,
      block.runs.length ≤ Std.U32.max)
    (remaining : bytes.val.drop pos.val = frame.bytes ++ suffix)
    (affordable : blockCost frame.runs ≤ dotBudget.val) :
    decode_prefix_with_budget_loop bytes stationCount pos
      (alloc.vec.Vec.new (Std.U32 × Std.U64))
      (alloc.vec.Vec.new FlatRun) none dotBudget 0#u32 none
      ⦃ newPos newStations newRuns newBudget refusal =>
        newStations.val = frame.headers ∧
          newRuns.val = frame.runs ∧
          newPos.val = pos.val + frame.bytes.length ∧
          newPos.val ≤ bytes.length ∧
          newStations.length < newPos.val ∧
          newRuns.length < newPos.val ∧
          newBudget.val + blockCost frame.runs = dotBudget.val ∧
          bytes.val.drop newPos.val = suffix ∧
          refusal = none ⦄ := by
  unfold decode_prefix_with_budget_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, _, _, next, _) =>
      stationCount.val - next.val)
    (inv := fun
      (nextPos, nextStations, nextRuns, nextPrevious, nextBudget, next,
        nextRefusal) =>
      CompleteFrameState bytes frame suffix pos dotBudget nextPos nextStations
        nextRuns nextPrevious nextBudget next nextRefusal)
    (post := fun (nextPos, nextStations, nextRuns, nextBudget, nextRefusal) =>
      nextStations.val = frame.headers ∧
        nextRuns.val = frame.runs ∧
        nextPos.val = pos.val + frame.bytes.length ∧
        nextPos.val ≤ bytes.length ∧
        nextStations.length < nextPos.val ∧
        nextRuns.length < nextPos.val ∧
        nextBudget.val + blockCost frame.runs = dotBudget.val ∧
        bytes.val.drop nextPos.val = suffix ∧
        nextRefusal = none)
    (body := fun
      (nextPos, nextStations, nextRuns, nextPrevious, nextBudget, next,
        nextRefusal) =>
      decode_prefix_with_budget_loop.body bytes stationCount nextPos
        nextStations nextRuns nextPrevious nextBudget next nextRefusal)
    (x := (pos, alloc.vec.Vec.new (Std.U32 × Std.U64),
      alloc.vec.Vec.new FlatRun, none, dotBudget, 0#u32, none))
  · intro state invariant
    rcases state with
      ⟨nextPos, nextStations, nextRuns, nextPrevious, nextBudget, next,
        nextRefusal⟩
    rcases invariant with
      ⟨consumed, pending, frameSplit, stationsExact, runsExact,
        previousExact, posExact, nextPosWithin, stationsCapacity,
        runsCapacity, nextExact, budgetExact, bytesExact, refusalExact⟩
    unfold decode_prefix_with_budget_loop.body
    simp only
    split
    · split
      · cases pending with
        | nil =>
            simp only [List.append_nil] at frameSplit
            have frameLength : frame.blocks.length = consumed.length := by
              rw [frameSplit]
            scalar_tac
        | cons block rest =>
            have blockMember : block ∈ frame.blocks := by
              rw [frameSplit]
              simp
            have countWithin := hRunCounts block blockMember
            let runCount := countWord block.runs.length
            have runCountExact : runCount.val = block.runs.length := by
              simp only [runCount, countWord_val]
              simp [Std.U32.max, Std.U32.numBits, UScalarTy.numBits]
                at countWithin ⊢
              omega
            have blockRemaining : bytes.val.drop nextPos.val =
                block.bytes ++ blockBytes rest ++ suffix := by
              simpa [blockBytes, List.append_assoc] using bytesExact
            have room : nextPos.val + 16 ≤ bytes.length := by
              simp only [Slice.length] at nextPosWithin ⊢
              have lengths := congrArg List.length blockRemaining
              simp [WireStationBlock.bytes,
                encodedStationHeaderBytes_length] at lengths
              omega
            have stationRemaining : bytes.val.drop nextPos.val =
                (core.num.U32.to_be_bytes block.station).val ++
                  ((core.num.U64.to_be_bytes block.floor).val ++
                    (core.num.U32.to_be_bytes runCount).val ++
                      encodedRuns block.runs ++ blockBytes rest ++ suffix) := by
              simpa [WireStationBlock.bytes, encodedStationHeaderBytes,
                List.append_assoc] using blockRemaining
            have stationBytes : core.num.U32.to_be_bytes block.station =
                u32BytesAt bytes nextPos := by
              apply u32BytesAt_of_drop bytes nextPos block.station _
                (by omega)
              exact stationRemaining
            step
            split
            · simp only [Slice.len_val, station_header_len_eq] at *
              scalar_tac
            · rename_i enough
              step with (be_u32_of_bytes bytes nextPos block.station
                (by omega) stationBytes)
              rw [stations1]
              step
              have after4Exact : x.val = nextPos.val + 4 := by scalar_tac
              let after4 := x
              have after4Value : after4.val = nextPos.val + 4 := after4Exact
              have floorRemaining : bytes.val.drop x.val =
                  (core.num.U64.to_be_bytes block.floor).val ++
                    ((core.num.U32.to_be_bytes runCount).val ++
                      encodedRuns block.runs ++ blockBytes rest ++ suffix) := by
                calc
                  bytes.val.drop x.val =
                      (bytes.val.drop nextPos.val).drop 4 := by
                    rw [List.drop_drop]
                    congr
                  _ = _ := by
                    rw [stationRemaining]
                    simp
              have floorBytes : core.num.U64.to_be_bytes block.floor =
                  u64BytesAt bytes x := by
                apply u64BytesAt_of_drop bytes x block.floor _ (by omega)
                exact floorRemaining
              step with (be_u64_of_bytes bytes x block.floor (by omega)
                floorBytes)
              rw [x_post]
              step
              have after12Exact : x.val = nextPos.val + 12 := by scalar_tac
              let after12 := x
              have after12Value : after12.val = nextPos.val + 12 :=
                after12Exact
              have countRemaining : bytes.val.drop x.val =
                  (core.num.U32.to_be_bytes runCount).val ++
                    (encodedRuns block.runs ++ blockBytes rest ++ suffix) := by
                calc
                  bytes.val.drop x.val =
                      (bytes.val.drop after4.val).drop 8 := by
                    rw [List.drop_drop]
                    congr
                    omega
                  _ = _ := by
                    rw [floorRemaining]
                    have floorLength :
                        (core.num.U64.to_be_bytes block.floor).val.length = 8 := by
                      simp
                    simpa only [floorLength, List.append_assoc] using
                      (@List.drop_left Std.U8
                        (core.num.U64.to_be_bytes block.floor).val
                        ((core.num.U32.to_be_bytes runCount).val ++
                          (encodedRuns block.runs ++ blockBytes rest ++ suffix)))
              have countBytes : core.num.U32.to_be_bytes runCount =
                  u32BytesAt bytes x := by
                apply u32BytesAt_of_drop bytes x runCount _ (by omega)
                exact countRemaining
              step with (be_u32_of_bytes bytes x runCount (by omega)
                countBytes)
              rw [x_post]
              step
              have headerPosExact : x.val = nextPos.val + 16 := by
                rw [station_header_len_eq] at x_post
                scalar_tac
              have generatedHeaderWithin : x.val ≤ bytes.length := by
                omega
              have generatedStationCapacity :
                  nextStations.length + 1 < x.val := by
                change nextStations.val.length < nextPos.val at stationsCapacity
                change nextStations.val.length + 1 < x.val
                omega
              have generatedRunsCapacity : nextRuns.length < x.val := by
                change nextRuns.val.length < nextPos.val at runsCapacity
                change nextRuns.val.length < x.val
                omega
              let headerPos := x
              have headerPosValue : headerPos.val = nextPos.val + 16 :=
                headerPosExact
              have headerRemaining : bytes.val.drop headerPos.val =
                  encodedRuns block.runs ++ blockBytes rest ++ suffix := by
                calc
                  bytes.val.drop headerPos.val =
                      (bytes.val.drop after12.val).drop 4 := by
                    rw [List.drop_drop]
                    congr
                    omega
                  _ = _ := by
                    rw [countRemaining]
                    have countLength :
                        (core.num.U32.to_be_bytes runCount).val.length = 4 := by
                      simp
                    simpa only [countLength, List.append_assoc] using
                      (@List.drop_left Std.U8
                        (core.num.U32.to_be_bytes runCount).val
                        (encodedRuns block.runs ++ blockBytes rest ++ suffix))
              have headerWithin : headerPos.val ≤ bytes.length := by
                exact generatedHeaderWithin
              have stationCapacity :
                  nextStations.length + 1 < headerPos.val := by
                exact generatedStationCapacity
              have headerRunsCapacity : nextRuns.length < headerPos.val := by
                exact generatedRunsCapacity
              have frameRunsSplit : frame.runs =
                  blockRuns consumed ++ block.runs ++ blockRuns rest := by
                simp [WireFrame.runs, frameSplit, blockRuns,
                  List.append_assoc]
              have blockAffordable :
                  blockCost block.runs ≤ nextBudget.val := by
                rw [frameRunsSplit, blockCost_append, blockCost_append]
                  at affordable
                omega
              have stationAfter : ∀ prior, nextPrevious = some prior →
                  prior.val < block.station.val := by
                intro prior selected
                apply lastBlockStation_before_next frame consumed rest block
                  frameSplit prior
                rw [← previousExact]
                exact selected
              cases nextPrevious with
              | none =>
                  by_cases floorZero : block.floor = 0#u64
                  · rw [if_pos floorZero]
                    have runsNonempty : block.runs ≠ [] := by
                      exact block.inhabited.resolve_left (by
                        intro nonzero
                        apply nonzero
                        scalar_tac)
                    have countNonzero : runCount ≠ 0#u32 := by
                      intro countZero
                      have : block.runs.length = 0 := by
                        rw [← runCountExact]
                        scalar_tac
                      exact runsNonempty (List.length_eq_zero_iff.mp this)
                    rw [if_neg countNonzero]
                    step
                    let decodedStations := x
                    have decodedStationsExact : decodedStations.val =
                        nextStations.val ++ [(block.station, block.floor)] :=
                      x_post
                    step with (decode_station_runs_complete bytes headerPos
                      block.station block.floor runCount nextBudget nextRuns
                      block.runs (blockBytes rest ++ suffix) headerWithin
                      headerRunsCapacity runCountExact.symm block.canonical
                      (by simpa [List.append_assoc] using headerRemaining)
                      blockAffordable)
                    rcases x with ⟨rb, decodedRuns⟩
                    rename_i outputPos outputBudget finalBound
                    simp only at x_post1 x_post2 x_post5
                    rw [x_post1]
                    step
                    apply And.intro
                    · rw [refusalExact]
                      exact advance_complete_station
                        (frameSplit := frameSplit)
                        (stationsExact := stationsExact)
                        (runsExact := runsExact) (posExact := posExact)
                        (nextCountExact := nextExact)
                        (nextBudgetExact := budgetExact)
                        (headerPosExact := headerPosValue)
                        (stationsAppend := decodedStationsExact)
                        (runsAppend := x_post2) (outputPosExact := x_post3)
                        (outputWithin := x_post4)
                        (stationCapacity := stationCapacity)
                        (runOutputCapacity := x_post5)
                        (budgetConserved := x_post6)
                        (outputRemaining := x_post7) (countIncrement := x_post)
                    · scalar_tac
                  · rw [if_neg floorZero]
                    step
                    let decodedStations := x
                    have decodedStationsExact : decodedStations.val =
                        nextStations.val ++ [(block.station, block.floor)] :=
                      x_post
                    step with (decode_station_runs_complete bytes headerPos
                      block.station block.floor runCount nextBudget nextRuns
                      block.runs (blockBytes rest ++ suffix) headerWithin
                      headerRunsCapacity runCountExact.symm block.canonical
                      (by simpa [List.append_assoc] using headerRemaining)
                      blockAffordable)
                    rcases x with ⟨rb, decodedRuns⟩
                    rename_i outputPos outputBudget finalBound
                    simp only at x_post1 x_post2 x_post5
                    rw [x_post1]
                    step
                    apply And.intro
                    · rw [refusalExact]
                      exact advance_complete_station
                        (frameSplit := frameSplit)
                        (stationsExact := stationsExact)
                        (runsExact := runsExact) (posExact := posExact)
                        (nextCountExact := nextExact)
                        (nextBudgetExact := budgetExact)
                        (headerPosExact := headerPosValue)
                        (stationsAppend := decodedStationsExact)
                        (runsAppend := x_post2) (outputPosExact := x_post3)
                        (outputWithin := x_post4)
                        (stationCapacity := stationCapacity)
                        (runOutputCapacity := x_post5)
                        (budgetConserved := x_post6)
                        (outputRemaining := x_post7) (countIncrement := x_post)
                    · scalar_tac
              | some prior =>
                  have ascending : ¬block.station ≤ prior := by
                    have := stationAfter prior rfl
                    scalar_tac
                  simp only [if_neg ascending]
                  by_cases floorZero : block.floor = 0#u64
                  · rw [if_pos floorZero]
                    have runsNonempty : block.runs ≠ [] := by
                      exact block.inhabited.resolve_left (by
                        intro nonzero
                        apply nonzero
                        scalar_tac)
                    have countNonzero : runCount ≠ 0#u32 := by
                      intro countZero
                      have : block.runs.length = 0 := by
                        rw [← runCountExact]
                        scalar_tac
                      exact runsNonempty (List.length_eq_zero_iff.mp this)
                    rw [if_neg countNonzero]
                    step
                    let decodedStations := x
                    have decodedStationsExact : decodedStations.val =
                        nextStations.val ++ [(block.station, block.floor)] :=
                      x_post
                    step with (decode_station_runs_complete bytes headerPos
                      block.station block.floor runCount nextBudget nextRuns
                      block.runs (blockBytes rest ++ suffix) headerWithin
                      headerRunsCapacity runCountExact.symm block.canonical
                      (by simpa [List.append_assoc] using headerRemaining)
                      blockAffordable)
                    rcases x with ⟨rb, decodedRuns⟩
                    rename_i outputPos outputBudget finalBound
                    simp only at x_post1 x_post2 x_post5
                    rw [x_post1]
                    step
                    apply And.intro
                    · rw [refusalExact]
                      exact advance_complete_station
                        (frameSplit := frameSplit)
                        (stationsExact := stationsExact)
                        (runsExact := runsExact) (posExact := posExact)
                        (nextCountExact := nextExact)
                        (nextBudgetExact := budgetExact)
                        (headerPosExact := headerPosValue)
                        (stationsAppend := decodedStationsExact)
                        (runsAppend := x_post2) (outputPosExact := x_post3)
                        (outputWithin := x_post4)
                        (stationCapacity := stationCapacity)
                        (runOutputCapacity := x_post5)
                        (budgetConserved := x_post6)
                        (outputRemaining := x_post7) (countIncrement := x_post)
                    · scalar_tac
                  · rw [if_neg floorZero]
                    step
                    let decodedStations := x
                    have decodedStationsExact : decodedStations.val =
                        nextStations.val ++ [(block.station, block.floor)] :=
                      x_post
                    step with (decode_station_runs_complete bytes headerPos
                      block.station block.floor runCount nextBudget nextRuns
                      block.runs (blockBytes rest ++ suffix) headerWithin
                      headerRunsCapacity runCountExact.symm block.canonical
                      (by simpa [List.append_assoc] using headerRemaining)
                      blockAffordable)
                    rcases x with ⟨rb, decodedRuns⟩
                    rename_i outputPos outputBudget finalBound
                    simp only at x_post1 x_post2 x_post5
                    rw [x_post1]
                    step
                    apply And.intro
                    · rw [refusalExact]
                      exact advance_complete_station
                        (frameSplit := frameSplit)
                        (stationsExact := stationsExact)
                        (runsExact := runsExact) (posExact := posExact)
                        (nextCountExact := nextExact)
                        (nextBudgetExact := budgetExact)
                        (headerPosExact := headerPosValue)
                        (stationsAppend := decodedStationsExact)
                        (runsAppend := x_post2) (outputPosExact := x_post3)
                        (outputWithin := x_post4)
                        (stationCapacity := stationCapacity)
                        (runOutputCapacity := x_post5)
                        (budgetConserved := x_post6)
                        (outputRemaining := x_post7) (countIncrement := x_post)
                    · scalar_tac
      · simp_all
    · have done : stationCount.val ≤ next.val := by scalar_tac
      have pendingEmpty : pending = [] := by
        have frameLength :
            frame.blocks.length = consumed.length + pending.length := by
          rw [frameSplit, List.length_append]
        have : pending.length = 0 := by omega
        simpa using this
      subst pending
      simp only [List.append_nil, blockBytes, List.flatMap_nil,
        List.nil_append] at frameSplit bytesExact
      refine ⟨?_, ?_, ?_, nextPosWithin, stationsCapacity, runsCapacity,
        ?_, bytesExact, refusalExact⟩
      · simpa [WireFrame.headers, blockHeaders, frameSplit] using stationsExact
      · simpa [WireFrame.runs, blockRuns, frameSplit] using runsExact
      · simpa [WireFrame.bytes, blockBytes, frameSplit] using posExact
      · simpa [WireFrame.runs, blockRuns, frameSplit] using budgetExact
  · unfold CompleteFrameState
    refine ⟨[], frame.blocks, by simp, by simp [blockHeaders],
      by simp [blockRuns], by simp [lastBlockStation], by simp [blockBytes],
      hPos, ?_, ?_, by simp, ?_, ?_, rfl⟩
    · simpa [alloc.vec.Vec.new] using hPositive
    · simpa [alloc.vec.Vec.new] using hPositive
    · simp [blockRuns, blockCost]
    · simpa [WireFrame.bytes, blockBytes] using remaining

/-- The public decoder accepts an exact canonical V1 frame prefix. -/
theorem decode_prefix_with_budget_complete
    (bytes : Slice Std.U8) (dotBudget : Std.U64) (frame : WireFrame)
    (stationCount : Std.U32) (suffix : List Std.U8)
    (hCount : frame.blocks.length = stationCount.val)
    (hRunCounts : ∀ block ∈ frame.blocks,
      block.runs.length ≤ Std.U32.max)
    (source : bytes.val = HAVE_SET_WIRE_V1 ::
      (core.num.U32.to_be_bytes stationCount).val ++ frame.bytes ++ suffix)
    (affordable : blockCost frame.runs ≤ dotBudget.val) :
    decode_prefix_with_budget bytes dotBudget ⦃ result =>
      ∃ success,
        result = core.result.Result.Ok success ∧
          success.decoded.stations.val = frame.headers ∧
          success.decoded.runs.val = frame.runs ∧
          success.decoded.consumed.val = 5 + frame.bytes.length ∧
          success.decoded.consumed.val ≤ bytes.length ∧
          success.remaining_budget.val + blockCost frame.runs =
            dotBudget.val ∧
          bytes.val.drop success.decoded.consumed.val = suffix ⦄ := by
  have headerWithin : 5 ≤ bytes.length := by
    change 5 ≤ bytes.val.length
    rw [source]
    simp
  have headerExact : bytes.val.take 5 =
      HAVE_SET_WIRE_V1 ::
        (core.num.U32.to_be_bytes stationCount).val := by
    rw [source]
    simp
  have headerObservations :=
    (v1_header_bytes_iff bytes stationCount headerWithin).1 headerExact
  unfold decode_prefix_with_budget
  simp only
  split
  · rename_i tooShort
    exfalso
    have short : bytes.length < 5 := by
      rw [wire_header_len_eq] at tooShort
      scalar_tac
    omega
  · step
    have versionExact : version = HAVE_SET_WIRE_V1 := by
      cases hBytes : bytes.val with
      | nil => simp [hBytes] at headerObservations
      | cons first rest =>
          have versionIsFirst : version = first := by
            simpa [hBytes] using version_post
          have firstIsV1 : first = HAVE_SET_WIRE_V1 := by
            simpa [hBytes] using headerObservations.1
          exact versionIsFirst.trans firstIsV1
    rw [versionExact]
    split
    · rename_i versionMismatch
      simp at versionMismatch
    · rename_i versionMatches
      step with (be_u32_of_bytes bytes 1#usize stationCount
        (by scalar_tac) headerObservations.2)
      rw [station_count_post]
      have frameRemaining : bytes.val.drop 5 = frame.bytes ++ suffix := by
        rw [source]
        simp
      step with (decode_prefix_with_budget_loop_complete bytes stationCount
        HAVE_SET_WIRE_HEADER_LEN dotBudget frame suffix
        (by simpa [wire_header_len_eq] using headerWithin)
        (by simp [wire_header_len_eq]) hCount hRunCounts
        (by simpa [wire_header_len_eq] using frameRemaining) affordable)
      rw [pos_post9]
      simp only
      refine ⟨_, rfl, pos_post1, pos_post2, ?_, pos_post4, pos_post7,
        pos_post8⟩
      simpa [wire_header_len_eq] using pos_post3

end pure

/-! Canonical completeness reaches no generated external. -/

/-- info: 'pure.decode_run_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_run_complete

/-- info: 'pure.decode_run_spelling_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_run_spelling_complete

/-- info: 'pure.decode_station_runs_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_station_runs_loop_complete

/-- info: 'pure.decode_station_runs_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_station_runs_complete

/-- info: 'pure.decode_prefix_with_budget_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_prefix_with_budget_loop_complete

/-- info: 'pure.decode_prefix_with_budget_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.decode_prefix_with_budget_complete

/- Canonical byte spelling of the generated flat have-set encoder. -/
import Pure.Cost
import ByteVec

open Aeneas Aeneas.Std Result ControlFlow Error WP

namespace pure

/-- Big-endian wire bytes for one flat run. -/
def encodedRunBytes (run : FlatRun) : List Std.U8 :=
  (core.num.U64.to_be_bytes run.2.1).val ++
    (core.num.U64.to_be_bytes run.2.2).val

/-- Wire bytes for a contiguous flat run segment. -/
def encodedRuns : List FlatRun → List Std.U8
  | [] => []
  | run :: rest => encodedRunBytes run ++ encodedRuns rest

@[simp]
theorem encodedRuns_append (left right : List FlatRun) :
    encodedRuns (left ++ right) = encodedRuns left ++ encodedRuns right := by
  induction left with
  | nil => rfl
  | cons run rest induction =>
      simp [encodedRuns, induction, List.append_assoc]

/-- Length of the contiguous block for `station` at the head of `runs`. -/
def stationRunLength (station : Std.U32) : List FlatRun → Nat
  | [] => 0
  | run :: rest =>
      if run.1 = station then 1 + stationRunLength station rest else 0

/-- An all-different run list has no leading block for `station`. -/
theorem stationRunLength_zero_of_all_different
    (station : Std.U32) (runs : List FlatRun)
    (different : ∀ run ∈ runs, run.1 ≠ station) :
    stationRunLength station runs = 0 := by
  cases runs with
  | nil => rfl
  | cons run rest =>
      simp [stationRunLength, different run (by simp)]

/-- An all-matching prefix contributes its full length before the suffix. -/
theorem stationRunLength_append_of_all_same
    (station : Std.U32) (runs suffix : List FlatRun)
    (same : ∀ run ∈ runs, run.1 = station) :
    stationRunLength station (runs ++ suffix) =
      runs.length + stationRunLength station suffix := by
  induction runs with
  | nil => simp
  | cons run rest induction =>
      have runSame := same run (by simp)
      have restSame : ∀ member ∈ rest, member.1 = station := by
        intro member memberIn
        exact same member (by simp [memberIn])
      simp only [List.cons_append, stationRunLength, runSame, if_pos,
        List.length_cons]
      rw [induction restSame]
      omega

private theorem stationRunLength_le (station : Std.U32)
    (runs : List FlatRun) :
    stationRunLength station runs ≤ runs.length := by
  induction runs with
  | nil => rfl
  | cons run rest induction =>
      simp only [stationRunLength, List.length_cons]
      split
      · omega
      · simp

/-- `u32::try_from(n).unwrap_or(u32::MAX)` as a total scalar value. -/
def countWord (count : Nat) : Std.U32 :=
  if within : count ≤ Std.U32.max then
    UScalar.ofNatCore count (by
      simp [Std.U32.max, Std.U32.numBits, UScalarTy.numBits] at within ⊢
      omega)
  else UScalar.ofNatCore (2 ^ 32 - 1) (by
    norm_num [UScalarTy.numBits])

@[simp]
theorem countWord_val (count : Nat) :
    (countWord count).val = min Std.U32.max count := by
  unfold countWord
  simp only [Std.U32.max, Std.U32.numBits, UScalarTy.numBits]
  split
  · rename_i within
    rw [UScalar.ofNatCore_val_eq]
    omega
  · rename_i outside
    simp only [UScalar.ofNatCore_val_eq]
    omega

/-- Re-encoding a decoded count word is exact. -/
theorem countWord_u32 (word : Std.U32) : countWord word.val = word := by
  apply UScalar.eq_of_val_eq
  rw [countWord_val]
  apply Nat.min_eq_right
  simp [Std.U32.max, Std.U32.numBits, UScalarTy.numBits]
  scalar_tac

/-- Canonical bytes for one station header. -/
def encodedStationHeaderBytes (station : Std.U32) (floor : Std.U64)
    (runCount : Std.U32) : List Std.U8 :=
  (core.num.U32.to_be_bytes station).val ++
    (core.num.U64.to_be_bytes floor).val ++
    (core.num.U32.to_be_bytes runCount).val

/-- Canonical bytes for one flat station block. -/
def encodedStationBytes (station : Std.U32) (floor : Std.U64)
    (runs : List FlatRun) : List Std.U8 :=
  let count := stationRunLength station runs
  encodedStationHeaderBytes station floor (countWord count) ++
    encodedRuns (runs.take count)

@[simp]
theorem encodedStationHeaderBytes_length (station : Std.U32)
    (floor : Std.U64) (runCount : Std.U32) :
    (encodedStationHeaderBytes station floor runCount).length = 16 := by
  simp [encodedStationHeaderBytes]

/-- Canonical bytes for the remaining station vector and flat run suffix. -/
def encodedStations : List (Std.U32 × Std.U64) → List FlatRun → List Std.U8
  | [], _ => []
  | (station, floor) :: rest, runs =>
      let count := stationRunLength station runs
      encodedStationBytes station floor runs ++
        encodedStations rest (runs.drop count)

/-- Complete V1 bytes represented by a generated flat decoder value. -/
def encodedFrameBytes (decoded : PureDecoded) : List Std.U8 :=
  HAVE_SET_WIRE_V1 ::
    (core.num.U32.to_be_bytes (countWord decoded.stations.val.length)).val ++
      encodedStations decoded.stations.val decoded.runs.val

@[simp]
theorem encodedRuns_length (runs : List FlatRun) :
    (encodedRuns runs).length = runs.length * 16 := by
  induction runs with
  | nil => rfl
  | cons run rest induction =>
      simp [encodedRuns, encodedRunBytes, induction]
      omega

@[simp]
theorem encodedStationBytes_length (station : Std.U32) (floor : Std.U64)
    (runs : List FlatRun) :
    (encodedStationBytes station floor runs).length =
      16 + stationRunLength station runs * 16 := by
  unfold encodedStationBytes
  dsimp only
  simp [encodedRuns_length, stationRunLength_le]

private theorem countDefaultExact (count : Std.Usize)
    (converted : core.result.Result Std.U32 core.num.error.TryFromIntError)
    (success : count.val ≤ Std.U32.max →
      ∃ word, converted = .Ok word ∧ word.val = count.val)
    (overflow : Std.U32.max < count.val → converted = .Err ()) :
    core.result.Result.unwrap_or converted core.num.U32.MAX
      ⦃ word => word = countWord count.val ⦄ := by
  by_cases within : count.val ≤ Std.U32.max
  · rcases success within with ⟨word, rfl, wordExact⟩
    unfold core.result.Result.unwrap_or
    simp only [WP.spec_ok]
    apply UScalar.eq_of_val_eq
    rw [wordExact, countWord_val]
    omega
  · have outside : Std.U32.max < count.val := by omega
    rw [overflow outside]
    unfold core.result.Result.unwrap_or
    simp only [WP.spec_ok]
    apply UScalar.eq_of_val_eq
    rw [countWord_val]
    simp only [core.num.U32.MAX, UScalar.ofNatCore_val_eq,
      Std.U32.rMax, Std.U32.max, Std.U32.numBits,
      UScalarTy.numBits] at outside ⊢
    omega

private theorem encodedRuns_drop_step (runs : List FlatRun) (index : Nat)
    (within : index < runs.length) :
    encodedRuns (runs.drop index) =
      encodedRunBytes runs[index] ++ encodedRuns (runs.drop (index + 1)) := by
  rw [List.drop_eq_getElem_cons within]
  rfl

/-- The generated station scan stops at the first run belonging to another
    station, or at the end of the flat run vector. -/
theorem PureDecoded.encodeStationEnd_exact
    (runs : alloc.vec.Vec FlatRun) (cursor : Std.Usize)
    (station : Std.U32) (within : cursor.val ≤ runs.val.length) :
    PureDecoded.encode_loop0_loop0 runs cursor station
      ⦃ next => next.val = cursor.val +
        stationRunLength station (runs.val.drop cursor.val) ⦄ := by
  unfold PureDecoded.encode_loop0_loop0
  let target := cursor.val +
    stationRunLength station (runs.val.drop cursor.val)
  apply loop.spec_decr_nat
    (measure := fun next : Std.Usize => runs.val.length - next.val)
    (inv := fun next =>
      next.val ≤ runs.val.length ∧
        next.val + stationRunLength station (runs.val.drop next.val) = target)
    (post := fun next => next.val = target)
    (body := PureDecoded.encode_loop0_loop0.body runs station)
    (x := cursor)
  · intro next invariant
    unfold PureDecoded.encode_loop0_loop0.body
    simp only [alloc.vec.Vec.deref, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_tc_ok]
    by_cases hasRun : next.val < runs.val.length
    · rw [List.getElem?_eq_getElem hasRun]
      rcases runEq : runs.val[next.val] with ⟨runStation, start, len⟩
      by_cases same : runStation.val = station.val
      ·
        have runStationEq : runStation = station := UScalar.eq_of_val_eq same
        have blockStep :
            stationRunLength station (runs.val.drop next.val) =
              1 + stationRunLength station (runs.val.drop (next.val + 1)) := by
          rw [List.drop_eq_getElem_cons hasRun, runEq]
          simp [stationRunLength, runStationEq]
        simp [same]
        step*
        constructor
        · scalar_tac
        · rw [blockStep] at invariant
          scalar_tac
      ·
        have runStationNe : runStation ≠ station := by
          intro equality
          exact same (congrArg UScalar.val equality)
        have blockEmpty :
            stationRunLength station (runs.val.drop next.val) = 0 := by
          rw [List.drop_eq_getElem_cons hasRun, runEq]
          simp [stationRunLength, runStationNe]
        simp [same]
        rw [blockEmpty] at invariant
        omega
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hasRun)]
      simp only
      have atEnd : next.val = runs.val.length := by omega
      simp [atEnd, stationRunLength] at invariant ⊢
      exact invariant
  · exact ⟨within, rfl⟩

/-- The generated run loop appends exactly the two big-endian words of every
    remaining iterator item. -/
theorem PureDecoded.encodeRuns_exact
    (iter : core.slice.iter.Iter FlatRun) (out : alloc.vec.Vec Std.U8)
    (cursor : iter.i ≤ iter.slice.val.length)
    (within : out.val.length +
        (encodedRuns (iter.slice.val.drop iter.i)).length ≤ Std.Usize.max) :
    PureDecoded.encode_loop0_loop1 iter out
      ⦃ result => result.val =
        out.val ++ encodedRuns (iter.slice.val.drop iter.i) ⦄ := by
  unfold PureDecoded.encode_loop0_loop1
  let target := out.val ++ encodedRuns (iter.slice.val.drop iter.i)
  apply loop.spec_decr_nat
    (measure := fun state : core.slice.iter.Iter FlatRun ×
        alloc.vec.Vec Std.U8 => state.1.slice.val.length - state.1.i)
    (inv := fun state =>
      state.1.slice = iter.slice ∧
        state.1.i ≤ state.1.slice.val.length ∧
        state.2.val ++ encodedRuns (state.1.slice.val.drop state.1.i) =
          target ∧
        state.2.val.length +
            (encodedRuns (state.1.slice.val.drop state.1.i)).length ≤
          Std.Usize.max)
    (post := fun result => result.val = target)
    (body := fun state =>
      PureDecoded.encode_loop0_loop1.body state.1 state.2)
    (x := (iter, out))
  · intro state invariant
    rcases state with ⟨nextIter, nextOut⟩
    rcases nextIter with ⟨nextSlice, nextIndex⟩
    simp only at invariant ⊢
    unfold PureDecoded.encode_loop0_loop1.body
    unfold core.slice.iter.IteratorSliceIter.next
    split
    · rename_i hasRun
      simp only [bind_tc_ok]
      have hasRun' : nextIndex < nextSlice.val.length := by
        simpa [Slice.len_val] using hasRun
      rcases runEq : nextSlice[nextIndex] with ⟨station, start, len⟩
      have runEq' : nextSlice.val[nextIndex] = (station, start, len) := by
        exact (Slice.getElem_Nat_eq nextSlice nextIndex hasRun').symm.trans runEq
      step*
      have firstWithin : nextOut.val.length + 8 ≤ Std.Usize.max := by
        have capacity := invariant.2.2.2
        rw [encodedRuns_drop_step nextSlice.val nextIndex hasRun] at capacity
        simp [encodedRunBytes] at capacity
        omega
      step with (MinervaExtract.ByteVec.extendFromSlice_exact nextOut s (by
        have sLength : s.val.length = 8 := by
          rw [s_post]
          simp [Array.to_slice]
        omega))
      step*
      have secondWithin : out1.val.length + 8 ≤ Std.Usize.max := by
        have capacity := invariant.2.2.2
        rw [encodedRuns_drop_step nextSlice.val nextIndex hasRun] at capacity
        simp [encodedRunBytes] at capacity
        have sLength : s.val.length = 8 := by
          rw [s_post]
          simp [Array.to_slice]
        have outLength : out1.val.length = nextOut.val.length + 8 := by
          rw [out1_post]
          simp [sLength]
        omega
      step with (MinervaExtract.ByteVec.extendFromSlice_exact out1 s1 (by
        have s1Length : s1.val.length = 8 := by
          rw [s1_post]
          simp [Array.to_slice]
        omega))
      constructor
      · exact invariant.1
      · constructor
        · omega
        · constructor
          · rw [out2_post, out1_post]
            have runStep := encodedRuns_drop_step nextSlice.val nextIndex hasRun
            have aExact : a = core.num.U64.to_be_bytes start := by
              apply Subtype.ext
              exact a_post
            have a1Exact : a1 = core.num.U64.to_be_bytes len := by
              apply Subtype.ext
              exact a1_post
            simp only [s_post, s1_post, Array.to_slice, aExact, a1Exact]
            calc
              nextOut.val ++ (core.num.U64.to_be_bytes start).val ++
                    (core.num.U64.to_be_bytes len).val ++
                    encodedRuns (nextSlice.val.drop (nextIndex + 1)) =
                  nextOut.val ++ encodedRunBytes nextSlice.val[nextIndex] ++
                    encodedRuns (nextSlice.val.drop (nextIndex + 1)) := by
                      simp [encodedRunBytes, runEq', List.append_assoc]
              _ = nextOut.val ++ encodedRuns (nextSlice.val.drop nextIndex) := by
                    rw [runStep]
                    exact List.append_assoc _ _ _
              _ = target := invariant.2.2.1
          · rw [out2_post, out1_post]
            have capacity := invariant.2.2.2
            have runStep := encodedRuns_drop_step nextSlice.val nextIndex hasRun
            rw [runStep] at capacity
            simp [s_post, s1_post, Array.to_slice, encodedRunBytes] at *
            omega
    · rename_i done
      simp only [bind_tc_ok]
      have done' : ¬nextIndex < nextSlice.val.length := by
        simpa [Slice.len_val] using done
      have atEnd : nextIndex = nextSlice.val.length := by omega
      simpa [atEnd, encodedRuns] using invariant.2.2.1
  · exact ⟨rfl, cursor, rfl, within⟩

private theorem PureDecoded.encodeStationStep_exact
    (runs : alloc.vec.Vec FlatRun)
    (iter : core.slice.iter.Iter (Std.U32 × Std.U64))
    (out : alloc.vec.Vec Std.U8) (cursor : Std.Usize)
    (expectedStation : Std.U32) (expectedFloor : Std.U64)
    (hasStation : iter.i < iter.slice.val.length)
    (stationAt : iter.slice.val[iter.i] = (expectedStation, expectedFloor))
    (cursorWithin : cursor.val ≤ runs.val.length)
    (capacity : out.val.length +
        (encodedStationBytes expectedStation expectedFloor
          (runs.val.drop cursor.val)).length ≤
      Std.Usize.max) :
    PureDecoded.encode_loop0.body runs iter out cursor
      ⦃ flow => ∃ nextIter nextOut nextCursor,
        flow = cont (nextIter, nextOut, nextCursor) ∧
          nextIter.slice = iter.slice ∧ nextIter.i = iter.i + 1 ∧
          nextCursor.val = cursor.val +
            stationRunLength expectedStation (runs.val.drop cursor.val) ∧
          nextOut.val = out.val ++
            encodedStationBytes expectedStation expectedFloor
              (runs.val.drop cursor.val) ⦄ := by
  unfold PureDecoded.encode_loop0.body
    core.slice.iter.IteratorSliceIter.next
  split
  · rename_i hasStation'
    simp only [bind_tc_ok]
    rcases stationEq : iter.slice[iter.i] with ⟨station, floor⟩
    have stationEq' : iter.slice.val[iter.i] = (station, floor) := by
      exact (Slice.getElem_Nat_eq iter.slice iter.i hasStation).symm.trans stationEq
    have valuesExact : station = expectedStation ∧ floor = expectedFloor := by
      have := stationEq'.symm.trans stationAt
      simpa only [Prod.mk.injEq] using this
    rcases valuesExact with ⟨rfl, rfl⟩
    have stationCapacity := capacity
    step with (PureDecoded.encodeStationEnd_exact runs cursor station cursorWithin)
    have countExact : flow.val - cursor.val =
        stationRunLength station (runs.val.drop cursor.val) := by omega
    have cursorOrder : cursor.val ≤ flow.val := by omega
    have nextWithin : flow.val ≤ runs.val.length := by
      have blockBound := stationRunLength_le station (runs.val.drop cursor.val)
      simp only [List.length_drop] at blockBound
      omega
    step
    have iExact : i.val =
        stationRunLength station (runs.val.drop cursor.val) := by
      scalar_tac
    step with
      core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec
    step with (countDefaultExact i r r_post1 r_post2)
    have runCountExact : run_count = countWord
        (stationRunLength station (runs.val.drop cursor.val)) := by
      rw [run_count_post, iExact]
    step*
    have firstWithin : out.val.length + s.val.length ≤ Std.Usize.max := by
      have sLength : s.val.length = 4 := by
        rw [s_post]
        simp [Array.to_slice]
      simp only [encodedStationBytes_length] at stationCapacity
      omega
    step with (MinervaExtract.ByteVec.extendFromSlice_exact out s firstWithin)
    step*
    have sLength : s.val.length = 4 := by
      rw [s_post]
      simp [Array.to_slice]
    have out1Length : out1.val.length = out.val.length + 4 := by
      rw [out1_post]
      simp [sLength]
    have secondWithin : out1.val.length + s1.val.length ≤ Std.Usize.max := by
      have s1Length : s1.val.length = 8 := by
        rw [s1_post]
        simp [Array.to_slice]
      simp only [encodedStationBytes_length] at stationCapacity
      omega
    step with (MinervaExtract.ByteVec.extendFromSlice_exact out1 s1 secondWithin)
    step*
    have s1Length : s1.val.length = 8 := by
      rw [s1_post]
      simp [Array.to_slice]
    have out2Length : out2.val.length = out.val.length + 12 := by
      rw [out2_post, out1_post]
      simp [sLength, s1Length]
    have thirdWithin : out2.val.length + s2.val.length ≤ Std.Usize.max := by
      have s2Length : s2.val.length = 4 := by
        rw [s2_post]
        simp [Array.to_slice]
      simp only [encodedStationBytes_length] at stationCapacity
      omega
    step with (MinervaExtract.ByteVec.extendFromSlice_exact out2 s2 thirdWithin)
    step with (alloc.vec.Vec.index_Range_spec runs
      { start := cursor, «end» := flow } (by scalar_tac) (by scalar_tac))
    step with SharedSlice.into_iter.spec
    have sliceExact : s3.val =
        (runs.val.drop cursor.val).take
          (stationRunLength station (runs.val.drop cursor.val)) := by
      rw [s3_post1]
      simp only [List.slice, countExact]
    have runCapacity : out3.val.length +
        (encodedRuns iter2.slice.val).length ≤ Std.Usize.max := by
      rw [iter2_post1, sliceExact, encodedRuns_length]
      have out3Length : out3.val.length = out.val.length + 16 := by
        rw [out3_post, out2_post, out1_post]
        simp [sLength, s1Length, s2_post, Array.to_slice]
      simp only [encodedStationBytes_length] at stationCapacity
      have blockBound := stationRunLength_le station (runs.val.drop cursor.val)
      simp only [List.length_take]
      rw [Nat.min_eq_left blockBound]
      omega
    step with (PureDecoded.encodeRuns_exact iter2 out3 (by
      rw [iter2_post2]
      simp) (by
        simpa [iter2_post2] using runCapacity))
    let nextIter : core.slice.iter.Iter (Std.U32 × Std.U64) :=
      { slice := iter.slice, i := iter.i + 1 }
    refine ⟨nextIter, out4, flow, rfl, ?_, ?_, flow_post, ?_⟩
    · rfl
    · rfl
    · rw [out4_post, iter2_post2, List.drop_zero, iter2_post1, sliceExact,
        out3_post, out2_post, out1_post]
      have aExact : a = core.num.U32.to_be_bytes station := by
        apply Subtype.ext
        exact a_post
      have a1Exact : a1 = core.num.U64.to_be_bytes floor := by
        apply Subtype.ext
        exact a1_post
      have a2Exact : a2 = core.num.U32.to_be_bytes run_count := by
        apply Subtype.ext
        exact a2_post
      simp [encodedStationBytes, encodedStationHeaderBytes, s_post, s1_post, s2_post,
        Array.to_slice, aExact, a1Exact, a2Exact, runCountExact,
        List.append_assoc]
  · rename_i atEnd
    simp only [Slice.len_val] at atEnd
    exact (atEnd hasStation).elim

/-- The generated outer loop emits every remaining station block and threads
    the flat-run cursor between blocks. -/
theorem PureDecoded.encodeStations_exact
    (iter : core.slice.iter.Iter (Std.U32 × Std.U64))
    (runs : alloc.vec.Vec FlatRun) (out : alloc.vec.Vec Std.U8)
    (cursor : Std.Usize)
    (stationCursor : iter.i ≤ iter.slice.val.length)
    (runCursor : cursor.val ≤ runs.val.length)
    (capacity : out.val.length +
        (encodedStations (iter.slice.val.drop iter.i)
          (runs.val.drop cursor.val)).length ≤ Std.Usize.max) :
    PureDecoded.encode_loop0 iter runs out cursor
      ⦃ result => result.val = out.val ++
        encodedStations (iter.slice.val.drop iter.i)
          (runs.val.drop cursor.val) ⦄ := by
  unfold PureDecoded.encode_loop0
  let target := out.val ++ encodedStations (iter.slice.val.drop iter.i)
    (runs.val.drop cursor.val)
  apply loop.spec_decr_nat
    (measure := fun state : core.slice.iter.Iter (Std.U32 × Std.U64) ×
        alloc.vec.Vec Std.U8 × Std.Usize =>
      state.1.slice.val.length - state.1.i)
    (inv := fun state =>
      state.1.i ≤ state.1.slice.val.length ∧
        state.2.2.val ≤ runs.val.length ∧
        state.1.slice = iter.slice ∧
        state.2.1.val ++
            encodedStations (state.1.slice.val.drop state.1.i)
              (runs.val.drop state.2.2.val) = target ∧
        state.2.1.val.length +
            (encodedStations (state.1.slice.val.drop state.1.i)
              (runs.val.drop state.2.2.val)).length ≤ Std.Usize.max)
    (post := fun result => result.val = target)
    (body := fun state => PureDecoded.encode_loop0.body runs state.1
      state.2.1 state.2.2)
    (x := (iter, out, cursor))
  · intro state invariant
    rcases state with ⟨nextIter, nextOut, nextCursor⟩
    simp only at invariant ⊢
    by_cases hasStation : nextIter.i < nextIter.slice.val.length
    · rcases stationEq : nextIter.slice.val[nextIter.i] with
        ⟨station, floor⟩
      have remainingStep :
          encodedStations (nextIter.slice.val.drop nextIter.i)
              (runs.val.drop nextCursor.val) =
            encodedStationBytes station floor
                (runs.val.drop nextCursor.val) ++
              encodedStations (nextIter.slice.val.drop (nextIter.i + 1))
                ((runs.val.drop nextCursor.val).drop
                  (stationRunLength station
                    (runs.val.drop nextCursor.val))) := by
        rw [List.drop_eq_getElem_cons hasStation, stationEq]
        rfl
      have stationCapacity : nextOut.val.length +
          (encodedStationBytes station floor
            (runs.val.drop nextCursor.val)).length ≤ Std.Usize.max := by
        have allCapacity := invariant.2.2.2.2
        rw [remainingStep, List.length_append] at allCapacity
        omega
      step with (PureDecoded.encodeStationStep_exact runs nextIter nextOut
        nextCursor station floor hasStation stationEq invariant.2.1
        stationCapacity)
      rename_i afterOut afterCursor flow
      rw [r_post1]
      constructor
      · rw [r_post2, r_post3]
        omega
      · constructor
        · change afterCursor.val ≤ runs.val.length
          have blockBound := stationRunLength_le station
              (runs.val.drop nextCursor.val)
          simp only [List.length_drop] at blockBound
          have combined := Nat.add_le_of_le_sub invariant.2.1 blockBound
          omega
        · constructor
          · exact r_post2.trans invariant.2.2.1
          · have runSuffix : runs.val.drop afterCursor.val =
                (runs.val.drop nextCursor.val).drop
                  (stationRunLength station
                    (runs.val.drop nextCursor.val)) := by
                rw [r_post4, List.drop_drop]
            have stationSuffix : r.slice.val.drop r.i =
                nextIter.slice.val.drop (nextIter.i + 1) := by
              rw [r_post2, r_post3]
            constructor
            · rw [r_post5, stationSuffix, runSuffix]
              rw [List.append_assoc, ← remainingStep]
              exact invariant.2.2.2.1
            · constructor
              · rw [r_post5, stationSuffix, runSuffix, List.length_append]
                have allCapacity := invariant.2.2.2.2
                rw [remainingStep, List.length_append] at allCapacity
                simpa [Nat.add_assoc] using allCapacity
              · rw [r_post2, r_post3]
                omega
    · have atEnd : nextIter.i = nextIter.slice.val.length := by omega
      unfold PureDecoded.encode_loop0.body
        core.slice.iter.IteratorSliceIter.next
      simp [atEnd]
      have noStations : nextIter.slice.val.drop nextIter.i = [] := by
        simp [atEnd]
      rw [noStations, encodedStations] at invariant
      simpa using invariant.2.2.2.1
  · exact ⟨stationCursor, runCursor, rfl, rfl, capacity⟩

/-- The generated encoder emits the complete V1 spelling represented by its
    flat decoder value. -/
theorem PureDecoded.encode_exact (decoded : PureDecoded)
    (capacity : (encodedFrameBytes decoded).length ≤ Std.Usize.max) :
    decoded.encode ⦃ out => out.val = encodedFrameBytes decoded ⦄ := by
  unfold PureDecoded.encode
  step with
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec
  step with (countDefaultExact (alloc.vec.Vec.len decoded.stations)
    out out_post1 out_post2)
  have stationCountExact : station_count =
      countWord decoded.stations.val.length := by
    rw [station_count_post]
    simp [alloc.vec.Vec.len]
  step with alloc.vec.Vec.push_spec
  · simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new,
      List.length_nil]
    have bound := Usize.cMax_bound_concrete
    omega
  step*
  have headerWithin : out1.val.length + s.val.length ≤ Std.Usize.max := by
    have out1Length : out1.val.length = 1 := by
      rw [out1_post]
      simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
    have sLength : s.val.length = 4 := by
      rw [s_post]
      simp [Array.to_slice]
    rw [out1Length, sLength]
    unfold encodedFrameBytes at capacity
    simp only [List.length_cons, List.length_append, Array.length_eq] at capacity
    scalar_tac
  step with (MinervaExtract.ByteVec.extendFromSlice_exact out1 s headerWithin)
  step with SharedAVec.into_iter.spec
  have prefixExact : out2.val = HAVE_SET_WIRE_V1 ::
      (core.num.U32.to_be_bytes
        (countWord decoded.stations.val.length)).val := by
    rw [out2_post, out1_post]
    have countArrayExact : a = core.num.U32.to_be_bytes station_count := by
      apply Subtype.ext
      exact a_post
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, s_post,
      Array.to_slice, countArrayExact, stationCountExact]
  have loopCapacity : out2.val.length +
      (encodedStations iter.slice.val decoded.runs.val).length ≤
        Std.Usize.max := by
    rw [iter_post1, prefixExact]
    unfold encodedFrameBytes at capacity
    simpa only [List.length_cons, List.length_append, Array.length_eq]
      using capacity
  step with (PureDecoded.encodeStations_exact iter decoded.runs out2 0#usize
    (by rw [iter_post2]; simp) (by simp) (by
      simpa [iter_post2] using loopCapacity))
  rw [out_post, prefixExact]
  simp [encodedFrameBytes, iter_post1, iter_post2]

/-- info: 'pure.encodedRuns_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.encodedRuns_append

/-- info: 'pure.stationRunLength_zero_of_all_different' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.stationRunLength_zero_of_all_different

/-- info: 'pure.stationRunLength_append_of_all_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.stationRunLength_append_of_all_same

/-- info: 'pure.countWord_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.countWord_val

/-- info: 'pure.countWord_u32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pure.countWord_u32

/-- info: 'pure.encodedStationHeaderBytes_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.encodedStationHeaderBytes_length

/-- info: 'pure.encodedRuns_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.encodedRuns_length

/-- info: 'pure.encodedStationBytes_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.encodedStationBytes_length

/-- info: 'pure.PureDecoded.encodeRuns_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.PureDecoded.encodeRuns_exact

/-- info: 'pure.PureDecoded.encodeStationEnd_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.PureDecoded.encodeStationEnd_exact

/-- info: 'pure.PureDecoded.encodeStations_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.PureDecoded.encodeStations_exact

/-- info: 'pure.PureDecoded.encode_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.PureDecoded.encode_exact

/-- info: 'pure.PureDecoded.encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.PureDecoded.encode

end pure

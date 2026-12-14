/- Generated maximal-run planning and emission agree on canonical station rows. -/
import ScalarSaturation
import Station.Proofs

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Station.Encoder

abbrev Counter := Std.U64
abbrev SetModel := alloc.collections.btree.set.BTreeSet Counter Global
abbrev WireRun := Counter × Counter

/-- Whether `dot` starts a run after the previously visited counter. -/
def startsRun : Option Counter → Counter → Nat
  | none, _ => 1
  | some previous, dot => if dot.val = previous.val + 1 then 0 else 1

/-- Number of run starts in an iterator suffix. -/
def runStarts : Option Counter → List Counter → Nat
  | _, [] => 0
  | previous, dot :: rest =>
      startsRun previous dot + runStarts (some dot) rest

/-- Run starts cannot outnumber visited counters. -/
theorem runStarts_le_length (previous : Option Counter)
    (entries : List Counter) : runStarts previous entries ≤ entries.length := by
  induction entries generalizing previous with
  | nil => simp [runStarts]
  | cons dot rest ih =>
      have tail := ih (some dot)
      have head : startsRun previous dot ≤ 1 := by
        unfold startsRun
        cases previous with
        | none => exact Nat.le_refl 1
        | some previous =>
            by_cases consecutive : dot.val = previous.val + 1 <;>
              simp [consecutive]
      simpa [runStarts, Nat.add_comm] using Nat.add_le_add head tail

private theorem saturating_succ_val (count : Std.Usize)
    (within : count.val < Std.Usize.max) :
    (core.num.Usize.saturating_add count 1#usize).val = count.val + 1 := by
  apply MinervaExtract.ScalarSaturation.usize_saturating_add_exact
  simpa using within

private theorem count_body_nil (previous : Option Counter) (count : Std.Usize) :
    minerva.metis.dot_set.wire.runs.maximal_run_count_loop.body
        ({ remaining := [] } : alloc.collections.btree.set.Iter Counter)
        previous count = ok (.done count) := by
  simp [minerva.metis.dot_set.wire.runs.maximal_run_count_loop.body,
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]

private theorem count_body_cons (previous : Option Counter) (count : Std.Usize)
    (dot : Counter) (rest : List Counter) :
    minerva.metis.dot_set.wire.runs.maximal_run_count_loop.body
        ({ remaining := dot :: rest } : alloc.collections.btree.set.Iter Counter)
        previous count =
      ok (.cont
        (({ remaining := rest } : alloc.collections.btree.set.Iter Counter),
          some dot,
          if startsRun previous dot = 1 then
            core.num.Usize.saturating_add count 1#usize
          else count)) := by
  unfold minerva.metis.dot_set.wire.runs.maximal_run_count_loop.body startsRun
  simp only [
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    bind_tc_ok]
  cases previous with
  | none =>
      simp [lift]
  | some previous =>
      generalize checkedEq : U64.checked_add previous 1#u64 = checked
      have checkedSpec := U64.checked_add_bv_spec previous 1#u64
      rw [checkedEq] at checkedSpec
      cases checked with
      | none =>
          have different : dot.val ≠ previous.val + 1 := by
            intro equal
            have previousBound : previous.val ≤ Std.U64.max := by scalar_tac
            have dotBound := dot.hBounds
            simp at checkedSpec
            simp only [U64.max, U64.numBits, UScalarTy.numBits] at checkedSpec previousBound dotBound
            omega
          simp [checkedEq, different, lift]
      | some next =>
          rcases checkedSpec with ⟨_, nextValue, _⟩
          have nextValue' : next.val = previous.val + 1 := by
            simpa using nextValue
          by_cases consecutive : dot.val = previous.val + 1
          · have same : next = dot := UScalar.eq_of_val_eq
              (nextValue'.trans consecutive.symm)
            subst next
            simp [checkedEq, consecutive, lift]
          · have different : next ≠ dot := by
              intro same
              have sameValue := congrArg UScalar.val same
              exact consecutive (sameValue.symm.trans nextValue')
            have differentValue : next.val ≠ dot.val := by
              intro equal
              exact different (UScalar.eq_of_val_eq equal)
            simp [checkedEq, consecutive, differentValue, lift]

private theorem maximal_run_count_loop_spec
    (iter : alloc.collections.btree.set.Iter Counter)
    (previous : Option Counter) (count : Std.Usize)
    (within : count.val + iter.remaining.length ≤ Std.Usize.max) :
    minerva.metis.dot_set.wire.runs.maximal_run_count_loop iter previous count
      ⦃ result => result.val = count.val + runStarts previous iter.remaining ⦄ := by
  unfold minerva.metis.dot_set.wire.runs.maximal_run_count_loop
  let target := count.val + runStarts previous iter.remaining
  apply loop.spec_decr_nat
    (measure := fun state => state.1.remaining.length)
    (inv := fun state =>
      state.2.2.val + runStarts state.2.1 state.1.remaining = target ∧
        state.2.2.val + state.1.remaining.length ≤ Std.Usize.max)
    (post := fun result => result.val = target)
    (body := fun state =>
      minerva.metis.dot_set.wire.runs.maximal_run_count_loop.body
        state.1 state.2.1 state.2.2)
    (x := (iter, previous, count))
  · intro state invariant
    rcases state with ⟨⟨entries⟩, nextPrevious, nextCount⟩
    cases entries with
    | nil =>
        rw [count_body_nil]
        simpa [runStarts] using invariant.1
    | cons dot rest =>
        have countWithin : nextCount.val < Std.Usize.max := by
          simp only [List.length_cons] at invariant
          omega
        rw [count_body_cons nextPrevious nextCount dot rest]
        by_cases starts : startsRun nextPrevious dot = 1
        · simp only [starts, if_true]
          constructor
          · constructor
            · rw [saturating_succ_val nextCount countWithin]
              simp only [runStarts, starts] at invariant ⊢
              omega
            · rw [saturating_succ_val nextCount countWithin]
              simp only [List.length_cons] at invariant ⊢
              omega
          · simp only [List.length_cons]
            omega
        · have zero : startsRun nextPrevious dot = 0 := by
            cases nextPrevious with
            | none => simp [startsRun] at starts
            | some previous =>
                by_cases consecutive : dot.val = previous.val + 1 <;>
                  simp [startsRun, consecutive] at starts ⊢
          simp only [starts, if_false]
          constructor
          · constructor
            · simpa [runStarts, zero, target] using invariant.1
            · simp only [List.length_cons] at invariant ⊢
              omega
          · simp only [List.length_cons]
            omega
  · constructor
    · rfl
    · exact within

/-- The allocation-free preflight counts the run starts in the held ordered set. -/
theorem maximal_run_count_exact (above : SetModel)
    (within : above.entries.length ≤ Std.Usize.max) :
    minerva.metis.dot_set.wire.runs.maximal_run_count above
      ⦃ result => result.val = runStarts none above.entries ⦄ := by
  unfold minerva.metis.dot_set.wire.runs.maximal_run_count
    SharedABTreeSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  simp only [bind_tc_ok]
  simpa using (maximal_run_count_loop_spec
    ({ remaining := above.entries } : alloc.collections.btree.set.Iter Counter)
    none 0#usize (by simpa using within))

/-- One resident run is pending exactly when the emitter cursor is occupied. -/
def activeRun : Option WireRun → Nat
  | none => 0
  | some _ => 1

/-- The emitter cursor ends at the previously visited counter. -/
def CursorValid : Option Counter → Option WireRun → Prop
  | none, none => True
  | some previous, some (start, len) =>
      0 < start.val ∧ 0 < len.val ∧ start.val + len.val = previous.val + 1
  | _, _ => False

/-- Remaining counters are strictly ordered after the cursor. -/
def OrderedFrom : Option Counter → List Counter → Prop
  | none, entries => Station.Ordered entries
  | some previous, entries =>
      (∀ counter ∈ entries, previous.val < counter.val) ∧
        Station.Ordered entries

/-- Every exception counter is positive. -/
def Positive (entries : List Counter) : Prop :=
  ∀ counter ∈ entries, 0 < counter.val

/-- Visiting the head advances the ordering cursor and preserves the suffix. -/
theorem orderedFrom_tail (previous : Option Counter) (dot : Counter)
    (rest : List Counter) (ordered : OrderedFrom previous (dot :: rest)) :
    OrderedFrom (some dot) rest := by
  unfold OrderedFrom at ordered ⊢
  cases previous with
  | none =>
      simp only [Station.Ordered, List.pairwise_cons] at ordered
      exact ordered
  | some previous =>
      simp only [Station.Ordered, List.pairwise_cons] at ordered ⊢
      exact ordered.2

/-- Positivity exposes the visited head counter. -/
theorem positive_head (dot : Counter) (rest : List Counter)
    (positive : Positive (dot :: rest)) : 0 < dot.val :=
  positive dot (by simp)

/-- Positivity is preserved by dropping the visited counter. -/
theorem positive_tail (dot : Counter) (rest : List Counter)
    (positive : Positive (dot :: rest)) : Positive rest := by
  intro counter member
  exact positive counter (by simp [member])

/-- A populated cursor precedes the next visited counter. -/
theorem orderedFrom_head (previous : Counter) (dot : Counter)
    (rest : List Counter) (ordered : OrderedFrom (some previous) (dot :: rest)) :
    previous.val < dot.val :=
  ordered.1 dot (by simp)

private theorem runs_body_nil (runs : alloc.vec.Vec WireRun)
    (current : Option WireRun) :
    minerva.metis.dot_set.wire.runs.maximal_runs_loop.body
        ({ remaining := [] } : alloc.collections.btree.set.Iter Counter)
        runs current = ok (.done (runs, current)) := by
  simp [minerva.metis.dot_set.wire.runs.maximal_runs_loop.body,
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]

private theorem maximal_runs_loop_spec
    (iter : alloc.collections.btree.set.Iter Counter)
    (runs : alloc.vec.Vec WireRun) (current : Option WireRun)
    (previous : Option Counter)
    (cursorValid : CursorValid previous current)
    (ordered : OrderedFrom previous iter.remaining)
    (positive : Positive iter.remaining)
    (within : runs.val.length + activeRun current +
      runStarts previous iter.remaining ≤ Std.Usize.max) :
    minerva.metis.dot_set.wire.runs.maximal_runs_loop iter runs current
      ⦃ result => result.1.val.length + activeRun result.2 =
        runs.val.length + activeRun current +
          runStarts previous iter.remaining ⦄ := by
  unfold minerva.metis.dot_set.wire.runs.maximal_runs_loop
  let target := runs.val.length + activeRun current +
    runStarts previous iter.remaining
  apply loop.spec_decr_nat
    (measure := fun state => state.1.remaining.length)
    (inv := fun state =>
      ∃ cursorPrevious,
        state.2.1.val.length + activeRun state.2.2 +
            runStarts cursorPrevious state.1.remaining = target ∧
          CursorValid cursorPrevious state.2.2 ∧
          OrderedFrom cursorPrevious state.1.remaining ∧
          Positive state.1.remaining ∧
          state.2.1.val.length + activeRun state.2.2 +
            runStarts cursorPrevious state.1.remaining ≤ Std.Usize.max)
    (post := fun result =>
      result.1.val.length + activeRun result.2 = target)
    (body := fun state =>
      minerva.metis.dot_set.wire.runs.maximal_runs_loop.body
        state.1 state.2.1 state.2.2)
    (x := (iter, runs, current))
  · intro state invariant
    rcases state with ⟨⟨entries⟩, nextRuns, nextCurrent⟩
    rcases invariant with
      ⟨nextPrevious, counted, nextCursorValid, nextOrdered, nextPositive,
        nextWithin⟩
    cases entries with
    | nil =>
        rw [runs_body_nil]
        simpa [runStarts] using counted
    | cons dot rest =>
        have dotPositive := positive_head dot rest nextPositive
        have restPositive := positive_tail dot rest nextPositive
        have restOrdered := orderedFrom_tail _ dot rest nextOrdered
        unfold minerva.metis.dot_set.wire.runs.maximal_runs_loop.body
        simp only [
          alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
          bind_tc_ok]
        cases nextPrevious with
        | none =>
            cases nextCurrent with
            | none =>
                simp only
                constructor
                · refine ⟨some dot, ?_, ?_, restOrdered, restPositive, ?_⟩
                  · simp only [activeRun, runStarts, startsRun] at counted ⊢
                    omega
                  · simp [CursorValid, dotPositive]
                  · simp only [activeRun, runStarts, startsRun] at nextWithin ⊢
                    omega
                · simp
            | some run => simp [CursorValid] at nextCursorValid
        | some previous =>
            cases nextCurrent with
            | none => simp [CursorValid] at nextCursorValid
            | some run =>
              rcases run with ⟨start, len⟩
              simp only [CursorValid] at nextCursorValid
              rcases nextCursorValid with ⟨startPositive, lenPositive, endpoint⟩
              have dotAfter := orderedFrom_head previous dot rest nextOrdered
              generalize checkedEq : U64.checked_add start len = checked
              have checkedSpec := U64.checked_add_bv_spec start len
              rw [checkedEq] at checkedSpec
              cases checked with
              | none =>
                  simp only at checkedSpec
                  have dotBound : dot.val ≤ Std.U64.max := by scalar_tac
                  omega
              | some endpointWord =>
                  rcases checkedSpec with ⟨_, endpointValue, _⟩
                  have endpointValue' : endpointWord.val = previous.val + 1 := by
                    omega
                  by_cases continues : endpointWord = dot
                  · have consecutive : dot.val = previous.val + 1 := by
                      simpa [continues] using endpointValue'
                    have lenWithin : len.val + 1 ≤ Std.U64.max := by
                      have dotBound : dot.val ≤ Std.U64.max := by scalar_tac
                      omega
                    simp [checkedEq, continues, lift]
                    step with (U64.add_bv_spec
                      (x := len) (y := 1#u64) lenWithin)
                    constructor
                    · refine ⟨some dot, ?_, ?_, restOrdered, restPositive, ?_⟩
                      · simp only [runStarts, startsRun, consecutive, if_true,
                          activeRun] at counted ⊢
                        omega
                      · simp only [CursorValid]
                        constructor
                        · exact startPositive
                        constructor
                        · scalar_tac
                        · omega
                      · simp only [runStarts, startsRun, consecutive, if_true,
                          activeRun] at nextWithin ⊢
                        omega
                    · simp
                  · have separated : dot.val ≠ previous.val + 1 := by
                      intro consecutive
                      apply continues
                      apply UScalar.eq_of_val_eq
                      omega
                    have pushWithin : nextRuns.val.length < Std.Usize.max := by
                      simp only [runStarts, startsRun, separated, if_false,
                        activeRun] at nextWithin
                      omega
                    simp [checkedEq, continues, lift]
                    step with (alloc.vec.Vec.push_spec nextRuns (start, len)
                      pushWithin)
                    rename_i runs1
                    have runs1Value : runs1.val =
                        nextRuns.val ++ [(start, len)] := by assumption
                    constructor
                    · refine ⟨some dot, ?_, ?_, restOrdered, restPositive, ?_⟩
                      · simp only [runs1Value, List.length_append,
                          List.length_singleton, runStarts, startsRun, separated,
                          if_false, activeRun] at counted ⊢
                        omega
                      · simp [CursorValid, dotPositive]
                      · simp only [runs1Value, List.length_append,
                          List.length_singleton, runStarts, startsRun, separated,
                          if_false, activeRun] at nextWithin ⊢
                        omega
                    · simp
  · exact ⟨previous, rfl, cursorValid, ordered, positive, within⟩

/-- The allocating emitter produces exactly one record per canonical run start. -/
theorem maximal_runs_length_exact (above : SetModel)
    (ordered : Station.Ordered above.entries)
    (positive : Positive above.entries)
    (within : above.entries.length ≤ Std.Usize.max) :
    minerva.metis.dot_set.wire.runs.maximal_runs above
      ⦃ runs => runs.val.length = runStarts none above.entries ⦄ := by
  unfold minerva.metis.dot_set.wire.runs.maximal_runs
    SharedABTreeSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  simp only [bind_tc_ok]
  have startsWithin : runStarts none above.entries ≤ Std.Usize.max :=
    (runStarts_le_length none above.entries).trans within
  step with (maximal_runs_loop_spec
    ({ remaining := above.entries } : alloc.collections.btree.set.Iter Counter)
    (alloc.vec.Vec.new WireRun) none none (by simp [CursorValid])
    (by simpa [OrderedFrom] using ordered) positive (by
      simpa [activeRun] using startsWithin))
  let emitted := runs
  have emittedPost : emitted.val.length + activeRun current =
      runStarts none above.entries := by
    simpa [emitted, activeRun] using runs_post
  cases current with
  | none =>
      simpa [activeRun] using emittedPost
  | some run =>
      have pushWithin : emitted.val.length < Std.Usize.max := by
        simp only [activeRun] at emittedPost
        omega
      step with (alloc.vec.Vec.push_spec emitted run pushWithin)
      simp only [runs_post, List.length_append, List.length_singleton,
        activeRun] at emittedPost ⊢
      omega

/-- The preflight and emitter independently compute the same canonical run count. -/
theorem maximal_run_passes_agree (above : SetModel)
    (ordered : Station.Ordered above.entries)
    (positive : Positive above.entries)
    (within : above.entries.length ≤ Std.Usize.max) :
    minerva.metis.dot_set.wire.runs.maximal_run_count above ⦃ count =>
      minerva.metis.dot_set.wire.runs.maximal_runs above ⦃ runs =>
        count.val = runs.val.length ⦄ ⦄ := by
  step with (maximal_run_count_exact above within)
  step with (maximal_runs_length_exact above ordered positive within)
  omega

end Station.Encoder

/-! The generated run theorems have no opaque dependencies. -/

/-- info: 'Station.Encoder.runStarts_le_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms Station.Encoder.runStarts_le_length

/-- info: 'Station.Encoder.orderedFrom_tail' depends on axioms: [propext] -/
#guard_msgs in #print axioms Station.Encoder.orderedFrom_tail

/-- info: 'Station.Encoder.positive_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms Station.Encoder.positive_head

/-- info: 'Station.Encoder.positive_tail' depends on axioms: [propext] -/
#guard_msgs in #print axioms Station.Encoder.positive_tail

/-- info: 'Station.Encoder.orderedFrom_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms Station.Encoder.orderedFrom_head

/-- info: 'Station.Encoder.maximal_run_count_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.Encoder.maximal_run_count_exact

/-- info: 'Station.Encoder.maximal_runs_length_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.Encoder.maximal_runs_length_exact

/-- info: 'Station.Encoder.maximal_run_passes_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.Encoder.maximal_run_passes_agree

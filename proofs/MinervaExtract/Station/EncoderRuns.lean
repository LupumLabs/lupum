/- Canonical content of the generated maximal-run emitter. -/
import Station.Encoder
import Station.Normalize
import Span.Extensionality
import Pure.CanonicalWire
import ListChain

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva
open MinervaExtract.CanonicalRows

namespace Station.EncoderRuns

abbrev Counter := Std.U64
abbrev SetModel := alloc.collections.btree.set.BTreeSet Counter Global
abbrev WireRun := Counter × Counter

/-- The natural-number view of one generated wire run. -/
def value (run : WireRun) : MinervaExtract.CanonicalRows.WireRun where
  start := run.1.val
  len := run.2.val

/-- Exceptional dots denoted by one generated wire run. -/
def dots (run : WireRun) : Finset Nat :=
  Finset.Icc run.1.val (run.1.val + run.2.val - 1)

/-- Exceptional dots denoted by a generated run list. -/
def allDots : List WireRun → Finset Nat
  | [] => ∅
  | run :: rest => dots run ∪ allDots rest

@[simp]
private theorem allDots_append (left right : List WireRun) :
    allDots (left ++ right) = allDots left ∪ allDots right := by
  induction left with
  | nil => simp [allDots]
  | cons run rest ih => simp [allDots, ih, Finset.union_assoc]

/-- Generated runs are positive, bounded, and maximally separated. -/
def Canonical (runs : List WireRun) : Prop :=
  (∀ run ∈ runs, (value run).Valid Std.U64.max) ∧
    runs.IsChain fun left right =>
      left.1.val + left.2.val < right.1.val

/-- Refine valid generated runs into the bounded canonical carrier. -/
def refinedRuns (runs : List WireRun)
    (valid : ∀ run ∈ runs, (value run).Valid Std.U64.max) :
    List (Run Std.U64.max) :=
  runs.pmap
    (P := fun run => (value run).Valid Std.U64.max)
    (fun run runValid =>
      ⟨(value run).toClosed, WireRun.toClosed_valid runValid⟩)
    valid

private theorem refinedRuns_toWire (runs : List WireRun)
    (valid : ∀ run ∈ runs, (value run).Valid Std.U64.max) :
    (refinedRuns runs valid).map Run.toWire = runs.map value := by
  unfold refinedRuns
  rw [List.map_pmap]
  calc
    runs.pmap
        (fun run runValid =>
          Run.toWire ⟨(value run).toClosed,
            WireRun.toClosed_valid runValid⟩) valid =
      runs.pmap (fun run _ => value run) valid := by
        apply List.pmap_congr_left
        intro run _ runValid _
        exact WireRun.toWire_toClosed runValid
    _ = runs.map value := List.pmap_eq_map _

private theorem refinedRuns_chain (runs : List WireRun)
    (canonical : Canonical runs) :
    (refinedRuns runs canonical.1).IsChain Run.Separated := by
  unfold refinedRuns
  apply MinervaExtract.ListChain.pmap
    (R := fun left right : WireRun =>
      left.1.val + left.2.val < right.1.val)
    (S := Run.Separated)
  · intro left right leftValid _rightValid separated
    unfold Run.Separated
    simp only [value, WireRun.toClosed]
    have lenPositive : 1 ≤ left.2.val := leftValid.2.1
    omega
  · exact canonical.2

private theorem exceptionDots_refinedRuns (runs : List WireRun)
    (valid : ∀ run ∈ runs, (value run).Valid Std.U64.max) :
    Row.exceptionDots (refinedRuns runs valid) = allDots runs := by
  induction runs with
  | nil => simp [refinedRuns, Row.exceptionDots, allDots]
  | cons run runs ih =>
      have runValid := valid run (by simp)
      have runDots : (value run).toClosed.dots = dots run := by
        have lenPositive : 1 ≤ run.2.val := runValid.2.1
        ext dot
        simp only [value, WireRun.toClosed, ClosedRun.dots, dots,
          Finset.mem_Icc]
        omega
      simp only [refinedRuns, List.pmap_cons, Row.exceptionDots, allDots]
      rw [runDots]
      apply congrArg (dots run ∪ ·)
      simpa only [refinedRuns] using ih (fun member memberIn =>
          valid member (by simp [memberIn]))

private def word (value : Nat) (within : value ≤ Std.U64.max) : Std.U64 :=
  UScalar.ofNatCore value (by
    simp only [Std.U64.max, Std.U64.numBits, UScalarTy.numBits] at within ⊢
    omega)

@[simp]
private theorem word_val (value : Nat) (within : value ≤ Std.U64.max) :
    (word value within).val = value := by
  exact UScalar.ofNatCore_val_eq _

/-- The concrete machine-word spelling of a proof-side canonical run. -/
def wireRunOf (run : Run Std.U64.max) : WireRun :=
  (word run.toWire.start (by
      exact run.toWire_valid.2.2.1),
    word run.toWire.len (by
      have valid := run.property
      simp only [ClosedRun.Valid] at valid
      change run.val.hi + 1 - run.val.lo ≤ Std.U64.max
      omega))

/-- The unique concrete wire spelling of a proof-side canonical row. -/
def wireRuns (row : Row Std.U64.max) : List WireRun :=
  row.runs.map wireRunOf

/-- Attach one station identity to every concrete run. -/
def flatRuns (station : Std.U32) (runs : List WireRun) :
    List pure.FlatRun :=
  runs.map fun run => (station, run)

@[simp]
theorem flatRuns_length (station : Std.U32) (runs : List WireRun) :
    (flatRuns station runs).length = runs.length := by
  simp [flatRuns]

/-- Concrete run spelling preserves the typed row's scalar values. -/
theorem flatRunValues_wireRuns (station : Std.U32)
    (row : Row Std.U64.max) :
    pure.flatRunValues (flatRuns station (wireRuns row)) =
      row.runs.map fun run =>
        (station.val, run.toWire.start, run.toWire.len) := by
  simp [pure.flatRunValues, flatRuns, wireRuns, List.map_map, wireRunOf]

/-- Concrete run spelling preserves the typed row's exact cost. -/
theorem flatRuns_wireRuns_cost (station : Std.U32)
    (row : Row Std.U64.max) :
    pure.blockCost (flatRuns station (wireRuns row)) = Row.cost row.runs := by
  unfold pure.blockCost flatRuns wireRuns
  rw [Row.cost_eq_sum]
  simp only [List.map_map, Function.comp_def, wireRunOf, Run.toWire_len,
    word_val]

/-- The station encoder and semantic frame use one flat run spelling. -/
theorem canonicalStationRow_wireRuns (station : Std.U32)
    (state : Station.State) (canonical : Station.Canonical state) :
    pure.CanonicalStationRow.wireRuns
        (Station.canonicalStationRow station state canonical) =
      (wireRuns (Station.canonicalRow state canonical)).map fun run =>
        (station, run) := by
  unfold pure.CanonicalStationRow.wireRuns
    Station.canonicalStationRow wireRuns
  simp only [List.map_map]
  apply List.map_congr_left
  intro run _member
  refine Prod.ext rfl ?_
  apply Prod.ext
  · apply UScalar.eq_of_val_eq
    simp [wireRunOf]
  · apply UScalar.eq_of_val_eq
    simp [wireRunOf]

@[simp]
theorem value_wireRunOf (run : Run Std.U64.max) :
    value (wireRunOf run) = run.toWire := by
  simp [wireRunOf, value]

private theorem map_value_injective : Function.Injective (List.map value) := by
  apply List.map_injective_iff.mpr
  rintro ⟨runStart, runLength⟩ ⟨otherStart, otherLength⟩ equal
  simp only [value, WireRun.mk.injEq] at equal
  exact Prod.ext
    (UScalar.eq_of_val_eq equal.1)
    (UScalar.eq_of_val_eq equal.2)

private theorem wireRuns_values (row : Row Std.U64.max) :
    (wireRuns row).map value = row.runs.map Run.toWire := by
  simp [wireRuns, List.map_map, Function.comp_def]

/-- The pending run is logically the final emitted run. -/
def finish (runs : List WireRun) : Option WireRun → List WireRun
  | none => runs
  | some current => runs ++ [current]

/-- Remaining ordered counters as a finite exceptional set. -/
def counterDots (entries : List Counter) : Finset Nat :=
  (entries.map UScalar.val).toFinset

@[simp]
private theorem dots_singleton (dot : Counter) :
    dots (dot, 1#u64) = {dot.val} := by
  ext value
  simp [dots]

@[simp]
private theorem allDots_singleton (run : WireRun) :
    allDots [run] = dots run := by
  simp [allDots]

private theorem dots_extend (start len nextLen dot : Counter)
    (nextLenExact : nextLen.val = len.val + 1)
    (dotExact : dot.val = start.val + len.val) :
    dots (start, nextLen) = dots (start, len) ∪ {dot.val} := by
  ext value
  simp only [dots, Finset.mem_Icc, Finset.mem_union,
    Finset.mem_singleton]
  rw [nextLenExact, dotExact]
  constructor <;> omega

private theorem value_valid_of_cursor {previous start len : Counter}
    (cursor : Station.Encoder.CursorValid (some previous) (some (start, len))) :
    (value (start, len)).Valid Std.U64.max := by
  simp only [Station.Encoder.CursorValid] at cursor
  simp only [value, MinervaExtract.CanonicalRows.WireRun.Valid]
  have previousBound : previous.val ≤ Std.U64.max := by scalar_tac
  omega

private theorem canonical_nil : Canonical ([] : List WireRun) := by
  simp [Canonical]

private theorem canonical_first (dot : Counter) (positive : 0 < dot.val) :
    Canonical [(dot, 1#u64)] := by
  constructor
  · intro run member
    simp only [List.mem_singleton] at member
    subst run
    simp [value, MinervaExtract.CanonicalRows.WireRun.Valid]
    scalar_tac
  · exact .singleton _

private theorem canonical_extend_last
    (runs : List WireRun) (start len nextLen : Counter)
    (canonical : Canonical (runs ++ [(start, len)]))
    (nextValid : (value (start, nextLen)).Valid Std.U64.max) :
    Canonical (runs ++ [(start, nextLen)]) := by
  rcases canonical with ⟨valid, chain⟩
  constructor
  · intro run member
    rw [List.mem_append, List.mem_singleton] at member
    rcases member with inRuns | rfl
    · exact valid run (List.mem_append_left _ inRuns)
    · exact nextValid
  · rw [List.isChain_append] at chain ⊢
    refine ⟨chain.1, .singleton _, ?_⟩
    intro previous previousLast current currentHead
    simp at currentHead
    subst current
    have oldBoundary := chain.2.2 previous previousLast (start, len) (by simp)
    exact oldBoundary

private theorem canonical_append_singleton
    (runs : List WireRun) (current next : WireRun)
    (canonical : Canonical (runs ++ [current]))
    (nextValid : (value next).Valid Std.U64.max)
    (separated : current.1.val + current.2.val < next.1.val) :
    Canonical ((runs ++ [current]) ++ [next]) := by
  rcases canonical with ⟨valid, chain⟩
  constructor
  · intro run member
    rw [List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact valid run old
    · exact nextValid
  · apply chain.append (.singleton next)
    intro previous previousLast following followingHead
    simp at previousLast followingHead
    subst previous
    subst following
    exact separated

private theorem maximal_runs_loop_content
    (iter : alloc.collections.btree.set.Iter Counter)
    (ordered : Station.Encoder.OrderedFrom none iter.remaining)
    (positive : Station.Encoder.Positive iter.remaining)
    (within : iter.remaining.length ≤ Std.Usize.max) :
    minerva.metis.dot_set.wire.runs.maximal_runs_loop iter
        (alloc.vec.Vec.new WireRun) none
      ⦃ result =>
        Canonical (finish result.1.val result.2) ∧
          allDots (finish result.1.val result.2) =
            counterDots iter.remaining ∧
          result.1.val.length + Station.Encoder.activeRun result.2 ≤
            Std.Usize.max ⦄ := by
  unfold minerva.metis.dot_set.wire.runs.maximal_runs_loop
  let target := counterDots iter.remaining
  apply loop.spec_decr_nat
    (measure := fun state => state.1.remaining.length)
    (inv := fun state =>
      ∃ previous,
        Station.Encoder.CursorValid previous state.2.2 ∧
          (previous = none → state.2.1.val = []) ∧
          Station.Encoder.OrderedFrom previous state.1.remaining ∧
          Station.Encoder.Positive state.1.remaining ∧
          Canonical (finish state.2.1.val state.2.2) ∧
          allDots (finish state.2.1.val state.2.2) ∪
              counterDots state.1.remaining = target ∧
          state.2.1.val.length + Station.Encoder.activeRun state.2.2 +
              Station.Encoder.runStarts previous state.1.remaining ≤
            Std.Usize.max)
    (post := fun result =>
      Canonical (finish result.1.val result.2) ∧
        allDots (finish result.1.val result.2) = target ∧
        result.1.val.length + Station.Encoder.activeRun result.2 ≤
          Std.Usize.max)
    (body := fun state =>
      minerva.metis.dot_set.wire.runs.maximal_runs_loop.body
        state.1 state.2.1 state.2.2)
    (x := (iter, alloc.vec.Vec.new WireRun, none))
  · rintro ⟨⟨entries⟩, runs, current⟩ invariant
    rcases invariant with
      ⟨previous, cursor, emptyWhenIdle, nextOrdered, nextPositive, canonical,
        content, capacity⟩
    cases entries with
    | nil =>
        simp [minerva.metis.dot_set.wire.runs.maximal_runs_loop.body,
          alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
          counterDots] at content ⊢
        exact ⟨canonical, content, by
          simpa [Station.Encoder.runStarts] using capacity⟩
    | cons dot rest =>
        have dotPositive :=
          Station.Encoder.positive_head dot rest nextPositive
        have restPositive := Station.Encoder.positive_tail dot rest nextPositive
        have restOrdered :=
          Station.Encoder.orderedFrom_tail previous dot rest nextOrdered
        unfold minerva.metis.dot_set.wire.runs.maximal_runs_loop.body
        simp only [
          alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
          bind_tc_ok]
        cases previous with
        | none =>
            cases current with
            | none =>
                have runsEmpty := emptyWhenIdle rfl
                rw [runsEmpty] at canonical content capacity
                simp only
                constructor
                · refine ⟨some dot, ?_, ?_, restOrdered, restPositive,
                    ?_, ?_, ?_⟩
                  · simp [Station.Encoder.CursorValid, dotPositive]
                  · simp
                  · rw [finish, runsEmpty]
                    exact canonical_first dot dotPositive
                  · rw [finish, runsEmpty]
                    simpa [finish, allDots, counterDots,
                      Finset.union_assoc] using content
                  · rw [runsEmpty]
                    simp only [List.length_nil, Station.Encoder.activeRun,
                      Station.Encoder.runStarts, Station.Encoder.startsRun]
                      at capacity ⊢
                    omega
                · simp
            | some run => simp [Station.Encoder.CursorValid] at cursor
        | some previous =>
            cases current with
            | none => simp [Station.Encoder.CursorValid] at cursor
            | some run =>
              rcases run with ⟨start, len⟩
              simp only [Station.Encoder.CursorValid] at cursor
              rcases cursor with ⟨startPositive, lenPositive, endpoint⟩
              have dotAfter :=
                Station.Encoder.orderedFrom_head previous dot rest nextOrdered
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
                  have endpointExact : endpointWord.val = previous.val + 1 := by
                    omega
                  by_cases continues : endpointWord = dot
                  · have consecutive : dot.val = start.val + len.val := by
                      simpa [continues] using endpointValue
                    have lenWithin : len.val + 1 ≤ Std.U64.max := by
                      have dotBound : dot.val ≤ Std.U64.max := by scalar_tac
                      omega
                    simp [checkedEq, continues, lift]
                    step with (U64.add_bv_spec
                      (x := len) (y := 1#u64) lenWithin)
                    have nextValid :
                        (value (start, i)).Valid Std.U64.max := by
                      simp only [value, MinervaExtract.CanonicalRows.WireRun.Valid]
                      have dotBound : dot.val ≤ Std.U64.max := by scalar_tac
                      rw [i_post1]
                      omega
                    constructor
                    · refine ⟨some dot, ?_, ?_, restOrdered, restPositive,
                        canonical_extend_last runs start len i canonical
                          nextValid, ?_, ?_⟩
                      · simp only [Station.Encoder.CursorValid]
                        rw [i_post1]
                        exact ⟨startPositive, by omega, by omega⟩
                      · simp
                      · rw [finish, allDots_append, allDots_singleton,
                          dots_extend start len i dot i_post1 consecutive]
                        simpa [finish, allDots, counterDots,
                          Finset.union_assoc] using content
                      · simp only [Station.Encoder.runStarts,
                          Station.Encoder.startsRun, consecutive,
                          Station.Encoder.activeRun] at capacity ⊢
                        omega
                    · simp
                  · have separated : start.val + len.val < dot.val := by
                      have endpointNe : endpointWord.val ≠ dot.val := by
                        intro same
                        exact continues (UScalar.eq_of_val_eq same)
                      omega
                    have pushWithin : runs.val.length < Std.Usize.max := by
                      simp only [Station.Encoder.runStarts,
                        Station.Encoder.startsRun, Station.Encoder.activeRun]
                        at capacity
                      split at capacity <;> omega
                    simp [checkedEq, continues, lift]
                    step with (alloc.vec.Vec.push_spec runs (start, len)
                      pushWithin)
                    have nextRunsExact : runs1.val =
                        runs.val ++ [(start, len)] := runs1_post
                    have nextValid :
                        (value (dot, 1#u64)).Valid Std.U64.max := by
                      simp [value, MinervaExtract.CanonicalRows.WireRun.Valid]
                      scalar_tac
                    constructor
                    · refine ⟨some dot, ?_, ?_, restOrdered, restPositive, ?_,
                          ?_, ?_⟩
                      · simp [Station.Encoder.CursorValid, dotPositive]
                      · simp
                      · rw [nextRunsExact]
                        exact canonical_append_singleton runs (start, len)
                          (dot, 1#u64) canonical nextValid separated
                      · rw [nextRunsExact]
                        simpa [finish, allDots, counterDots, dots_singleton,
                          allDots_append,
                          Finset.union_assoc, Finset.union_left_comm,
                          Finset.union_comm] using content
                      · rw [nextRunsExact, List.length_append,
                          List.length_singleton]
                        simp only [Station.Encoder.runStarts,
                          Station.Encoder.startsRun,
                          Station.Encoder.activeRun] at capacity ⊢
                        split at capacity <;> omega
                    · simp
  · refine ⟨none, ?_, ?_, ordered, positive, canonical_nil, ?_, ?_⟩
    · simp [Station.Encoder.CursorValid]
    · simp
    · simp [finish, allDots, target]
    · simpa [Station.Encoder.activeRun, Station.Encoder.runStarts] using
        (Station.Encoder.runStarts_le_length none iter.remaining |>.trans within)

/-- The generated emitter returns the canonical maximal-run decomposition. -/
theorem maximal_runs_content_exact (above : SetModel)
    (ordered : Station.Ordered above.entries)
    (positive : Station.Encoder.Positive above.entries)
    (within : above.entries.length ≤ Std.Usize.max) :
    minerva.metis.dot_set.wire.runs.maximal_runs above
      ⦃ runs =>
        Canonical runs.val ∧ allDots runs.val = counterDots above.entries ⦄ := by
  unfold minerva.metis.dot_set.wire.runs.maximal_runs
    SharedABTreeSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  simp only [bind_tc_ok]
  step with (maximal_runs_loop_content
    ({ remaining := above.entries } :
      alloc.collections.btree.set.Iter Counter)
    (by simpa [Station.Encoder.OrderedFrom] using ordered) positive within)
  have canonical := runs_post1
  have content := runs_post2
  have capacity := runs_post3
  cases current with
  | none =>
      simpa [finish] using And.intro canonical content
  | some run =>
      have pushWithin : runs.val.length < Std.Usize.max := by
        simpa [Station.Encoder.activeRun] using capacity
      step with (alloc.vec.Vec.push_spec runs run pushWithin)
      simpa [finish, runs_post] using And.intro canonical content

/-- The generated run vector is the unique wire spelling of the canonical row. -/
theorem maximal_runs_exact (station : Station.State)
    (canonical : Station.Canonical station)
    (within : station.above.entries.length ≤ Std.Usize.max) :
    minerva.metis.dot_set.wire.runs.maximal_runs station.above
      ⦃ runs => runs.val = wireRuns (Station.canonicalRow station canonical) ⦄ := by
  have positive : Station.Encoder.Positive station.above.entries := by
    intro counter member
    have aboveFloor := canonical.1 counter member
    omega
  apply WP.spec_mono (maximal_runs_content_exact station.above canonical.2
    positive within)
  intro runs result
  rcases result with ⟨runsCanonical, content⟩
  have canonicalDots :
      Row.exceptionDots (Station.canonicalRow station canonical).runs =
        counterDots station.above.entries := by
    change Row.exceptionDots (Station.orderedExceptions station canonical).runs = _
    rw [OrderedExceptions.exceptionDots_runs]
    rfl
  have refinedEq : refinedRuns runs.val runsCanonical.1 =
      (Station.canonicalRow station canonical).runs := by
    apply Row.exceptionDots_inj
    · exact refinedRuns_chain runs.val runsCanonical
    · exact (Station.canonicalRow_refines station canonical).2.1.2
    · rw [exceptionDots_refinedRuns, content, canonicalDots]
  apply map_value_injective
  rw [wireRuns_values, ← refinedRuns_toWire runs.val runsCanonical.1,
    refinedEq]

/-- Canonical wire spelling and preflight count use the same run boundary set. -/
theorem wireRuns_length (station : Station.State)
    (canonical : Station.Canonical station)
    (within : station.above.entries.length ≤ Std.Usize.max) :
    (wireRuns (Station.canonicalRow station canonical)).length =
      Station.Encoder.runStarts none station.above.entries := by
  have positive : Station.Encoder.Positive station.above.entries := by
    intro counter member
    have aboveFloor := canonical.1 counter member
    omega
  have both := MinervaExtract.ResultModel.spec_and
    (maximal_runs_exact station canonical within)
    (Station.Encoder.maximal_runs_length_exact station.above canonical.2
      positive within)
  unfold WP.spec WP.theta WP.wp_return at both
  generalize resultEq :
    minerva.metis.dot_set.wire.runs.maximal_runs station.above = result
    at both
  cases result <;> simp_all
  rw [← both.1]
  exact both.2

end Station.EncoderRuns

/-! The generated content theorem reaches no opaque dependency. -/

/-- info: 'Station.EncoderRuns.maximal_runs_content_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.EncoderRuns.maximal_runs_content_exact

/-- info: 'Station.EncoderRuns.flatRuns_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Station.EncoderRuns.flatRuns_length

/-- info: 'Station.EncoderRuns.flatRunValues_wireRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.EncoderRuns.flatRunValues_wireRuns

/-- info: 'Station.EncoderRuns.flatRuns_wireRuns_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.EncoderRuns.flatRuns_wireRuns_cost

/-- info: 'Station.EncoderRuns.canonicalStationRow_wireRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.EncoderRuns.canonicalStationRow_wireRuns

/-- info: 'Station.EncoderRuns.value_wireRunOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.EncoderRuns.value_wireRunOf

/-- info: 'Station.EncoderRuns.maximal_runs_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.EncoderRuns.maximal_runs_exact

/-- info: 'Station.EncoderRuns.wireRuns_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.EncoderRuns.wireRuns_length

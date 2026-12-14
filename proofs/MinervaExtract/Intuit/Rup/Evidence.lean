import Intuit.Rup.Lookup

/-! A logical list view retains the immutable database, ordered hints, and repeated scan costs. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

def hintSegment (proof : rup.RupProof) (start stop : ℕ) : List ℕ :=
  ((proof.hints.val.drop start).take (stop - start)).map UScalar.val

def database (proof : rup.RupProof) (committed : ℕ) : CNF.Clauses ℕ :=
  (List.range proof.encoding.ends.val.length).map (fun index => spanClause proof (baseSpan proof index)) ++
    (List.range committed).map (fun index => spanClause proof (learnedSpan proof index))

def evidence (proof : rup.RupProof) : List CNF.Rup.Addition :=
  (List.range proof.steps.val.length).map (fun index =>
    { clause := spanClause proof (learnedSpan proof index)
      hints := hintSegment proof (hintStart proof index).val (header proof index).hint_end.val })

def propagationWork (proof : rup.RupProof) (start stop : ℕ) : ℕ :=
  ((hintSegment proof start stop).map (fun id => 2 + (spanClause proof (clauseSpan proof id)).length)).sum

def acceptsAddition (proof : rup.RupProof) (step : ℕ) (state : CNF.Rup.Partial) : Bool :=
  CNF.Rup.checkAddition (database proof step) state (spanClause proof (learnedSpan proof step))
    (hintSegment proof (hintStart proof step).val (header proof step).hint_end.val)

def additionWork (proof : rup.RupProof) (step : ℕ) : ℕ :=
  2 * (spanClause proof (learnedSpan proof step)).length +
    propagationWork proof (hintStart proof step).val (header proof step).hint_end.val

/-- Per-addition semantics; admitted syntax supplies framing and terminal emptiness. -/
def AdditionsAccepted (proof : rup.RupProof) (state : CNF.Rup.Partial) : Prop :=
  ∀ step, step < proof.steps.val.length → acceptsAddition proof step state = true

def replayWork (proof : rup.RupProof) : ℕ → ℕ
  | 0 => 0
  | count + 1 => replayWork proof count + 1 + additionWork proof count + proof.encoding.«variables».val

theorem replay_work_mono (proof : rup.RupProof) : Monotone (replayWork proof) := by
  apply monotone_nat_of_le_succ
  intro count
  simp only [replayWork]
  omega

theorem hint_segment_empty (proof : rup.RupProof) (start : ℕ) : hintSegment proof start start = [] := by
  simp [hintSegment]

theorem hint_segment_length (proof : rup.RupProof) (start stop : ℕ)
    (capacity : stop ≤ proof.hints.val.length) : (hintSegment proof start stop).length = stop - start := by
  simp only [hintSegment, List.length_map, List.length_take, List.length_drop]
  omega

theorem hint_segment_isEmpty (proof : rup.RupProof) (start stop : ℕ)
    (ordered : start ≤ stop) (capacity : stop ≤ proof.hints.val.length) :
    (hintSegment proof start stop).isEmpty = decide (start = stop) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.isEmpty_iff_length_eq_zero, hint_segment_length proof start stop capacity, decide_eq_true_eq]
  omega

theorem hint_segment_cons (proof : rup.RupProof) (position stop : ℕ)
    (inside : position < stop) (capacity : stop ≤ proof.hints.val.length) :
    hintSegment proof position stop = (proof.hints.val.getD position 0#usize).val ::
      hintSegment proof (position + 1) stop := by
  have active : position < proof.hints.val.length := by omega
  have length : stop - position = (stop - (position + 1)) + 1 := by omega
  unfold hintSegment
  rw [List.drop_eq_getElem_cons active, length, List.take_succ_cons, List.map_cons]
  simp only [List.getD, List.getElem?_eq_getElem active, Option.getD_some]

theorem database_lookup (proof : rup.RupProof) (committed id : ℕ)
    (positive : 0 < id) (available : id ≤ proof.encoding.ends.val.length + committed) :
    CNF.Rup.lookup (database proof committed) id = some (spanClause proof (clauseSpan proof id)) := by
  simp only [CNF.Rup.lookup, if_neg (by omega : id ≠ 0), database, clauseSpan]
  by_cases base : id - 1 < proof.encoding.ends.val.length
  · rw [if_pos base, List.getElem?_append_left (by simpa using base)]
    simp only [List.getElem?_map, List.getElem?_range base, Option.map_some]
  · have learned : id - 1 - proof.encoding.ends.val.length < committed := by omega
    rw [if_neg base, List.getElem?_append_right (by simpa using Nat.le_of_not_lt base)]
    simp only [List.length_map, List.length_range, List.getElem?_map, List.getElem?_range learned, Option.map_some]

theorem database_publish (proof : rup.RupProof) (committed : ℕ) :
    database proof (committed + 1) = database proof committed ++ [spanClause proof (learnedSpan proof committed)] := by
  simp [database, List.range_succ, List.map_append, List.append_assoc]

theorem propagation_work_empty (proof : rup.RupProof) (start : ℕ) : propagationWork proof start start = 0 := by
  simp [propagationWork, hint_segment_empty]

theorem propagation_work_step (proof : rup.RupProof) (position stop : ℕ)
    (inside : position < stop) (capacity : stop ≤ proof.hints.val.length) :
    propagationWork proof position stop =
      2 + (spanClause proof (clauseSpan proof (proof.hints.val.getD position 0#usize).val)).length +
        propagationWork proof (position + 1) stop := by
  simp only [propagationWork, hint_segment_cons proof position stop inside capacity, List.map_cons, List.sum_cons]

end Intuit.Rup

/-- info: 'Intuit.Rup.replay_work_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.replay_work_mono

/-- info: 'Intuit.Rup.hint_segment_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Rup.hint_segment_empty

/-- info: 'Intuit.Rup.hint_segment_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.hint_segment_length

/-- info: 'Intuit.Rup.hint_segment_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.hint_segment_isEmpty

/-- info: 'Intuit.Rup.hint_segment_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.hint_segment_cons

/-- info: 'Intuit.Rup.database_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.database_lookup

/-- info: 'Intuit.Rup.database_publish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.database_publish

/-- info: 'Intuit.Rup.propagation_work_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.propagation_work_empty

/-- info: 'Intuit.Rup.propagation_work_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.propagation_work_step

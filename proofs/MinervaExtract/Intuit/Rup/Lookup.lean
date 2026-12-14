import Intuit.Rup.Segments

/-! One-based identifiers select only the base or the committed learned prefix. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result WP intuit MinervaOrder.Intuitionistic.Finite

def header (proof : rup.RupProof) (index : ℕ) : rup.RupStep :=
  proof.steps.val.getD index { literal_end := 0#usize, hint_end := 0#usize }

def literalStart (proof : rup.RupProof) (index : ℕ) : Std.Usize :=
  if index = 0 then 0#usize else (header proof (index - 1)).literal_end

def hintStart (proof : rup.RupProof) (index : ℕ) : Std.Usize :=
  if index = 0 then 0#usize else (header proof (index - 1)).hint_end

theorem header_read (proof : rup.RupProof) (step : Std.Usize) (inside : step.val < proof.steps.val.length) :
    Slice.index_usize proof.steps step = ok (header proof step.val) :=
  slice_index proof.steps step { literal_end := 0#usize, hint_end := 0#usize } inside

theorem header_start (proof : rup.RupProof) (step : Std.Usize) (field : rup.RupStep → Std.Usize)
    (inside : step.val < proof.steps.val.length) :
    (if step = 0#usize then ok 0#usize else do
      let previous ← step - 1#usize
      let row ← Slice.index_usize proof.steps previous
      ok (field row)) =
      ok (if step.val = 0 then 0#usize else field (header proof (step.val - 1))) := by
  by_cases zero : step = 0#usize
  · simp only [zero, ite_true]; rfl
  · have positive : 0 < step.val := by scalar_tac
    obtain ⟨previous, subtracted, previousValue⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := step) (y := 1#usize) (by scalar_tac))
    have previousPosition : previous.val = step.val - 1 := by simpa using previousValue.1
    simp only [if_neg zero, subtracted, bind_tc_ok, if_neg (by omega : step.val ≠ 0)]
    rw [header_read proof previous (by omega)]
    simp only [bind_tc_ok, previousPosition]

def baseSpan (proof : rup.RupProof) (index : ℕ) : rup.replay.Span :=
  { source := .Base
    start := if index = 0 then 0#usize else proof.encoding.ends.val.getD (index - 1) 0#usize
    «end» := proof.encoding.ends.val.getD index 0#usize }

def learnedSpan (proof : rup.RupProof) (index : ℕ) : rup.replay.Span :=
  { source := .Learned, start := literalStart proof index, «end» := (header proof index).literal_end }

def clauseSpan (proof : rup.RupProof) (id : ℕ) : rup.replay.Span :=
  if id - 1 < proof.encoding.ends.val.length then baseSpan proof (id - 1)
  else learnedSpan proof (id - 1 - proof.encoding.ends.val.length)

def spanClause (proof : rup.RupProof) (span : rup.replay.Span) : List CNF.Rup.Lit :=
  segment (selected proof span.source) span.start.val span.«end».val

def ModelsThrough (proof : rup.RupProof) (committed : ℕ) (values : ℕ → Bool) : Prop :=
  (∀ index < proof.encoding.ends.val.length,
    ∃ literal ∈ spanClause proof (baseSpan proof index), literal.value values = true) ∧
  (∀ index < committed,
    ∃ literal ∈ spanClause proof (learnedSpan proof index), literal.value values = true)

structure ReplayShape (proof : rup.RupProof) : Prop where
  base : ∀ index < proof.encoding.ends.val.length,
    (baseSpan proof index).start.val ≤ (baseSpan proof index).«end».val ∧
      (baseSpan proof index).«end».val ≤ proof.encoding.literals.val.length
  learned : ∀ index < proof.steps.val.length,
    (literalStart proof index).val ≤ (header proof index).literal_end.val ∧
      (header proof index).literal_end.val ≤ proof.literals.val.length
  hints : ∀ index < proof.steps.val.length,
    (hintStart proof index).val ≤ (header proof index).hint_end.val ∧
      (header proof index).hint_end.val ≤ proof.hints.val.length
  baseVariables : ∀ literal ∈ proof.encoding.literals.val,
    (indexOf literal).val < proof.encoding.«variables».val
  learnedVariables : ∀ literal ∈ proof.literals.val,
    (indexOf literal).val < proof.encoding.«variables».val
  earlier : ∀ step < proof.steps.val.length, ∀ hint,
    (hintStart proof step).val ≤ hint → hint < (header proof step).hint_end.val →
    0 < (proof.hints.val.getD hint 0#usize).val ∧
      (proof.hints.val.getD hint 0#usize).val ≤ proof.encoding.ends.val.length + step

theorem clause_run (proof : rup.RupProof) (id : Std.Usize)
    (positive : 0 < id.val) (available : id.val ≤ proof.encoding.ends.val.length + proof.steps.val.length) :
    rup.replay.clause proof id = ok (clauseSpan proof id.val) := by
  obtain ⟨index, decremented, indexValue⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := id) (y := 1#usize) (by scalar_tac))
  have indexPosition : index.val = id.val - 1 := by simpa using indexValue.1
  rw [rup.replay.clause, decremented]
  simp only [cnf.Cnf.impl.ends, bind_tc_ok]
  by_cases base : index < Slice.len proof.encoding.ends
  · have inside : index.val < proof.encoding.ends.val.length := by
      change index.val < (Slice.len proof.encoding.ends).val at base
      simpa only [Slice.len_val] using base
    have branch : id.val - 1 < proof.encoding.ends.val.length := by omega
    simp only [if_pos base, clauseSpan, if_pos branch]
    have previous : (if index = 0#usize then ok 0#usize else do
        let position ← index - 1#usize
        Slice.index_usize proof.encoding.ends position) = ok (baseSpan proof index.val).start := by
      by_cases zero : index = 0#usize
      · simp only [zero, ite_true, baseSpan]; rfl
      · have positiveIndex : 0 < index.val := by scalar_tac
        obtain ⟨previous, subtracted, previousValue⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
        have previousPosition : previous.val = index.val - 1 := by simpa using previousValue.1
        simp only [if_neg zero, subtracted, bind_tc_ok]
        rw [slice_index proof.encoding.ends previous 0#usize (by omega)]
        simp only [baseSpan, if_neg (by omega : index.val ≠ 0), previousPosition]
    rw [previous]
    simp only [bind_tc_ok]
    rw [slice_index proof.encoding.ends index 0#usize inside]
    simp only [bind_tc_ok, baseSpan, indexPosition]
  · have notBase : proof.encoding.ends.val.length ≤ index.val := by
      change ¬index.val < (Slice.len proof.encoding.ends).val at base
      simpa only [Slice.len_val, not_lt] using base
    have branch : ¬ id.val - 1 < proof.encoding.ends.val.length := by omega
    simp only [if_neg base, clauseSpan, if_neg branch]
    obtain ⟨learned, subtracted, learnedValue⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := index) (y := Slice.len proof.encoding.ends) (by scalar_tac))
    have learnedPosition : learned.val = id.val - 1 - proof.encoding.ends.val.length := by
      simpa only [Slice.len_val, indexPosition] using learnedValue.1
    have inside : learned.val < proof.steps.val.length := by omega
    rw [subtracted]
    simp only [bind_tc_ok]
    have previous : (if learned = 0#usize then ok 0#usize else do
        let position ← learned - 1#usize
        let row ← Slice.index_usize proof.steps position
        ok row.literal_end) = ok (literalStart proof learned.val) := by
      by_cases zero : learned = 0#usize
      · simp only [zero, ite_true, literalStart]; rfl
      · have positiveIndex : 0 < learned.val := by scalar_tac
        obtain ⟨previous, subtracted, previousValue⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := learned) (y := 1#usize) (by scalar_tac))
        have previousPosition : previous.val = learned.val - 1 := by simpa using previousValue.1
        simp only [if_neg zero, subtracted, bind_tc_ok]
        rw [slice_index proof.steps previous { literal_end := 0#usize, hint_end := 0#usize } (by omega)]
        simp only [bind_tc_ok, literalStart, if_neg (by omega : learned.val ≠ 0), header, previousPosition]
    rw [previous]
    simp only [bind_tc_ok]
    rw [slice_index proof.steps learned { literal_end := 0#usize, hint_end := 0#usize } inside]
    simp only [bind_tc_ok, learnedSpan, header, learnedPosition]

theorem clause_bounds {proof : rup.RupProof} (shape : ReplayShape proof) (id committed : ℕ)
    (positive : 0 < id) (available : id ≤ proof.encoding.ends.val.length + committed)
    (committedBound : committed ≤ proof.steps.val.length) :
    (clauseSpan proof id).start.val ≤ (clauseSpan proof id).«end».val ∧
      (clauseSpan proof id).«end».val ≤ (selected proof (clauseSpan proof id).source).val.length := by
  unfold clauseSpan
  split
  · rename_i base
    exact shape.base _ base
  · rename_i learned
    exact shape.learned _ (by omega)

theorem clause_models {proof : rup.RupProof} {committed id : ℕ} {values : ℕ → Bool}
    (models : ModelsThrough proof committed values) (positive : 0 < id)
    (available : id ≤ proof.encoding.ends.val.length + committed) :
    ∃ literal ∈ spanClause proof (clauseSpan proof id), literal.value values = true := by
  unfold clauseSpan
  split
  · rename_i base
    exact models.1 _ base
  · rename_i learned
    exact models.2 _ (by omega)

theorem selected_variables {proof : rup.RupProof} (shape : ReplayShape proof) (source : rup.replay.Source) :
    ∀ literal ∈ (selected proof source).val, (indexOf literal).val < proof.encoding.«variables».val := by
  cases source
  · exact shape.baseVariables
  · exact shape.learnedVariables

end Intuit.Rup

/-- info: 'Intuit.Rup.header_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.header_read

/-- info: 'Intuit.Rup.header_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.header_start

/-- info: 'Intuit.Rup.clause_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.clause_run

/-- info: 'Intuit.Rup.clause_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.clause_bounds

/-- info: 'Intuit.Rup.clause_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.clause_models

/-- info: 'Intuit.Rup.selected_variables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.selected_variables

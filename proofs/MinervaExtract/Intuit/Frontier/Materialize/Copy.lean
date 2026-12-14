import Intuit.Memory

/-! Exact prefix writes, independent of the caller's initial storage. -/

namespace Intuit.Frontier.Materialize

open Aeneas Aeneas.Std Result ControlFlow WP

def Written {α : Type} (fallback : α) (before after : Slice α) (count : ℕ)
    (value : ℕ → α → Prop) : Prop :=
  after.val.length = before.val.length ∧
    (∀ i, i < count → value i (after.val.getD i fallback)) ∧
    ∀ i, count ≤ i → after.val.getD i fallback = before.val.getD i fallback

theorem written_empty {α : Type} (fallback : α) (before : Slice α) (value : ℕ → α → Prop) :
    Written fallback before before 0 value := by
  simp [Written]

theorem written_step {α : Type} (fallback : α) (before current : Slice α)
    (count : ℕ) (value : ℕ → α → Prop) (written : Written fallback before current count value)
    (next : α) (correct : value count next)
    (inside : count < current.val.length) :
    Written fallback before (current.setAtNat count next) (count + 1) value := by
  have update (i : ℕ) : (current.setAtNat count next).val.getD i fallback =
      if count = i then next else current.val.getD i fallback := by
    simp only [Slice.setAtNat, List.getD, List.getElem?_set, inside, ite_true]
    split <;> simp_all
  refine ⟨by simpa only [Slice.setAtNat, List.length_set] using written.1, ?_, ?_⟩
  · intro i hi
    rw [update]
    by_cases equal : count = i
    · subst i
      simpa only [ite_true] using correct
    · simp only [equal, ite_false]
      exact written.2.1 i (by omega)
  · intro i hi
    rw [update, if_neg (by omega)]
    exact written.2.2 i (by omega)

theorem copy_loop {α σ : Type} (fallback : α) (before : Slice α) (count : Std.Usize)
    (value : ℕ → α → Prop) (body : σ → Result (ControlFlow σ (Slice α)))
    (index : σ → Std.Usize) (output : σ → Slice α) (stable : σ → Prop) (initial : σ)
    (capacity : count.val ≤ before.val.length) (initialStable : stable initial)
    (initialIndex : (index initial).val = 0) (initialOutput : output initial = before)
    (step : ∀ state, stable state → (index state).val < count.val →
      (index state).val < (output state).val.length →
      ∃ next cell, body state = ok (cont next) ∧ stable next ∧
        (index next).val = (index state).val + 1 ∧
        output next = (output state).setAtNat (index state).val cell ∧ value (index state).val cell)
    (done : ∀ state, stable state → (index state).val = count.val → body state = ok (.done (output state))) :
    ∃ after, loop body initial = ok after ∧ Written fallback before after count.val value := by
  let inv := fun state => stable state ∧ (index state).val ≤ count.val ∧
    Written fallback before (output state) (index state).val value
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => count.val - (index state).val)
  · intro state ⟨retained, bounded, written⟩
    by_cases more : (index state).val < count.val
    · have inside : (index state).val < (output state).val.length := by
        rw [written.1]
        omega
      obtain ⟨next, cell, run, retainedNext, nextIndex, nextOutput, correct⟩ := step state retained more inside
      rw [run]
      simp only [spec_ok]
      refine ⟨⟨retainedNext, by omega, ?_⟩, by omega⟩
      rw [nextIndex, nextOutput]
      exact written_step fallback before (output state) (index state).val value written cell correct inside
    · have last : (index state).val = count.val := by omega
      rw [done state retained last]
      simp only [spec_ok]
      exact last ▸ written
  · exact ⟨initialStable, by omega, by rw [initialIndex, initialOutput]; exact written_empty _ _ _⟩


theorem output_prefix {α : Type} (storage : Slice α) (count : Std.Usize)
    (capacity : count.val ≤ storage.val.length) :
    ∃ result, core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice α) storage { «end» := count } = ok result ∧
      result.val = storage.val.take count.val ∧ result.val.length = count.val := by
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst]
  obtain ⟨result, run, contents, size⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := count } storage capacity)
  exact ⟨result, run, by simpa only [List.slice_zero_j] using contents, size⟩

theorem Written.output {α : Type} {fallback : α} {before after result : Slice α}
    {count : ℕ} {value : ℕ → α → Prop} (written : Written fallback before after count value)
    (contents : result.val = after.val.take count) (i : ℕ) (inside : i < count) :
    value i (result.val.getD i fallback) := by
  rw [contents]
  simpa only [List.getD, List.getElem?_take, inside, ite_true] using written.2.1 i inside

end Intuit.Frontier.Materialize

/-- info: 'Intuit.Frontier.Materialize.Written' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Written

/-- info: 'Intuit.Frontier.Materialize.written_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.written_empty

/-- info: 'Intuit.Frontier.Materialize.written_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.written_step

/-- info: 'Intuit.Frontier.Materialize.copy_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.copy_loop

/-- info: 'Intuit.Frontier.Materialize.output_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.output_prefix

/-- info: 'Intuit.Frontier.Materialize.Written.output' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Written.output

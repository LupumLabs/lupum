import ExactHistory.ReplayRefinement

/-! The generated observer derives activity from births and selected consumers. -/

namespace ExactHistory.Observation

open Aeneas Aeneas.Std Result ControlFlow WP exact_history physical observation

deriving instance DecidableEq for ObservationError, EndpointId, Boundary, EndpointState

def consumes : EndpointId → Selection → Bool
  | .Output endpoint, .Pair output _ => decide (endpoint = output)
  | .Input endpoint, .Pair _ input => decide (endpoint = input)
  | _, .Silent => false

theorem consumed (id : EndpointId) (selection : Selection) :
    EndpointId.consumed id selection = ok (consumes id selection) := by
  cases id <;> cases selection <;> simp [EndpointId.consumed, consumes]

def Used (events : Slice Selection) (history : List Std.Usize) (id : EndpointId) : Prop :=
  ∃ event ∈ history, consumes id (events.val[event.val]?.getD .Silent) = true

def Active (events : Slice Selection) (history : List Std.Usize)
    (id : EndpointId) (birth : Birth) : Prop :=
  Replay.Born history birth ∧ ¬Used events history id

def EndpointChecked (r : core.result.Result (EndpointState × Std.Usize) ObservationError)
    (subject : Std.Usize) (active : Prop) (cost budget : ℕ) : Prop :=
  match r with
  | .Ok (state, remaining) => state.subject = subject ∧
      (state.active = true ↔ active) ∧ cost + remaining.val = budget
  | .Err error => error = .WorkBudget ∧ budget < cost

private theorem used_succ (events : Slice Selection) (word : List Std.Usize)
    (id : EndpointId) (n : ℕ) (inside : n < word.length) :
    Used events (word.take (n + 1)) id ↔ Used events (word.take n) id ∨
      consumes id (events.val[word[n].val]?.getD .Silent) = true := by
  simp only [Used, List.take_succ_eq_append_getElem inside, List.mem_append,
    List.mem_singleton, or_and_right, exists_or, exists_eq_left]

theorem endpoint_loop (events : Slice Selection) (word : Slice Std.Usize)
    (end_ budget subject : Std.Usize) (id : EndpointId) (birth : Birth)
    (bound : end_.val ≤ word.val.length)
    (events_bound : ∀ event ∈ word.val.take end_.val, event.val < events.val.length) :
    ∃ r, Observer.endpoint_loop events word end_ id budget subject birth
        (match birth with | .Seed => true | .Event _ => false) false 0#usize = ok r ∧
      EndpointChecked r subject (Active events (word.val.take end_.val) id birth)
        end_.val budget.val := by
  let inv := fun p : Std.Usize × Bool × Bool × Std.Usize => p.2.2.2.val ≤ end_.val ∧
    p.2.2.2.val + p.1.val = budget.val ∧
    (p.2.1 = true ↔ Replay.Born (word.val.take p.2.2.2.val) birth) ∧
    (p.2.2.1 = true ↔ Used events (word.val.take p.2.2.2.val) id)
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => end_.val - p.2.2.2.val)
  · rintro ⟨remaining, born, used, position⟩ ⟨hi, spent, born_iff, used_iff⟩
    dsimp at hi spent born_iff used_iff ⊢
    rw [Observer.endpoint_loop.body]
    by_cases hlt : position.val < end_.val
    · have less : position < end_ := hlt
      have inside : position.val < word.val.length := lt_of_lt_of_le hlt bound
      have event_inside : word.val[position.val].val < events.val.length :=
        events_bound _ (List.mem_take_iff_getElem.mpr ⟨position.val, by omega, rfl⟩)
      simp only [less, if_pos]
      by_cases zero : remaining = 0#usize
      · simp only [zero, if_pos, spec_ok, EndpointChecked]
        refine ⟨trivial, ?_⟩
        have exhausted : remaining.val = 0 := by simp [zero]
        omega
      · simp only [zero, if_false]
        obtain ⟨rest, hrest, rest_value⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
        have rest_eq : rest.val = remaining.val - 1 := by simpa using rest_value.1
        obtain ⟨next, hnext, next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        have next_eq : next.val = position.val + 1 := by simpa using next_value
        have nonzero : remaining.val ≠ 0 := by simpa using zero
        rw [hrest]
        simp only [bind_tc_ok, slice_index word position inside]
        have used_next : (used || consumes id events.val[word.val[position.val].val]) = true ↔
            Used events (word.val.take next.val) id := by
          rw [next_eq, used_succ events word.val id position.val inside]
          simp [used_iff, List.getElem?_eq_getElem event_inside]
        cases birth with
        | Seed =>
            simp only [bind_tc_ok, slice_index events word.val[position.val] event_inside,
              consumed, hnext, spec_ok]
            dsimp! only [inv]
            exact ⟨⟨by omega, by omega, by simpa [Replay.Born] using born_iff, used_next⟩, by omega⟩
        | Event event =>
            simp only [bind_tc_ok, slice_index events word.val[position.val] event_inside,
              consumed, hnext, spec_ok]
            dsimp! only [inv]
            refine ⟨⟨by omega, by omega, ?_, used_next⟩, by omega⟩
            simp only [next_eq, List.take_succ_eq_append_getElem inside,
              List.mem_append, List.mem_singleton, Bool.or_eq_true, decide_eq_true_eq]
            exact or_congr born_iff Iff.rfl
    · have less : ¬position < end_ := hlt
      have equal : position.val = end_.val := by omega
      simp only [less, if_false]
      cases born <;> simp only [Bool.false_eq_true, false_iff, true_iff] at born_iff
      · simp only [Bool.false_eq_true, if_false, spec_ok, EndpointChecked]
        refine ⟨trivial, ?_, by simpa [equal] using spent⟩
        simp [Active, ← equal, born_iff]
      · simp only [if_true, spec_ok, EndpointChecked]
        refine ⟨trivial, ?_, by simpa [equal] using spent⟩
        simp [Active, ← equal, born_iff, ← used_iff]
  · cases birth <;> simp [inv, Replay.Born, Used]

def EndpointValid (tables : Tables) : EndpointId → Prop
  | .Output output => output.val < tables.outputs.val.length
  | .Input input => input.val < tables.inputs.val.length

def endpointRow (tables : Tables) (id : EndpointId) (valid : EndpointValid tables id) : Endpoint :=
  match id with
  | .Output output => tables.outputs.val[output.val]
  | .Input input => tables.inputs.val[input.val]

theorem endpoint (observer : Observer) (end_ budget : Std.Usize) (id : EndpointId)
    (valid : EndpointValid observer.tables id) (bound : end_.val ≤ observer.word.val.length)
    (events_bound : ∀ event ∈ observer.word.val.take end_.val,
      event.val < observer.tables.events.val.length) :
    ∃ r, Observer.endpoint observer end_ id budget = ok r ∧
      EndpointChecked r (endpointRow observer.tables id valid).subject
        (Active observer.tables.events (observer.word.val.take end_.val) id
          (endpointRow observer.tables id valid).birth) (1 + end_.val) budget.val := by
  rw [Observer.endpoint.eq_def]
  by_cases zero : budget = 0#usize
  · exact ⟨.Err .WorkBudget, by simp [zero], by simp [EndpointChecked, zero]⟩
  · simp only [zero, if_false]
    obtain ⟨rest, hrest, rest_value⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := budget) (y := 1#usize) (by scalar_tac))
    have nonzero : budget.val ≠ 0 := by simpa using zero
    have cost : 1 + rest.val = budget.val := by scalar_tac
    rw [hrest]
    obtain ⟨r, hr, hp⟩ := endpoint_loop observer.tables.events observer.word end_ rest
      (endpointRow observer.tables id valid).subject id (endpointRow observer.tables id valid).birth
      bound events_bound
    have result : EndpointChecked r (endpointRow observer.tables id valid).subject
        (Active observer.tables.events (observer.word.val.take end_.val) id
          (endpointRow observer.tables id valid).birth) (1 + end_.val) budget.val := by
      cases r with
      | Err error => simp only [EndpointChecked] at hp ⊢; exact ⟨hp.1, by omega⟩
      | Ok pair =>
          rcases pair with ⟨state, remaining⟩
          exact ⟨hp.1, hp.2.1, by dsimp [EndpointChecked] at hp; omega⟩
    refine ⟨r, ?_, result⟩
    cases id with
    | Output index =>
        simp only [bind_tc_ok, slice_index observer.tables.outputs index valid]
        cases birth_eq : observer.tables.outputs.val[index.val].birth <;>
          simpa [endpointRow, birth_eq] using hr
    | Input index =>
        simp only [bind_tc_ok, slice_index observer.tables.inputs index valid]
        cases birth_eq : observer.tables.inputs.val[index.val].birth <;>
          simpa [endpointRow, birth_eq] using hr

end ExactHistory.Observation

/-- info: 'ExactHistory.Observation.consumed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExactHistory.Observation.consumed

/-- info: 'ExactHistory.Observation.endpoint_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.endpoint_loop

/-- info: 'ExactHistory.Observation.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.endpoint

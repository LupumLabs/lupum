import DependentPayload.Dispatcher.Admission

/-! Sufficient admission bounds and exact successful validation cost. -/

namespace DependentPayload.Dispatcher

open Aeneas Aeneas.Std Result dependent_dispatcher

theorem next_val (n : Usize) : (next n).val = n.val - 1 := rfl

def guardHeight : vav_core.core.Term → Nat
  | .Literal _ | .Parameter _ => 1
  | .Choose c y n => 1 + max (guardHeight c) (max (guardHeight y) (guardHeight n))

def sourceHeight : Source → Nat
  | .Collect _ => 1
  | .Branch c y n => 1 + max (guardHeight c) (max (sourceHeight y) (sourceHeight n))

def sourceNodes : Source → Nat
  | .Collect _ => 1
  | .Branch c y n => 1 + Vav.targetNodes c + sourceNodes y + sourceNodes n

theorem enter_enough (depth remaining : Usize) (hd : 0 < depth.val) (hr : 0 < remaining.val) :
    enterModel depth remaining = (.Ok (next depth), next remaining) := by
  simp [enterModel, Nat.ne_of_gt hd, Nat.ne_of_gt hr]

theorem guard_complete (term : vav_core.core.Term) (captures depth remaining : Usize)
    (scope : Vav.targetScoped (captures.val + 1) term)
    (height : guardHeight term ≤ depth.val) (work : Vav.targetNodes term ≤ remaining.val) :
    ∃ after, guardModel term captures depth remaining = (.Ok (), after) ∧
      after.val + Vav.targetNodes term = remaining.val := by
  induction term generalizing depth remaining with
  | Literal value =>
      refine ⟨next remaining, ?_, ?_⟩
      · rw [guardModel, enter_enough depth remaining (by simp only [guardHeight] at height; omega)
          (by simp only [Vav.targetNodes] at work; omega)]
        rfl
      · simp only [next_val, Vav.targetNodes] at *; omega
  | Parameter index =>
      refine ⟨next remaining, ?_, ?_⟩
      · rw [guardModel, enter_enough depth remaining (by simp only [guardHeight] at height; omega)
          (by simp only [Vav.targetNodes] at work; omega)]
        simp [andThen, show index.val < captures.val + 1 from scope]
      · simp only [next_val, Vav.targetNodes] at *; omega
  | Choose c y n ihc ihy ihn =>
      simp only [guardHeight, Vav.targetNodes] at height work ⊢
      have hd : 0 < depth.val := by omega
      have hr : 0 < remaining.val := by omega
      obtain ⟨sc, hc, wc⟩ := ihc (next depth) (next remaining) scope.1
        (by simp only [next_val]; omega) (by simp only [next_val]; omega)
      obtain ⟨sy, hy, wy⟩ := ihy (next depth) sc scope.2.1
        (by simp only [next_val]; omega) (by simp only [next_val] at wc; omega)
      obtain ⟨sn, hn, wn⟩ := ihn (next depth) sy scope.2.2
        (by simp only [next_val]; omega) (by simp only [next_val] at wc; omega)
      refine ⟨sn, ?_, ?_⟩
      · simp only [guardModel, enter_enough depth remaining hd hr, andThen, hc, hy, hn]
      · simp only [next_val] at wc; omega

theorem validate_complete (source : Source) (captures depth remaining : Usize)
    (scope : Scoped (captures.val + 1) source)
    (height : sourceHeight source ≤ depth.val) (work : sourceNodes source ≤ remaining.val) :
    ∃ after, validateModel source captures depth remaining = (.Ok (), after) ∧
      after.val + sourceNodes source = remaining.val := by
  induction source generalizing depth remaining with
  | Collect input =>
      refine ⟨next remaining, ?_, ?_⟩
      · rw [validateModel, enter_enough depth remaining (by simp only [sourceHeight] at height; omega)
          (by simp only [sourceNodes] at work; omega)]
        rfl
      · simp only [next_val, sourceNodes] at *; omega
  | Branch c y n ihy ihn =>
      simp only [sourceHeight, sourceNodes] at height work ⊢
      have hd : 0 < depth.val := by omega
      have hr : 0 < remaining.val := by omega
      obtain ⟨sc, hc, wc⟩ := guard_complete c captures (next depth) (next remaining) scope.1
        (by simp only [next_val]; omega) (by simp only [next_val]; omega)
      obtain ⟨sy, hy, wy⟩ := ihy (next depth) sc scope.2.1
        (by simp only [next_val]; omega) (by simp only [next_val] at wc; omega)
      obtain ⟨sn, hn, wn⟩ := ihn (next depth) sy scope.2.2
        (by simp only [next_val]; omega) (by simp only [next_val] at wc; omega)
      refine ⟨sn, ?_, ?_⟩
      · simp only [validateModel, enter_enough depth remaining hd hr, andThen, hc, hy, hn]
      · simp only [next_val] at wc; omega

theorem new_complete (source : Source) (captures : Slice Bool) (remaining : Usize)
    (scope : Scoped (captures.val.length + 1) source)
    (height : sourceHeight source ≤ 32) (work : sourceNodes source ≤ remaining.val) :
    ∃ after, Program.new source captures remaining = ok (.Ok ⟨source, captures⟩, after) ∧
      after.val + sourceNodes source = remaining.val := by
  obtain ⟨after, accepted, cost⟩ := validate_complete source (Slice.len captures) 32#usize remaining scope height work
  exact ⟨after, (new_success_iff _ _ _ _ _).mpr ⟨accepted, rfl⟩, cost⟩

end DependentPayload.Dispatcher

/-- info: 'DependentPayload.Dispatcher.next_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.next_val

/-- info: 'DependentPayload.Dispatcher.guardHeight' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.guardHeight

/-- info: 'DependentPayload.Dispatcher.sourceHeight' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.sourceHeight

/-- info: 'DependentPayload.Dispatcher.sourceNodes' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.sourceNodes

/-- info: 'DependentPayload.Dispatcher.enter_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.enter_enough

/-- info: 'DependentPayload.Dispatcher.guard_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.guard_complete

/-- info: 'DependentPayload.Dispatcher.validate_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.validate_complete

/-- info: 'DependentPayload.Dispatcher.new_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.new_complete

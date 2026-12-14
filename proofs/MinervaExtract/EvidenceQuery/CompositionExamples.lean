import EvidenceQuery.Composition

namespace EvidenceQuery.CompositionExamples

open MinervaOrder Aeneas Aeneas.Std Result
open MinervaExtract.ResultModel.Poll

private def repeated : FinitePresentation Unit Unit where
  occurrences := [(), ()]
  decode _ := ()
  cover a := ⟨(), by simp, by cases a; rfl⟩

private def child (i : repeated.Occurrence) : FinitePresentation Bool Bool where
  occurrences := if i.val = 0 then [false, true] else [true, false]
  decode := id
  cover b := ⟨b, by split <;> cases b <;> simp, rfl⟩

theorem duplicate_positions_select_distinct_traces :
    (repeated.sigmaAt (β := fun _ => Bool) child).occurrences.map
      (fun code => (code.1.val, code.2)) =
        [(0, false), (0, true), (1, true), (1, false)] := by decide

private def booleans : FinitePresentation Bool Bool where
  occurrences := [false, true]
  decode := id
  cover b := ⟨b, by cases b <;> simp, rfl⟩

private def fibre (b : Bool) := Fin (if b then 2 else 1)

private def indexedChild (i : booleans.Occurrence) :
    FinitePresentation (fibre (booleans.witness i)) (fibre (booleans.witness i)) where
  occurrences := List.finRange _
  decode := id
  cover value := ⟨value, List.mem_finRange _, rfl⟩

theorem nonconstant_fibres_retain_actual_witnesses :
    ((booleans.sigmaAt indexedChild).occurrences.map
      (booleans.sigmaAt indexedChild).decode).map (fun pair => (pair.1, pair.2.val)) =
        [(false, 0), (true, 0), (true, 1)] := by decide

private def emptyChild (_ : repeated.Occurrence) : FinitePresentation Empty Empty where
  occurrences := []
  decode := id
  cover value := nomatch value

theorem empty_children_are_exhaustive_empty :
    (repeated.sigmaAt (β := fun _ => Empty) emptyChild).occurrences = [] := rfl

private def spin : Machine Unit Unit Unit where
  classify _ := none
  step state := ok ((), state)

theorem bounded_polling_need_not_exhaust (fuel : Nat) :
    run spin fuel () = ok ⟨(), none, List.replicate fuel ()⟩ := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change (do let out ← run spin fuel (); ok (out.prepend ())) = _
    rw [ih]
    rfl

private def prepare : Machine Nat Unit Unit where
  classify remaining := if remaining = 0 then some () else none
  step remaining := ok ((), remaining - 1)

theorem metered_preparation_exhausts (remaining : Nat) :
    ∃ fuel out stop, run prepare fuel remaining = ok out ∧ out.status = some stop ∧
      True ∧ True ∧ ∀ extra, run prepare (fuel + extra) remaining = ok out := by
  apply run_exhausts prepare (fun _ => True) (fun _ => True) Nat.lt Nat.lt_wfRel.wf
  · intro state _ pending
    have positive : state ≠ 0 := by simpa [prepare] using pending
    exact ⟨(), state - 1, rfl, trivial, by change state - 1 < state; omega⟩
  · intros; trivial
  · trivial

private def refused : Machine Unit (core.result.Result Unit Unit) Unit where
  classify _ := some (.Err ())
  step _ := div

theorem zero_fuel_preserves_known_refusal :
    run refused 0 () = ok ⟨(), some (.Err ()), []⟩ := rfl

theorem refusal_does_not_execute_hidden_work (fuel : Nat) :
    run refused fuel () = ok ⟨(), some (.Err ()), []⟩ :=
  run_stopped refused () (.Err ()) rfl fuel

end EvidenceQuery.CompositionExamples

/-- info: 'EvidenceQuery.CompositionExamples.duplicate_positions_select_distinct_traces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.CompositionExamples.duplicate_positions_select_distinct_traces

/-- info: 'EvidenceQuery.CompositionExamples.nonconstant_fibres_retain_actual_witnesses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.CompositionExamples.nonconstant_fibres_retain_actual_witnesses

/-- info: 'EvidenceQuery.CompositionExamples.empty_children_are_exhaustive_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.CompositionExamples.empty_children_are_exhaustive_empty

/-- info: 'EvidenceQuery.CompositionExamples.bounded_polling_need_not_exhaust' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.CompositionExamples.bounded_polling_need_not_exhaust

/-- info: 'EvidenceQuery.CompositionExamples.metered_preparation_exhausts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.CompositionExamples.metered_preparation_exhausts

/-- info: 'EvidenceQuery.CompositionExamples.zero_fuel_preserves_known_refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.CompositionExamples.zero_fuel_preserves_known_refusal

/-- info: 'EvidenceQuery.CompositionExamples.refusal_does_not_execute_hidden_work' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.CompositionExamples.refusal_does_not_execute_hidden_work

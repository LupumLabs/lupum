import DependentPayload.CappedModel
import DependentPayload.Prefix
import DependentPayload.Budget

namespace DependentPayload.Capped

open Aeneas Aeneas.Std dependent_payload
open CappedWork (Bounded Count)

theorem one_cap (maximum : ℕ) : (one : Count maximum) = CappedWork.cap maximum 1 := by
  rw [one, CappedWork.zero_cap, CappedWork.increment_cap]

theorem paid_exact (maximum cost : ℕ) (budget : Bounded maximum) {A : Type}
    (result : core.result.Result A PackError) :
    erase (paid (CappedWork.cap maximum cost) budget result) = Prefix.paid cost budget.val result := by
  have law := CappedWork.pay_cap maximum cost budget
  cases payment : CappedWork.pay (CappedWork.cap maximum cost) budget with
  | none =>
    rw [payment] at law
    by_cases enough : cost ≤ budget.val
    · simp [CappedWork.remaining, enough] at law
    · simp [paid, payment, erase, Prefix.paid, enough]
  | some rest =>
    rw [payment] at law
    by_cases enough : cost ≤ budget.val
    · have remainder : rest.val = budget.val - cost := by
        simpa [CappedWork.remaining, enough] using law
      simp [paid, payment, erase, Prefix.paid, enough, remainder]
    · simp [CappedWork.remaining, enough] at law

theorem dispatch_exact (maximum : ℕ) {A : Type} (summary : Prefix.Summary A) (budget : Bounded maximum) :
    erase (dispatch (abstractSummary maximum summary) budget) = Prefix.dispatch summary budget.val := by
  cases summary <;> simp only [abstractSummary, dispatch, Prefix.dispatch, CappedWork.increment_cap, paid_exact]

private theorem stamp_abstract (maximum cost : ℕ) {A : Type} (summary : Prefix.Summary A) :
    stamp (CappedWork.cap maximum cost) (abstractSummary maximum summary) =
      abstractSummary maximum (Prefix.stamp cost summary) := by
  cases summary <;> simp only [stamp, abstractSummary, Prefix.stamp, CappedWork.add_cap]

private theorem stamp_one (maximum : ℕ) {A : Type} (summary : Prefix.Summary A) :
    stamp one (abstractSummary maximum summary) = abstractSummary maximum (Prefix.stamp 1 summary) := by
  rw [one_cap, stamp_abstract]

private theorem bind_abstract (maximum : ℕ) {A B : Type} (summary : Prefix.Summary A)
    (next : A → Prefix.Summary B) :
    bind (abstractSummary maximum summary) (fun value => abstractSummary maximum (next value)) =
      abstractSummary maximum (Prefix.bind summary next) := by
  cases summary with
  | complete cost value => exact stamp_abstract maximum cost (next value)
  | rejected _ => rfl
  | invalid _ _ => rfl

theorem clause_summary (maximum : ℕ) (world : List Bool) (atoms : List Usize) (enabled : Bool) :
    clauseSummary maximum world atoms enabled = abstractSummary maximum (Prefix.clauseSummary world atoms enabled) := by
  induction atoms generalizing enabled with
  | nil => simp only [clauseSummary, Prefix.clauseSummary, abstractSummary, CappedWork.zero_cap]
  | cons atom rest ih =>
    by_cases valid : atom.val < world.length
    · simp only [clauseSummary, Prefix.clauseSummary, valid, _root_.dite_true, ih, stamp_one]
    · simp only [clauseSummary, Prefix.clauseSummary, valid, _root_.dite_false, abstractSummary, CappedWork.zero_cap]

theorem region_summary (maximum : ℕ) (world : List Bool) (clauses : List Clause) (enabled : Bool) :
    regionSummary maximum world clauses enabled = abstractSummary maximum (Prefix.regionSummary world clauses enabled) := by
  induction clauses generalizing enabled with
  | nil => simp only [regionSummary, Prefix.regionSummary, abstractSummary, CappedWork.zero_cap]
  | cons clause rest ih =>
    simp only [regionSummary, Prefix.regionSummary, clause_summary, ih, bind_abstract, stamp_one]

private theorem choose_summary (maximum : ℕ) (world : Slice Bool) (index : Index) (payload : Payload)
    (lower extension input : Bool) :
    chooseSummary maximum world index payload lower extension input =
      abstractSummary maximum (Prefix.chooseSummary world index payload lower extension input) := by
  cases chosen : chooseSeal payload.bits.val lower extension input <;>
    simp only [chooseSummary, Prefix.chooseSummary, chosen, abstractSummary, CappedWork.zero_cap]

theorem pack_summary (maximum : ℕ) (world : Slice Bool) (index : Index) (payload : Payload) :
    packSummary maximum world index payload = abstractSummary maximum (Prefix.packSummary world index payload) := by
  simp only [packSummary, Prefix.packSummary, region_summary, choose_summary, bind_abstract, stamp_one]

theorem normal_exact {maximum : ℕ} (world : Slice Bool) (index : Index) (payload : Payload)
    (budget : Bounded maximum) :
    erase (normalForm world index payload budget) = Prefix.normalForm world index payload budget.val := by
  simp only [normalForm, Prefix.normalForm, pack_summary, dispatch_exact]

theorem normal_form {maximum : ℕ} (world : Slice Bool) (index : Index) (payload : Payload)
    (budget : Bounded maximum) :
    packModel world index payload budget.val = erase (normalForm world index payload budget) := by
  rw [Prefix.pack_normal, normal_exact]

theorem normal_bound {maximum : ℕ} (world : Slice Bool) (index : Index) (payload : Payload)
    (budget : Bounded maximum) : (normalForm world index payload budget).2.val ≤ budget.val := by
  simpa only [normal_form world index payload budget, erase] using pack_bound world index payload budget.val

theorem returned_iff (maximum : ℕ) (world : Slice Bool) (index : Index) (payload : Payload)
    (budget : Usize) (within : budget.val ≤ maximum) (out : core.result.Result Record PackError × Usize) :
    dependent_payload.pack world index payload budget = Result.ok out ↔
      observe out = erase (normalForm world index payload ⟨budget.val, within⟩) := by
  rw [Prefix.returned_iff, normal_exact]

theorem returned_normal {maximum : ℕ} {world : Slice Bool} {index : Index} {payload : Payload}
    {budget : Usize} (within : budget.val ≤ maximum) {out : core.result.Result Record PackError × Usize}
    (returned : dependent_payload.pack world index payload budget = Result.ok out) :
    observe out = erase (normalForm world index payload ⟨budget.val, within⟩) :=
  (returned_iff maximum world index payload budget within out).mp returned

theorem maximum_independent (first second : ℕ) (world : Slice Bool) (index : Index) (payload : Payload)
    (budget : ℕ) (first_bound : budget ≤ first) (second_bound : budget ≤ second) :
    erase (normalForm world index payload ⟨budget, first_bound⟩) =
      erase (normalForm world index payload ⟨budget, second_bound⟩) := by
  rw [normal_exact, normal_exact]

private theorem advance_abstract (maximum cost : ℕ) (summaryShape : Prefix.Shape) :
    advance (CappedWork.cap maximum cost) (abstractShape maximum summaryShape) =
      abstractShape maximum (Prefix.advance cost summaryShape) := by
  cases summaryShape <;> simp only [advance, abstractShape, Prefix.advance, CappedWork.add_cap]

private theorem advance_one (maximum : ℕ) (summaryShape : Prefix.Shape) :
    advance one (abstractShape maximum summaryShape) = abstractShape maximum (Prefix.advance 1 summaryShape) := by
  rw [one_cap, advance_abstract]

theorem join_abstract (maximum : ℕ) (left right : Prefix.Shape) :
    join (abstractShape maximum left) (abstractShape maximum right) = abstractShape maximum (Prefix.join left right) := by
  cases left with
  | clear cost => exact advance_abstract maximum cost right
  | blocked _ _ => rfl

theorem scan_exact (maximum size : ℕ) (events : List Prefix.Event) :
    scan maximum size events = abstractShape maximum (Prefix.scan size events) := by
  induction events with
  | nil => simp only [scan, Prefix.scan, abstractShape, CappedWork.zero_cap]
  | cons event rest ih =>
    cases event with
    | tick => simp only [scan, Prefix.scan, ih, advance_one]
    | test atom =>
      by_cases valid : atom.val < size
      · simp only [scan, Prefix.scan, valid, ite_true, ih, advance_one]
      · simp only [scan, Prefix.scan, valid, ite_false, abstractShape, CappedWork.zero_cap]

theorem first_bad_exact (maximum size : ℕ) (index : Index) (payload : Payload) :
    firstBad maximum size index payload = abstractShape maximum (Prefix.firstBad size index payload) :=
  scan_exact maximum size (Prefix.events index payload)

private theorem shape_abstract (maximum : ℕ) {A : Type} (summary : Prefix.Summary A) :
    shape (abstractSummary maximum summary) = abstractShape maximum (Prefix.shape summary) := by
  cases summary <;> rfl

theorem pack_shape (maximum : ℕ) (world : Slice Bool) (index : Index) (payload : Payload) :
    shape (packSummary maximum world index payload) = firstBad maximum world.val.length index payload := by
  rw [pack_summary, shape_abstract, Prefix.pack_shape, first_bad_exact]

theorem first_bad_stable (maximum : ℕ) (world other : Slice Bool) (index : Index) (payload : Payload)
    (same_length : world.val.length = other.val.length) :
    firstBad maximum world.val.length index payload = firstBad maximum other.val.length index payload := by
  rw [same_length]

theorem clear_iff (maximum size : ℕ) (index : Index) (payload : Payload) (count : Count maximum) :
    firstBad maximum size index payload = .clear count ↔
      ValidInputs size index payload ∧ CappedWork.Represents count (work index payload) := by
  rw [first_bad_exact]
  cases found : Prefix.firstBad size index payload with
  | clear cost =>
    obtain ⟨full, valid⟩ := Prefix.clear_facts found
    rw [← full]
    simp only [abstractShape, Shape.clear.injEq, valid, true_and, CappedWork.represents_iff]
    exact eq_comm
  | blocked preceding atom =>
    have invalid : ¬ValidInputs size index payload := by
      intro valid
      have clear := (Prefix.clear_iff size index payload (work index payload)).mpr ⟨rfl, valid⟩
      rw [found] at clear
      contradiction
    simp [abstractShape, invalid]

theorem blocked_iff (maximum size : ℕ) (index : Index) (payload : Payload)
    (count : Count maximum) (atom : Usize) :
    firstBad maximum size index payload = .blocked count atom ↔
      ∃ preceding, Prefix.FirstInvalid size (Prefix.events index payload) preceding atom ∧
        CappedWork.Represents count preceding := by
  rw [first_bad_exact]
  cases found : Prefix.firstBad size index payload with
  | clear cost =>
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨preceding, first, _⟩
      have blocked := (Prefix.blocked_iff size index payload preceding atom).mpr first
      rw [found] at blocked
      contradiction
  | blocked preceding actual =>
    constructor
    · intro same
      obtain ⟨count_eq, atom_eq⟩ := Shape.blocked.inj same
      subst atom
      exact ⟨preceding, Prefix.first_invalid found, (CappedWork.represents_iff _ _).mpr count_eq.symm⟩
    · rintro ⟨other, first, represented⟩
      have same := (Prefix.blocked_iff size index payload other atom).mpr first
      rw [found] at same
      obtain ⟨rfl, rfl⟩ := Prefix.Shape.blocked.inj same
      simp only [abstractShape, Shape.blocked.injEq, and_true]
      exact ((CappedWork.represents_iff _ _).mp represented).symm

theorem not_admitted_work {maximum : ℕ} {world : Slice Bool} {index : Index} {payload : Payload}
    {budget remaining : Bounded maximum}
    (refused : normalForm world index payload budget = (.Err .NotAdmitted, remaining)) :
    ValidInputs world.val.length index payload ∧ budget.val = remaining.val + work index payload := by
  have erased := congrArg erase refused
  rw [normal_exact] at erased
  exact Prefix.not_admitted_work erased

end DependentPayload.Capped

/-- info: 'DependentPayload.Capped.one_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.one_cap

/-- info: 'DependentPayload.Capped.paid_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.paid_exact

/-- info: 'DependentPayload.Capped.dispatch_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.dispatch_exact

/-- info: 'DependentPayload.Capped.clause_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.clause_summary

/-- info: 'DependentPayload.Capped.region_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.region_summary

/-- info: 'DependentPayload.Capped.pack_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.pack_summary

/-- info: 'DependentPayload.Capped.normal_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.normal_exact

/-- info: 'DependentPayload.Capped.normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.normal_form

/-- info: 'DependentPayload.Capped.normal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.normal_bound

/-- info: 'DependentPayload.Capped.returned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.returned_iff

/-- info: 'DependentPayload.Capped.returned_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.returned_normal

/-- info: 'DependentPayload.Capped.maximum_independent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.maximum_independent

/-- info: 'DependentPayload.Capped.join_abstract' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.join_abstract

/-- info: 'DependentPayload.Capped.scan_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.scan_exact

/-- info: 'DependentPayload.Capped.first_bad_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.first_bad_exact

/-- info: 'DependentPayload.Capped.pack_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.pack_shape

/-- info: 'DependentPayload.Capped.first_bad_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.first_bad_stable

/-- info: 'DependentPayload.Capped.clear_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.clear_iff

/-- info: 'DependentPayload.Capped.blocked_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.blocked_iff

/-- info: 'DependentPayload.Capped.not_admitted_work' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Capped.not_admitted_work

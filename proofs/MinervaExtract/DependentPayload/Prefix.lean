import DependentPayload.PrefixModel
import DependentPayload.Admission
import DependentPayload.Evaluation

namespace DependentPayload.Prefix

open Aeneas Aeneas.Std dependent_payload

private theorem paid_add {A : Type} (cost rest budget : ℕ) (result : core.result.Result A PackError) :
    paid (cost + rest) budget result =
      next (paid cost budget (.Ok ())) (fun _ remaining => paid rest remaining result) := by
  by_cases first : cost ≤ budget
  · by_cases last : rest ≤ budget - cost
    · have full : cost + rest ≤ budget := by omega
      simp [paid, first, last, full, next, Nat.sub_sub]
    · have short : ¬cost + rest ≤ budget := by omega
      simp [paid, first, last, short, next]
  · have short : ¬cost + rest ≤ budget := by omega
    simp [paid, first, short, next]

theorem dispatch_stamp {A : Type} (cost : ℕ) (summary : Summary A) (budget : ℕ) :
    dispatch (stamp cost summary) budget =
      next (paid cost budget (.Ok ())) (fun _ remaining => dispatch summary remaining) := by
  cases summary <;> simpa only [stamp, dispatch, Nat.add_assoc] using paid_add cost _ budget _

theorem dispatch_bind {A B : Type} (summary : Summary A) (k : A → Summary B) (budget : ℕ) :
    dispatch (bind summary k) budget = next (dispatch summary budget) (fun value rest => dispatch (k value) rest) := by
  cases summary with
  | complete cost value =>
    rw [bind, dispatch_stamp]
    by_cases enough : cost ≤ budget <;> simp [dispatch, paid, next, enough]
  | rejected cost =>
    by_cases enough : cost ≤ budget <;> simp [bind, dispatch, paid, next, enough]
  | invalid preceding atom =>
    by_cases enough : preceding + 1 ≤ budget <;> simp [bind, dispatch, paid, next, enough]

theorem dispatch_tick {A : Type} (summary : Summary A) (budget : ℕ) :
    dispatch (stamp 1 summary) budget =
      if budget = 0 then (.Err .WorkBudget, 0) else dispatch summary (budget - 1) := by
  rw [dispatch_stamp]
  cases budget <;> simp [paid, next]

theorem clause_normal (world : List Bool) (atoms : List Usize) (budget : ℕ) (enabled : Bool) :
    clauseModel world atoms budget enabled = dispatch (clauseSummary world atoms enabled) budget := by
  induction atoms generalizing budget enabled with
  | nil => simp [clauseModel, clauseSummary, dispatch, paid]
  | cons atom rest ih =>
    by_cases valid : atom.val < world.length
    · simp only [clauseSummary, valid, _root_.dite_true, dispatch_tick, clauseModel]
      by_cases zero : budget = 0
      · simp [zero]
      · simp only [zero, ite_false]
        exact ih _ _
    · by_cases zero : budget = 0
      · simp [clauseModel, clauseSummary, valid, zero, dispatch, paid]
      · have enough : 1 ≤ budget := by omega
        simp [clauseModel, clauseSummary, valid, zero, dispatch, paid, enough]

theorem region_normal (world : List Bool) (clauses : List Clause) (budget : ℕ) (enabled : Bool) :
    regionModel world clauses budget enabled = dispatch (regionSummary world clauses enabled) budget := by
  induction clauses generalizing budget enabled with
  | nil => simp [regionModel, regionSummary, dispatch, paid]
  | cons clause rest ih =>
    simp only [regionSummary, dispatch_tick, regionModel]
    by_cases zero : budget = 0
    · simp [zero]
    · simp only [zero, ite_false, dispatch_bind, ← clause_normal]
      cases clauseModel world clause.atoms.val (budget - 1) true with
      | mk result remaining =>
        cases result <;> simp only [next]
        exact ih _ _

private theorem choose_normal (world : Slice Bool) (index : Index) (payload : Payload)
    (lower extension input : Bool) (budget : ℕ) :
    finish world index payload lower extension input budget =
      dispatch (chooseSummary world index payload lower extension input) budget := by
  unfold finish chooseSummary
  split
  · rename_i tag chosen
    simp [chosen, dispatch, paid]
  · rename_i error refused
    rw [chooseSeal_error refused]
    simp [refused, dispatch, paid]

private theorem tick_normal {A : Type} (summary : Summary A) (budget : ℕ) :
    next (chargeModel budget) (fun _ rest => dispatch summary rest) = dispatch (stamp 1 summary) budget := by
  rw [dispatch_tick]
  by_cases zero : budget = 0 <;> simp [chargeModel, next, zero]

theorem pack_normal (world : Slice Bool) (index : Index) (payload : Payload) (budget : ℕ) :
    packModel world index payload budget = normalForm world index payload budget := by
  unfold packModel normalForm packSummary
  simp only [region_normal, choose_normal, ← dispatch_bind, tick_normal]

theorem returned_normal {world : Slice Bool} {index : Index} {payload : Payload} {budget : Usize}
    {out : core.result.Result Record PackError × Usize}
    (returned : dependent_payload.pack world index payload budget = Result.ok out) :
    observe out = normalForm world index payload budget.val :=
  ((pack_outcome_iff _ _ _ _ _).mp returned).trans (pack_normal _ _ _ _)

theorem returned_iff (world : Slice Bool) (index : Index) (payload : Payload) (budget : Usize)
    (out : core.result.Result Record PackError × Usize) :
    dependent_payload.pack world index payload budget = Result.ok out ↔
      observe out = normalForm world index payload budget.val := by
  rw [pack_outcome_iff, pack_normal]

private def NoRejection {A : Type} : Summary A → Prop
  | .rejected _ => False
  | _ => True

private theorem stamp_no_rejection {A : Type} (cost : ℕ) (summary : Summary A)
    (valid : NoRejection summary) : NoRejection (stamp cost summary) := by
  cases summary <;> exact valid

private theorem bind_no_rejection {A B : Type} (summary : Summary A) (k : A → Summary B)
    (valid : NoRejection summary) (tail : ∀ value, NoRejection (k value)) : NoRejection (bind summary k) := by
  cases summary with
  | complete cost value => exact stamp_no_rejection cost _ (tail value)
  | rejected _ => exact valid.elim
  | invalid _ _ => trivial

private theorem clause_no_rejection (world : List Bool) (atoms : List Usize) (enabled : Bool) :
    NoRejection (clauseSummary world atoms enabled) := by
  induction atoms generalizing enabled with
  | nil => trivial
  | cons atom rest ih =>
    unfold clauseSummary
    split
    · exact stamp_no_rejection 1 _ (ih _)
    · trivial

private theorem region_no_rejection (world : List Bool) (clauses : List Clause) (enabled : Bool) :
    NoRejection (regionSummary world clauses enabled) := by
  induction clauses generalizing enabled with
  | nil => trivial
  | cons clause rest ih =>
    exact stamp_no_rejection 1 _ (bind_no_rejection _ _ (clause_no_rejection _ _ _) (fun _ => ih _))

private theorem shape_stamp {A : Type} (cost : ℕ) (summary : Summary A) :
    shape (stamp cost summary) = advance cost (shape summary) := by
  cases summary <;> rfl

private theorem shape_bind {A B : Type} (summary : Summary A) (k : A → Summary B) (tail : Shape)
    (valid : NoRejection summary) (later : ∀ value, shape (k value) = tail) :
    shape (bind summary k) = join (shape summary) tail := by
  cases summary with
  | complete cost value =>
    rw [bind, shape_stamp, later]
    rfl
  | rejected _ => exact valid.elim
  | invalid _ _ => rfl

private theorem advance_join (cost : ℕ) (left right : Shape) :
    join (advance cost left) right = advance cost (join left right) := by
  cases left <;> cases right <;> simp [advance, join, Nat.add_assoc]

theorem scan_append (size : ℕ) (left right : List Event) :
    scan size (left ++ right) = join (scan size left) (scan size right) := by
  induction left with
  | nil =>
    simp only [List.nil_append, scan, join]
    cases scan size right <;> simp [advance]
  | cons event rest ih =>
    cases event with
    | tick => simp only [List.cons_append, scan, ih, advance_join]
    | test atom =>
      by_cases valid : atom.val < size
      · simp only [List.cons_append, scan, valid, ite_true, ih]
        exact (advance_join 1 _ _).symm
      · simp only [List.cons_append, scan, valid, ite_false, join]

theorem clause_shape (world : List Bool) (atoms : List Usize) (enabled : Bool) :
    shape (clauseSummary world atoms enabled) = scan world.length (atoms.map Event.test) := by
  induction atoms generalizing enabled with
  | nil => rfl
  | cons atom rest ih =>
    by_cases valid : atom.val < world.length
    · simp only [clauseSummary, valid, _root_.dite_true, List.map_cons, scan, ite_true]
      rw [shape_stamp, ih]
    · simp only [clauseSummary, valid, _root_.dite_false, List.map_cons, scan, ite_false, shape]

theorem region_shape (world : List Bool) (clauses : List Clause) (enabled : Bool) :
    shape (regionSummary world clauses enabled) = scan world.length (regionEvents clauses) := by
  induction clauses generalizing enabled with
  | nil => rfl
  | cons clause rest ih =>
    rw [regionSummary, shape_stamp, shape_bind _ _ _ (clause_no_rejection _ _ _) (fun _ => ih _), clause_shape]
    simp only [regionEvents, List.flatMap_cons, List.cons_append, scan, scan_append]

private theorem choose_shape (world : Slice Bool) (index : Index) (payload : Payload)
    (lower extension input : Bool) : shape (chooseSummary world index payload lower extension input) = .clear 0 := by
  unfold chooseSummary
  split <;> rfl

private theorem region_tail_shape {A : Type} (world : List Bool) (clauses : List Clause)
    (k : Bool → Summary A) (tail : List Event)
    (later : ∀ value, shape (k value) = scan world.length tail) :
    shape (bind (regionSummary world clauses false) k) = scan world.length (regionEvents clauses ++ tail) := by
  rw [shape_bind _ _ _ (region_no_rejection _ _ _) later, region_shape, scan_append]

theorem pack_shape (world : Slice Bool) (index : Index) (payload : Payload) :
    shape (packSummary world index payload) = firstBad world.val.length index payload := by
  unfold packSummary firstBad events
  rw [shape_stamp]
  simp only [scan]
  congr 1
  apply region_tail_shape
  intro lower
  apply region_tail_shape
  intro extension
  apply region_tail_shape
  intro input
  simp only [shape_stamp, choose_shape, scan]

private theorem cons_facts (size : ℕ) (event : Event) (rest : List Event) (summaryShape : Shape)
    (valid : ValidEvent size event) (facts : ScanFacts size rest summaryShape) :
    ScanFacts size (event :: rest) (advance 1 summaryShape) := by
  cases summaryShape with
  | clear cost =>
    obtain ⟨length, names⟩ := facts
    exact ⟨by simp [length, Nat.add_comm], by simpa using And.intro valid names⟩
  | blocked preceding atom =>
    obtain ⟨before, after, rfl, length, names, bad⟩ := facts
    refine ⟨event :: before, after, rfl, by simp [length, Nat.add_comm], ?_, bad⟩
    simpa using And.intro valid names

theorem scan_facts (size : ℕ) (events : List Event) : ScanFacts size events (scan size events) := by
  induction events with
  | nil => exact ⟨rfl, by simp⟩
  | cons event rest ih =>
    cases event with
    | tick => exact cons_facts size .tick rest _ trivial ih
    | test atom =>
      by_cases valid : atom.val < size
      · rw [scan, if_pos valid]
        exact cons_facts size (.test atom) rest _ valid ih
      · rw [scan, if_neg valid]
        exact ⟨[], rest, rfl, rfl, by simp, valid⟩

theorem region_events_length (clauses : List Clause) : (regionEvents clauses).length = regionWork clauses := by
  induction clauses with
  | nil => rfl
  | cons clause rest ih =>
    simp only [regionEvents, List.flatMap_cons, List.length_append, List.length_cons, List.length_map,
      regionWork, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem events_length (index : Index) (payload : Payload) : (events index payload).length = work index payload := by
  simp only [events, List.length_cons, List.length_append, List.length_nil, region_events_length, work]
  omega

theorem region_events_valid (size : ℕ) (clauses : List Clause) :
    (∀ event ∈ regionEvents clauses, ValidEvent size event) ↔ ValidRegion size clauses := by
  constructor
  · intro valid clause member atom occurs
    exact valid (.test atom) (List.mem_flatMap.mpr ⟨clause, member, by simp [occurs]⟩)
  · intro valid event member
    obtain ⟨clause, contained, occurs⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.mem_map] at occurs
    rcases occurs with rfl | ⟨atom, occurs, rfl⟩
    · trivial
    · exact valid clause contained atom occurs

theorem events_valid (size : ℕ) (index : Index) (payload : Payload) :
    (∀ event ∈ events index payload, ValidEvent size event) ↔ ValidInputs size index payload := by
  simp only [events, List.forall_mem_cons, List.forall_mem_append, region_events_valid]
  simp only [ValidEvent, true_and]
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨fun ⟨lower, extension, input⟩ => ⟨lower, extension, input⟩,
    fun valid => ⟨valid.lower, valid.extension, valid.input⟩⟩

theorem first_bad_facts (size : ℕ) (index : Index) (payload : Payload) :
    ScanFacts size (events index payload) (firstBad size index payload) := scan_facts _ _

theorem clear_facts {size cost : ℕ} {index : Index} {payload : Payload}
    (clear : firstBad size index payload = .clear cost) :
    cost = work index payload ∧ ValidInputs size index payload := by
  have facts := first_bad_facts size index payload
  rw [clear] at facts
  exact ⟨facts.1.symm.trans (events_length _ _), (events_valid _ _ _).mp facts.2⟩

theorem first_invalid {size preceding : ℕ} {index : Index} {payload : Payload} {atom : Usize}
    (blocked : firstBad size index payload = .blocked preceding atom) :
    FirstInvalid size (events index payload) preceding atom := by
  have facts := first_bad_facts size index payload
  simpa only [blocked, ScanFacts] using facts

theorem scan_valid (size : ℕ) (events : List Event) (valid : ∀ event ∈ events, ValidEvent size event) :
    scan size events = .clear events.length := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    have head := valid event (by simp)
    have tail : ∀ event ∈ rest, ValidEvent size event := fun event member => valid event (by simp [member])
    cases event with
    | tick => simp [scan, ih tail, advance, Nat.add_comm]
    | test atom =>
      change atom.val < size at head
      simp [scan, head, ih tail, advance, Nat.add_comm]

theorem clear_iff (size : ℕ) (index : Index) (payload : Payload) (cost : ℕ) :
    firstBad size index payload = .clear cost ↔ cost = work index payload ∧ ValidInputs size index payload := by
  refine ⟨clear_facts, ?_⟩
  rintro ⟨rfl, valid⟩
  simpa only [firstBad, events_length] using scan_valid size (events index payload) ((events_valid _ _ _).mpr valid)

theorem scan_first_invalid {size preceding : ℕ} {events : List Event} {atom : Usize}
    (first : FirstInvalid size events preceding atom) : scan size events = .blocked preceding atom := by
  obtain ⟨before, after, rfl, rfl, valid, bad⟩ := first
  rw [scan_append, scan_valid size before valid]
  simp [scan, bad, join, advance]

theorem blocked_iff (size : ℕ) (index : Index) (payload : Payload) (preceding : ℕ) (atom : Usize) :
    firstBad size index payload = .blocked preceding atom ↔
      FirstInvalid size (events index payload) preceding atom :=
  ⟨first_invalid, scan_first_invalid⟩

theorem first_invalid_bound {size preceding : ℕ} {index : Index} {payload : Payload} {atom : Usize}
    (first : FirstInvalid size (events index payload) preceding atom) : preceding + 1 ≤ work index payload := by
  obtain ⟨before, after, ordered, count, _, _⟩ := first
  have length := events_length index payload
  rw [ordered, List.length_append, List.length_cons, count] at length
  omega

theorem first_bad_stable (world other : Slice Bool) (index : Index) (payload : Payload)
    (same_length : world.val.length = other.val.length) :
    firstBad world.val.length index payload = firstBad other.val.length index payload := by
  rw [same_length]

private theorem dispatch_blocked {A : Type} {summary : Summary A} {preceding : ℕ} {atom : Usize}
    (blocked : shape summary = .blocked preceding atom) (budget : ℕ) :
    dispatch summary budget = paid (preceding + 1) budget (.Err (.Name atom)) := by
  cases summary with
  | complete _ _ => cases blocked
  | rejected _ => cases blocked
  | invalid _ _ =>
    obtain ⟨rfl, rfl⟩ := Shape.blocked.inj blocked
    rfl

theorem normal_name {world : Slice Bool} {index : Index} {payload : Payload} {preceding budget : ℕ} {atom : Usize}
    (blocked : firstBad world.val.length index payload = .blocked preceding atom) (enough : preceding + 1 ≤ budget) :
    normalForm world index payload budget = (.Err (.Name atom), budget - (preceding + 1)) := by
  rw [normalForm, dispatch_blocked ((pack_shape _ _ _).trans blocked), paid, if_pos enough]

theorem normal_before_name {world : Slice Bool} {index : Index} {payload : Payload} {preceding budget : ℕ} {atom : Usize}
    (blocked : firstBad world.val.length index payload = .blocked preceding atom) (short : budget ≤ preceding) :
    normalForm world index payload budget = (.Err .WorkBudget, 0) := by
  rw [normalForm, dispatch_blocked ((pack_shape _ _ _).trans blocked), paid, if_neg (by omega)]

theorem normal_complete (world : Slice Bool) (index : Index) (payload : Payload) (budget : ℕ)
    (valid : ValidInputs world.val.length index payload) (enough : work index payload ≤ budget) :
    normalForm world index payload budget = finish world index payload
      (regionValue world.val index.lower.clauses.val) (regionValue world.val index.extension.clauses.val)
      (regionValue world.val payload.input.clauses.val) (budget - work index payload) := by
  rw [← pack_normal]
  exact pack_complete _ _ _ valid _ enough

theorem normal_before_completion {world : Slice Bool} {index : Index} {payload : Payload} {cost budget : ℕ}
    (clear : firstBad world.val.length index payload = .clear cost) (short : budget < cost) :
    normalForm world index payload budget = (.Err .WorkBudget, 0) := by
  have shaped := (pack_shape world index payload).trans clear
  unfold normalForm
  cases summary : packSummary world index payload <;> rw [summary] at shaped
  case complete actual value =>
    have same := Shape.clear.inj shaped
    subst cost
    simp [dispatch, paid, Nat.not_le.mpr short]
  case rejected actual =>
    have same := Shape.clear.inj shaped
    subst cost
    simp [dispatch, paid, Nat.not_le.mpr short]
  case invalid => cases shaped

theorem pack_prefix (world : Slice Bool) (index : Index) (payload : Payload) (budget : ℕ) :
    packModel world index payload budget =
      match firstBad world.val.length index payload with
      | .blocked preceding atom => paid (preceding + 1) budget (.Err (.Name atom))
      | .clear cost => if cost ≤ budget then
          finish world index payload (regionValue world.val index.lower.clauses.val)
            (regionValue world.val index.extension.clauses.val)
            (regionValue world.val payload.input.clauses.val) (budget - cost)
        else (.Err .WorkBudget, 0) := by
  rw [pack_normal]
  cases scanned : firstBad world.val.length index payload with
  | blocked preceding atom => exact dispatch_blocked ((pack_shape _ _ _).trans scanned) budget
  | clear cost =>
    dsimp only
    by_cases enough : cost ≤ budget
    · rw [if_pos enough]
      obtain ⟨rfl, valid⟩ := clear_facts scanned
      exact normal_complete _ _ _ _ valid enough
    · rw [if_neg enough]
      exact normal_before_completion scanned (Nat.lt_of_not_ge enough)

theorem not_admitted_work {world : Slice Bool} {index : Index} {payload : Payload} {budget remaining : ℕ}
    (refused : normalForm world index payload budget = (.Err .NotAdmitted, remaining)) :
    ValidInputs world.val.length index payload ∧ budget = remaining + work index payload := by
  have shaped := pack_shape world index payload
  unfold normalForm at refused
  cases summary : packSummary world index payload <;> rw [summary] at refused shaped
  case complete cost value =>
    by_cases enough : cost ≤ budget <;> simp [dispatch, paid, enough] at refused
  case invalid preceding atom =>
    by_cases enough : preceding + 1 ≤ budget <;> simp [dispatch, paid, enough] at refused
  case rejected cost =>
    by_cases enough : cost ≤ budget
    · have count := clear_facts shaped.symm
      simp only [dispatch, paid, if_pos enough, Prod.mk.injEq, true_and] at refused
      exact ⟨count.2, by omega⟩
    · simp [dispatch, paid, enough] at refused

end DependentPayload.Prefix

/-- info: 'DependentPayload.Prefix.dispatch_stamp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.dispatch_stamp

/-- info: 'DependentPayload.Prefix.dispatch_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.dispatch_bind

/-- info: 'DependentPayload.Prefix.dispatch_tick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.dispatch_tick

/-- info: 'DependentPayload.Prefix.clause_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.clause_normal

/-- info: 'DependentPayload.Prefix.region_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.region_normal

/-- info: 'DependentPayload.Prefix.pack_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.pack_normal

/-- info: 'DependentPayload.Prefix.returned_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.returned_normal

/-- info: 'DependentPayload.Prefix.returned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.returned_iff

/-- info: 'DependentPayload.Prefix.scan_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.scan_append

/-- info: 'DependentPayload.Prefix.clause_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.clause_shape

/-- info: 'DependentPayload.Prefix.region_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.region_shape

/-- info: 'DependentPayload.Prefix.pack_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.pack_shape

/-- info: 'DependentPayload.Prefix.scan_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.scan_facts

/-- info: 'DependentPayload.Prefix.region_events_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.region_events_length

/-- info: 'DependentPayload.Prefix.events_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.events_length

/-- info: 'DependentPayload.Prefix.region_events_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.region_events_valid

/-- info: 'DependentPayload.Prefix.events_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.events_valid

/-- info: 'DependentPayload.Prefix.first_bad_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.first_bad_facts

/-- info: 'DependentPayload.Prefix.clear_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.clear_facts

/-- info: 'DependentPayload.Prefix.first_invalid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.first_invalid

/-- info: 'DependentPayload.Prefix.scan_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.scan_valid

/-- info: 'DependentPayload.Prefix.clear_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.clear_iff

/-- info: 'DependentPayload.Prefix.scan_first_invalid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.scan_first_invalid

/-- info: 'DependentPayload.Prefix.blocked_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.blocked_iff

/-- info: 'DependentPayload.Prefix.first_invalid_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.first_invalid_bound

/-- info: 'DependentPayload.Prefix.first_bad_stable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.first_bad_stable

/-- info: 'DependentPayload.Prefix.normal_name' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.normal_name

/-- info: 'DependentPayload.Prefix.normal_before_name' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.normal_before_name

/-- info: 'DependentPayload.Prefix.normal_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.normal_complete

/-- info: 'DependentPayload.Prefix.normal_before_completion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.normal_before_completion

/-- info: 'DependentPayload.Prefix.pack_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.pack_prefix

/-- info: 'DependentPayload.Prefix.not_admitted_work' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Prefix.not_admitted_work

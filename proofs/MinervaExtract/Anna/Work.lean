import Anna.Funs

/-! A search can spend its last unit. Failing any charge permanently
    poisons the result, even if the search later supplies an answer. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.budget

namespace Anna.Work

abbrev Charge := core.result.Result Unit WorkLimit
abbrev Answer := core.result.Result Std.Usize WorkLimit
abbrev Verdict := core.result.Result Horizon WorkLimit

/-- Charge totals are unbounded. Only an available balance must fit. -/
def Balance (initial used : Nat) : Budget → Prop
  | some left => used + left.val = initial
  | none => initial < used

theorem start (units : Std.Usize) :
    ∃ b, Budget.new units = ok b ∧ Balance units.val 0 b :=
  ⟨some units, rfl, Nat.zero_add _⟩

/-- info: 'Anna.Work.start' does not depend on any axioms -/
#guard_msgs in
#print axioms start

theorem spend {initial used : Nat} {b : Budget} (before : Balance initial used b)
    (n : Std.Usize) : ∃ (status : Charge) (next : Budget), Budget.spend b n = ok (status, next) ∧
      Balance initial (used + n.val) next ∧
      (status = .Ok () ↔ used + n.val ≤ initial) ∧
      (status = .Err () ↔ initial < used + n.val) := by
  cases b with
  | none =>
    change initial < used at before
    exact ⟨.Err (), none, rfl, by simp [Balance]; omega⟩
  | some left =>
    change used + left.val = initial at before
    have checked := Usize.checked_sub_bv_spec left n
    simp only [Budget.spend, lift, bind_tc_ok]
    cases h : Usize.checked_sub left n with
    | none =>
      rw [h] at checked
      exact ⟨.Err (), none, rfl, by simp [Balance]; omega⟩
    | some remaining =>
      rw [h] at checked
      obtain ⟨le, val, _⟩ := checked
      exact ⟨.Ok (), some remaining, rfl, by simp [Balance]; omega⟩

/-- info: 'Anna.Work.spend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms spend

theorem failed (n : Std.Usize) (answer : Answer) :
    Budget.spend none n = ok (.Err (), none) ∧ Budget.finish none answer = ok (.Err ()) :=
  ⟨rfl, rfl⟩

/-- info: 'Anna.Work.failed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms failed

inductive Charges : Budget → List Std.Usize → Budget → Prop
  | nil {b} : Charges b [] b
  | step {b n status next ns last} : Budget.spend b n = ok (status, next) →
      Charges next ns last → Charges b (n :: ns) last

def cost (ns : List Std.Usize) : Nat := (ns.map UScalar.val).sum

theorem charges_exact {initial used : Nat} {b : Budget} (before : Balance initial used b)
    (ns : List Std.Usize) : ∃ last, Charges b ns last ∧
      Balance initial (used + cost ns) last ∧ ∀ z, Charges b ns z → z = last := by
  induction ns generalizing used b with
  | nil =>
    refine ⟨b, .nil, by simpa [cost] using before, ?_⟩
    intro z run
    cases run
    rfl
  | cons n ns ih =>
    obtain ⟨status, next, call, state, _⟩ := spend before n
    obtain ⟨last, steps, correct, unique⟩ := ih state
    refine ⟨last, .step call steps, by simpa [cost, Nat.add_assoc] using correct, ?_⟩
    intro z run
    cases run with
    | step eq more =>
      rw [call] at eq
      cases eq
      exact unique _ more

/-- info: 'Anna.Work.charges_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms charges_exact

def Search (units : Std.Usize) (ns : List Std.Usize) (answer : Answer) (r : Verdict) : Prop :=
  ∃ first last, Budget.new units = ok first ∧ Charges first ns last ∧
    Budget.finish last answer = ok r

def Reports (units : Std.Usize) (ns : List Std.Usize) (answer : Answer) (r : Verdict) : Prop :=
  (∀ n, r = .Ok (.Finite n) ↔ cost ns ≤ units.val ∧ answer = .Ok n) ∧
  (r = .Err () ↔ units.val < cost ns ∨ answer = .Err ()) ∧ r ≠ .Ok .Unbounded

private theorem verdict {units : Std.Usize} {ns : List Std.Usize} {last : Budget}
    (balance : Balance units.val (cost ns) last) (answer : Answer) :
    ∃ r, Budget.finish last answer = ok r ∧ Reports units ns answer r := by
  cases last with
  | none =>
    change units.val < cost ns at balance
    exact ⟨.Err (), rfl, by simp [Reports, balance, Nat.not_le.mpr balance]⟩
  | some left =>
    change cost ns + left.val = units.val at balance
    have le : cost ns ≤ units.val := by omega
    cases answer <;> simp [Budget.finish, Reports, le, Nat.not_lt.mpr le]

theorem honest (units : Std.Usize) (ns : List Std.Usize) (answer : Answer) :
    ∃ r, Search units ns answer r ∧ Reports units ns answer r ∧
      ∀ z, Search units ns answer z → z = r := by
  obtain ⟨first, begin_, init⟩ := start units
  obtain ⟨last, run, balance, unique⟩ := charges_exact init ns
  rw [Nat.zero_add] at balance
  obtain ⟨r, call, exact⟩ := verdict balance answer
  refine ⟨r, ⟨first, last, begin_, run, call⟩, exact, ?_⟩
  rintro z ⟨_, _, eq, other, finish⟩
  rw [begin_] at eq
  cases eq
  rw [unique _ other, call] at finish
  exact (Result.ok.inj finish).symm

/-- info: 'Anna.Work.honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms honest

/-- Replaying the same charges with more units preserves a complete answer. -/
theorem monotone {low high : Std.Usize} (more : low.val ≤ high.val)
    {ns : List Std.Usize} {answer : Answer} {n : Std.Usize}
    (success : Search low ns answer (.Ok (.Finite n))) :
    Search high ns answer (.Ok (.Finite n)) := by
  obtain ⟨_, _, left, unique⟩ := honest low ns answer
  obtain ⟨_, right, report, _⟩ := honest high ns answer
  have ⟨fits, out⟩ := (left.1 n).mp (unique _ success).symm
  rwa [← (report.1 n).mpr ⟨fits.trans more, out⟩]

/-- info: 'Anna.Work.monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms monotone

end Anna.Work

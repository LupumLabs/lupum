import Mathlib.Tactic

namespace DependentPayload.CappedWork

abbrev Bounded (maximum : ℕ) := { amount : ℕ // amount ≤ maximum }

inductive Count (maximum : ℕ) where
  | small (amount : Bounded maximum)
  | above
  deriving DecidableEq

def cap (maximum amount : ℕ) : Count maximum :=
  if within : amount ≤ maximum then .small ⟨amount, within⟩ else .above

def zero {maximum : ℕ} : Count maximum := .small ⟨0, Nat.zero_le maximum⟩

def increment {maximum : ℕ} : Count maximum → Count maximum
  | .above => .above
  | .small amount =>
    if room : amount.val < maximum then .small ⟨amount.val + 1, by omega⟩ else .above

def add {maximum : ℕ} : Count maximum → Count maximum → Count maximum
  | .small left, .small right =>
    if room : left.val ≤ maximum - right.val then
      .small ⟨left.val + right.val, by have := right.property; omega⟩
    else .above
  | _, _ => .above

def pay {maximum : ℕ} : Count maximum → Bounded maximum → Option (Bounded maximum)
  | .above, _ => none
  | .small cost, budget =>
    if cost.val ≤ budget.val then
      some ⟨budget.val - cost.val, (Nat.sub_le _ _).trans budget.property⟩
    else none

def remaining {maximum : ℕ} (result : Option (Bounded maximum)) : Option ℕ :=
  result.map Subtype.val

def Represents {maximum : ℕ} : Count maximum → ℕ → Prop
  | .small amount, exact => amount.val = exact
  | .above, exact => maximum < exact

theorem cap_bounded {maximum : ℕ} (amount : Bounded maximum) :
    cap maximum amount.val = .small amount := by
  simp [cap, amount.property]

theorem cap_above (maximum amount : ℕ) :
    cap maximum amount = .above ↔ maximum < amount := by
  by_cases within : amount ≤ maximum
  · have beyond : ¬maximum < amount := by omega
    simp [cap, within, beyond]
  · have beyond : maximum < amount := by omega
    simp [cap, within, beyond]

theorem represents_iff {maximum : ℕ} (count : Count maximum) (amount : ℕ) :
    Represents count amount ↔ count = cap maximum amount := by
  cases count with
  | small value =>
    constructor
    · intro same
      change value.val = amount at same
      rw [← same, cap_bounded]
    · intro same
      unfold cap at same
      split at same
      · cases same
        rfl
      · contradiction
  | above => simp [Represents, eq_comm, cap_above]

theorem zero_cap (maximum : ℕ) : (zero : Count maximum) = cap maximum 0 := by
  simp [zero, cap]

theorem increment_cap (maximum amount : ℕ) :
    increment (cap maximum amount) = cap maximum (amount + 1) := by
  by_cases within : amount ≤ maximum
  · by_cases room : amount < maximum
    · have next : amount + 1 ≤ maximum := by omega
      simp [cap, within, increment, room, next]
    · have full : ¬amount + 1 ≤ maximum := by omega
      simp [cap, within, increment, room, full]
  · have full : ¬amount + 1 ≤ maximum := by omega
    simp [cap, within, increment, full]

theorem add_cap (maximum left right : ℕ) :
    add (cap maximum left) (cap maximum right) = cap maximum (left + right) := by
  by_cases left_bound : left ≤ maximum
  · by_cases right_bound : right ≤ maximum
    · by_cases room : left ≤ maximum - right
      · have full : left + right ≤ maximum := by omega
        simp [cap, left_bound, right_bound, add, room, full]
      · have full : ¬left + right ≤ maximum := by omega
        simp [cap, left_bound, right_bound, add, room, full]
    · have full : ¬left + right ≤ maximum := by omega
      simp [cap, left_bound, right_bound, add, full]
  · have full : ¬left + right ≤ maximum := by omega
    simp [cap, left_bound, add, full]

theorem increment_represents {maximum amount : ℕ} {count : Count maximum}
    (represented : Represents count amount) : Represents (increment count) (amount + 1) := by
  rw [represents_iff] at represented ⊢
  rw [represented, increment_cap]

theorem add_represents {maximum left right : ℕ} {first second : Count maximum}
    (first_rep : Represents first left) (second_rep : Represents second right) :
    Represents (add first second) (left + right) := by
  rw [represents_iff] at first_rep second_rep ⊢
  rw [first_rep, second_rep, add_cap]

theorem pay_cap (maximum cost : ℕ) (budget : Bounded maximum) :
    remaining (pay (cap maximum cost) budget) =
      if cost ≤ budget.val then some (budget.val - cost) else none := by
  by_cases within : cost ≤ maximum
  · by_cases enough : cost ≤ budget.val <;> simp [cap, within, pay, enough, remaining]
  · have short : ¬cost ≤ budget.val := by have := budget.property; omega
    simp [cap, within, pay, short, remaining]

theorem pay_represents {maximum cost : ℕ} {count : Count maximum}
    (represented : Represents count cost) (budget : Bounded maximum) :
    remaining (pay count budget) =
      if cost ≤ budget.val then some (budget.val - cost) else none := by
  rw [(represents_iff _ _).mp represented, pay_cap]

end DependentPayload.CappedWork

/-- info: 'DependentPayload.CappedWork.cap_bounded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.CappedWork.cap_bounded

/-- info: 'DependentPayload.CappedWork.cap_above' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.CappedWork.cap_above

/-- info: 'DependentPayload.CappedWork.represents_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.CappedWork.represents_iff

/-- info: 'DependentPayload.CappedWork.zero_cap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.CappedWork.zero_cap

/-- info: 'DependentPayload.CappedWork.increment_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.CappedWork.increment_cap

/-- info: 'DependentPayload.CappedWork.add_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.CappedWork.add_cap

/-- info: 'DependentPayload.CappedWork.increment_represents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.CappedWork.increment_represents

/-- info: 'DependentPayload.CappedWork.add_represents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.CappedWork.add_represents

/-- info: 'DependentPayload.CappedWork.pay_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.CappedWork.pay_cap

/-- info: 'DependentPayload.CappedWork.pay_represents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.CappedWork.pay_represents

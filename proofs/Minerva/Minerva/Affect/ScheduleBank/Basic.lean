import Mathlib.Data.List.Basic

/-! Finite ordered occurrences with absolute release times. -/

namespace Minerva.Affect.ScheduleBank

universe u v

/-- A retained value and its absolute release time. -/
structure Event (A : Type u) where
  release : Nat
  value : A

/-- Occurrence order and duplicates are part of the representation. -/
abbrev Bank (A : Type u) := List (Event A)

namespace Bank

variable {A : Type u} {B : Type v}

/-- Query the released occurrences without changing their order. -/
def query (bank : Bank A) (n : Nat) : List A :=
  bank.filterMap fun event => if event.release ≤ n then some event.value else none

/-- Clamp every retained absolute time to the supplied lower bound. -/
def raiseTime (t : Nat) (bank : Bank A) : Bank A :=
  List.map (fun event => ⟨max t event.release, event.value⟩) bank

/-- An inner occurrence is available only after both of its release times. -/
def flatten (outer : Bank (Bank A)) : Bank A :=
  outer.flatMap fun event => raiseTime event.release event.value

/-- Transform actual retained values, preserving times and occurrence order. -/
def map (f : A → B) (bank : Bank A) : Bank B :=
  List.map (fun event => ⟨event.release, f event.value⟩) bank

/-- Observe retained values without searching future endpoints. -/
def observe (predicate : A → Bool) (bank : Bank A) : Bool :=
  bank.any fun event => predicate event.value

@[simp]
theorem query_nil (n : Nat) : query ([] : Bank A) n = [] := rfl

@[simp]
theorem query_cons (event : Event A) (bank : Bank A) (n : Nat) :
    query (event :: bank) n =
      if event.release ≤ n then event.value :: query bank n else query bank n := by
  by_cases released : event.release ≤ n <;> simp [query, released]

theorem query_append (first second : Bank A) (n : Nat) :
    query (first ++ second) n = query first n ++ query second n := by
  simp only [query, List.filterMap_append]

/-- Membership names an actual retained occurrence and its release bound. -/
theorem mem_query {bank : Bank A} {n : Nat} {x : A} :
    x ∈ query bank n ↔
      ∃ event ∈ bank, event.release ≤ n ∧ event.value = x := by
  simp only [query, List.mem_filterMap]
  constructor
  · rintro ⟨event, member, returned⟩
    split at returned
    · exact ⟨event, member, by assumption, Option.some.inj returned⟩
    · contradiction
  · rintro ⟨event, member, released, rfl⟩
    exact ⟨event, member, by simp only [if_pos released]⟩

/-- Later queries retain every earlier member. -/
theorem query_mono (bank : Bank A) {n m : Nat} (later : n ≤ m)
    {x : A} (member : x ∈ query bank n) : x ∈ query bank m := by
  obtain ⟨event, retained, released, value⟩ := mem_query.mp member
  exact mem_query.mpr ⟨event, retained, Nat.le_trans released later, value⟩

theorem query_map (f : A → B) (bank : Bank A) (n : Nat) :
    query (map f bank) n = (query bank n).map f := by
  induction bank with
  | nil => rfl
  | cons event bank ih =>
    change query (⟨event.release, f event.value⟩ :: map f bank) n =
      (query (event :: bank) n).map f
    by_cases released : event.release ≤ n <;> simp [query_cons, released, ih]

theorem query_raiseTime (t : Nat) (bank : Bank A) (n : Nat) (released : t ≤ n) :
    query (raiseTime t bank) n = query bank n := by
  induction bank with
  | nil => rfl
  | cons event bank ih =>
    change query (⟨max t event.release, event.value⟩ :: raiseTime t bank) n =
      query (event :: bank) n
    simp only [query_cons, Nat.max_le, released, true_and, ih]

theorem query_raiseTime_before (t : Nat) (bank : Bank A) (n : Nat) (early : n < t) :
    query (raiseTime t bank) n = [] := by
  induction bank with
  | nil => rfl
  | cons event bank ih =>
    have unreleased : ¬max t event.release ≤ n := fun bound =>
      (Nat.not_le_of_lt early) (Nat.le_trans (Nat.le_max_left _ _) bound)
    change query (⟨max t event.release, event.value⟩ :: raiseTime t bank) n = []
    simp only [query_cons, if_neg unreleased, ih]

/-- Flattening queries only the currently available inner occurrences. -/
theorem query_flatten (outer : Bank (Bank A)) (n : Nat) :
    query (flatten outer) n = (query outer n).flatMap (fun inner => query inner n) := by
  induction outer with
  | nil => rfl
  | cons event outer ih =>
    change query (raiseTime event.release event.value ++ flatten outer) n =
      (query (event :: outer) n).flatMap (fun inner => query inner n)
    rw [query_append, query_cons]
    by_cases released : event.release ≤ n
    · simp only [if_pos released, List.flatMap_cons,
        query_raiseTime event.release event.value n released, ih]
    · simp only [if_neg released,
        query_raiseTime_before event.release event.value n (Nat.lt_of_not_ge released),
        List.nil_append, ih]

theorem raiseTime_zero (bank : Bank A) : raiseTime 0 bank = bank := by
  induction bank with
  | nil => rfl
  | cons event bank ih =>
    cases event
    change ⟨max 0 _, _⟩ :: raiseTime 0 bank = _ :: bank
    simp only [Nat.zero_max, ih]

theorem raiseTime_comp (s t : Nat) (bank : Bank A) :
    raiseTime s (raiseTime t bank) = raiseTime (max s t) bank := by
  simp only [raiseTime, List.map_map]
  congr 1
  funext event
  simp only [Function.comp_apply, Nat.max_assoc]

/-- Any retained occurrence has a witness endpoint at or after any anchor. -/
theorem mem_future (bank : Bank A) (c : Nat) (x : A) :
    (∃ n, c ≤ n ∧ x ∈ query bank n) ↔ ∃ event ∈ bank, event.value = x := by
  constructor
  · rintro ⟨n, _, member⟩
    obtain ⟨event, retained, _, value⟩ := mem_query.mp member
    exact ⟨event, retained, value⟩
  · rintro ⟨event, retained, value⟩
    exact ⟨max c event.release, Nat.le_max_left _ _,
      mem_query.mpr ⟨event, retained, Nat.le_max_right _ _, value⟩⟩

/-- The finite observation agrees with existence over the complete future chain. -/
theorem observe_true (bank : Bank A) (predicate : A → Bool) (c : Nat) :
    observe predicate bank = true ↔
      ∃ n, c ≤ n ∧ ∃ x ∈ query bank n, predicate x = true := by
  simp only [observe, List.any_eq_true]
  constructor
  · rintro ⟨event, retained, accepted⟩
    obtain ⟨n, future, member⟩ := (mem_future bank c event.value).mpr
      ⟨event, retained, rfl⟩
    exact ⟨n, future, event.value, member, accepted⟩
  · rintro ⟨n, future, x, member, accepted⟩
    obtain ⟨event, retained, value⟩ := (mem_future bank c x).mp ⟨n, future, member⟩
    exact ⟨event, retained, by simpa only [value] using accepted⟩

theorem observe_false (bank : Bank A) (predicate : A → Bool) (c : Nat) :
    observe predicate bank = false ↔
      ¬∃ n, c ≤ n ∧ ∃ x ∈ query bank n, predicate x = true := by
  rw [← observe_true bank predicate c]
  cases observe predicate bank <;> simp

end Bank

end Minerva.Affect.ScheduleBank

/-- info: 'Minerva.Affect.ScheduleBank.Event' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Event

/-- info: 'Minerva.Affect.ScheduleBank.Bank' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank

/-- info: 'Minerva.Affect.ScheduleBank.Bank.query' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.query

/-- info: 'Minerva.Affect.ScheduleBank.Bank.raiseTime' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.raiseTime

/-- info: 'Minerva.Affect.ScheduleBank.Bank.flatten' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.flatten

/-- info: 'Minerva.Affect.ScheduleBank.Bank.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.map

/-- info: 'Minerva.Affect.ScheduleBank.Bank.observe' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.observe

/-- info: 'Minerva.Affect.ScheduleBank.Bank.query_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.query_nil

/-- info: 'Minerva.Affect.ScheduleBank.Bank.query_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.query_cons

/-- info: 'Minerva.Affect.ScheduleBank.Bank.query_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.query_append

/-- info: 'Minerva.Affect.ScheduleBank.Bank.mem_query' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.mem_query

/-- info: 'Minerva.Affect.ScheduleBank.Bank.query_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.query_mono

/-- info: 'Minerva.Affect.ScheduleBank.Bank.query_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.query_map

/-- info: 'Minerva.Affect.ScheduleBank.Bank.query_raiseTime' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.query_raiseTime

/-- info: 'Minerva.Affect.ScheduleBank.Bank.query_raiseTime_before' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.query_raiseTime_before

/-- info: 'Minerva.Affect.ScheduleBank.Bank.query_flatten' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.query_flatten

/-- info: 'Minerva.Affect.ScheduleBank.Bank.raiseTime_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.raiseTime_zero

/-- info: 'Minerva.Affect.ScheduleBank.Bank.raiseTime_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.raiseTime_comp

/-- info: 'Minerva.Affect.ScheduleBank.Bank.mem_future' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.mem_future

/-- info: 'Minerva.Affect.ScheduleBank.Bank.observe_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.observe_true

/-- info: 'Minerva.Affect.ScheduleBank.Bank.observe_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.observe_false

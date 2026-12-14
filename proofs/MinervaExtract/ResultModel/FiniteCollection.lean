import ResultModel.StateRetainedMap
import MinervaOrder.FiniteRelationList
import Aeneas.Std.Vec

/-! Collection observations and bounded traversal of the pinned vector primitive. -/

namespace MinervaExtract.ResultModel.FiniteCollection

open Aeneas Aeneas.Std Result
open MinervaOrder.FiniteRelation

variable {A B E S : Type}

def observe [DecidableEq B] (values : alloc.vec.Vec B) : Finset B := values.val.toFinset

theorem covers_iff [Fintype B] [DecidableEq B] (r : Table A B) (a : A)
    (values : alloc.vec.Vec B) : Lists.Covers r a values.val ↔ observe values = row r a :=
  Lists.covers_iff r a values.val

theorem capacity_necessary [Fintype B] [DecidableEq B] {r : Table A B} {a : A}
    {values : alloc.vec.Vec B} (covered : Lists.Covers r a values.val) :
    (row r a).card ≤ Usize.max :=
  (Lists.card_le_length covered).trans values.property

def observeResult [DecidableEq B] (r : State.Computation (alloc.vec.Vec B) E S) :
    State.Computation (Finset B) E S := State.mapValue observe r

theorem observe_success [DecidableEq B] (r : State.Computation (alloc.vec.Vec B) E S)
    (row : Finset B) (after : S) :
    observeResult r = ok (.Ok row, after) ↔
      ∃ values, r = ok (.Ok values, after) ∧ observe values = row :=
  State.mapValue_success observe r row after

theorem observe_refusal [DecidableEq B] (r : State.Computation (alloc.vec.Vec B) E S)
    (error : E) (after : S) :
    observeResult r = ok (.Err error, after) ↔ r = ok (.Err error, after) :=
  State.mapValue_refusal observe r error after

theorem observe_fail [DecidableEq B] (error : Error) :
    observeResult (E := E) (S := S) (B := B) (fail error) = fail error := rfl

theorem observe_div [DecidableEq B] :
    observeResult (E := E) (S := S) (B := B) div = div := rfl

theorem observe_failed_iff [DecidableEq B] (r : State.Computation (alloc.vec.Vec B) E S)
    (error : Error) : observeResult r = fail error ↔ r = fail error := by
  cases r with
  | fail _ => simp only [observe_fail, fail.injEq]
  | div => simp only [observe_div, reduceCtorEq]
  | ok pair =>
      rcases pair with ⟨result, after⟩
      cases result <;> simp only [observeResult, State.mapValue, State.chain_return,
        State.chain_refusal, reduceCtorEq]

theorem observe_diverged_iff [DecidableEq B] (r : State.Computation (alloc.vec.Vec B) E S) :
    observeResult r = div ↔ r = div := by
  cases r with
  | fail _ => simp only [observe_fail, reduceCtorEq]
  | div => simp only [observe_div]
  | ok pair =>
      rcases pair with ⟨result, after⟩
      cases result <;> simp only [observeResult, State.mapValue, State.chain_return,
        State.chain_refusal, reduceCtorEq]

theorem observe_retain {F : Type} {P : A → Type} [∀ a, DecidableEq (P a)]
    (r : State.Computation A E S)
    (k : ∀ a, S → State.Computation (alloc.vec.Vec (P a)) F S) :
    State.retain r (fun a s => observeResult (k a s)) =
      State.mapValue (State.Retained.mapPayload (fun _ => observe)) (State.retain r k) :=
  State.Retained.map_retain (fun _ => observe) r k

def pushAll (values : alloc.vec.Vec B) : List B → Result (alloc.vec.Vec B)
  | [] => ok values
  | x :: xs => do
      let next ← values.push x
      pushAll next xs

theorem push_returned (values : alloc.vec.Vec B) (x : B) (next : alloc.vec.Vec B) :
    values.push x = ok next ↔ next.val = values.val ++ [x] := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · rw [ok.injEq]
    constructor
    · rintro rfl; exact List.concat_eq_append
    · intro same
      apply Eq.symm
      apply Subtype.ext
      simpa using same
  · rename_i full
    constructor
    · intro impossible; cases impossible
    · intro same
      have bound := next.property
      rw [same, List.length_append] at bound
      simp only [List.length_singleton] at bound
      simp [bound] at full

theorem pushAll_returned (values : alloc.vec.Vec B) (xs : List B) (next : alloc.vec.Vec B) :
    pushAll values xs = ok next ↔ next.val = values.val ++ xs := by
  induction xs generalizing values with
  | nil =>
      change ok values = ok next ↔ _
      rw [ok.injEq, List.append_nil]
      constructor
      · rintro rfl; rfl
      · intro same; exact (Subtype.ext same).symm
  | cons x xs ih =>
      simp only [pushAll]
      cases pushed : values.push x with
      | fail e =>
          simp only [bind_tc_fail, reduceCtorEq, false_iff]
          intro same
          have bound := next.property
          rw [same, List.length_append, List.length_cons] at bound
          have room : values.val.length < Usize.max := by omega
          have spec := alloc.vec.Vec.push_spec values x room
          simp [WP.spec, WP.theta, pushed] at spec
      | div =>
          unfold alloc.vec.Vec.push at pushed
          dsimp only at pushed
          split at pushed <;> cases pushed
      | ok middle =>
          simp only [bind_tc_ok, ih]
          rw [(push_returned values x middle).mp pushed]
          simp

theorem pushAll_bounded (values : alloc.vec.Vec B) (xs : List B)
    (bound : values.val.length + xs.length ≤ Usize.max) :
    pushAll values xs = ok ⟨values.val ++ xs, by simpa using bound⟩ :=
  (pushAll_returned values xs _).mpr rfl

theorem push_failure (values : alloc.vec.Vec B) (x : B) (error : Error) :
    values.push x = fail error ↔ values.val.length = Usize.max ∧ error = .maximumSizeExceeded := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · rename_i room
    simp only [reduceCtorEq, false_iff, not_and]
    intro full same
    have bound : values.val.length + 1 ≤ Usize.max := by
      simpa using (show (List.concat values.val x).length ≤ Usize.max from by scalar_tac)
    omega
  · rename_i full
    have length := values.property
    have noRoom : ¬ values.val.length + 1 ≤ Usize.max := by
      intro room
      simp [room] at full
    have sameLength : values.val.length = Usize.max := by omega
    simp [sameLength, eq_comm]

theorem pushAll_failed (values : alloc.vec.Vec B) (xs : List B) (error : Error) :
    pushAll values xs = fail error ↔
      Usize.max < values.val.length + xs.length ∧ error = .maximumSizeExceeded := by
  induction xs generalizing values with
  | nil => simp [pushAll, Nat.not_lt.mpr values.property]
  | cons x xs ih =>
      simp only [pushAll]
      cases pushed : values.push x with
      | fail e =>
          obtain ⟨full, rfl⟩ := (push_failure values x e).mp pushed
          simp [full, List.length_cons, eq_comm]
      | div =>
          unfold alloc.vec.Vec.push at pushed
          dsimp only at pushed
          split at pushed <;> cases pushed
      | ok middle =>
          simp only [bind_tc_ok, ih]
          rw [(push_returned values x middle).mp pushed]
          simp only [List.length_append, List.length_cons, List.length_nil]
          simp only [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 xs.length]

theorem pushAll_not_div (values : alloc.vec.Vec B) (xs : List B) : pushAll values xs ≠ div := by
  induction xs generalizing values with
  | nil => simp [pushAll]
  | cons x xs ih =>
      simp only [pushAll]
      cases pushed : values.push x with
      | fail e => simp
      | div =>
          unfold alloc.vec.Vec.push at pushed
          dsimp only at pushed
          split at pushed <;> cases pushed
      | ok middle => exact ih middle

theorem pushAll_observe [DecidableEq B] {values next : alloc.vec.Vec B} {xs : List B}
    (returned : pushAll values xs = ok next) :
    observe next = observe values ∪ xs.toFinset := by
  unfold observe
  rw [(pushAll_returned values xs next).mp returned, List.toFinset_append]

theorem pushAll_covers {r : Table A B} {a : A} {xs : List B} {next : alloc.vec.Vec B}
    (covered : Lists.Covers r a xs) (returned : pushAll (alloc.vec.Vec.new B) xs = ok next) :
    Lists.Covers r a next.val := by
  rw [(pushAll_returned _ xs next).mp returned]
  exact covered

theorem pushAll_comp {D : Type} [Fintype B] {r : Table A B} {s : Table B D} {a : A}
    {values : List B} (tails : B → List D) (first : Lists.Covers r a values)
    (second : ∀ b ∈ values, Lists.Covers s b (tails b))
    (bound : (values.flatMap tails).length ≤ Usize.max) :
    ∃ result, pushAll (alloc.vec.Vec.new D) (values.flatMap tails) = ok result ∧
      Lists.Covers (comp r s) a result.val := by
  have returned := pushAll_bounded (alloc.vec.Vec.new D) (values.flatMap tails) (by simpa using bound)
  exact ⟨_, returned, pushAll_covers (Lists.covers_comp tails first second) returned⟩

/-- This pure model traversal leaves external state unchanged on return. -/
def pushAllState (values : alloc.vec.Vec B) (xs : List B) (before : S) :
    State.Computation (alloc.vec.Vec B) E S :=
  (do
    let next ← pushAll values xs
    ok (.Ok next, before) : Result _)

theorem pushAllState_returned (values : alloc.vec.Vec B) (xs : List B)
    (before after : S) (next : alloc.vec.Vec B) :
    pushAllState (E := E) values xs before = ok (.Ok next, after) ↔
      next.val = values.val ++ xs ∧ before = after := by
  rw [← pushAll_returned values xs next]
  cases evaluated : pushAll values xs <;> simp [pushAllState, evaluated]

theorem pushAllState_refusal (values : alloc.vec.Vec B) (xs : List B)
    (before after : S) (error : E) :
    pushAllState values xs before ≠ ok (.Err error, after) := by
  cases evaluated : pushAll values xs <;> simp [pushAllState, evaluated]

theorem pushAllState_failed (values : alloc.vec.Vec B) (xs : List B)
    (before : S) (error : Error) :
    pushAllState (E := E) values xs before = fail error ↔
      Usize.max < values.val.length + xs.length ∧ error = .maximumSizeExceeded := by
  rw [← pushAll_failed values xs error]
  cases evaluated : pushAll values xs <;> simp [pushAllState, evaluated]

theorem pushAllState_not_div (values : alloc.vec.Vec B) (xs : List B) (before : S) :
    pushAllState (E := E) values xs before ≠ div := by
  cases evaluated : pushAll values xs <;> simp [pushAllState, evaluated]
  exact (pushAll_not_div values xs evaluated).elim

end MinervaExtract.ResultModel.FiniteCollection

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.observe

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.covers_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.covers_iff

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.capacity_necessary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.capacity_necessary

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.observeResult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.observeResult

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.observe_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.observe_success

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.observe_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.observe_refusal

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.observe_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.observe_fail

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.observe_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.observe_div

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.observe_failed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.observe_failed_iff

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.observe_diverged_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.observe_diverged_iff

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.observe_retain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.observe_retain

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.pushAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.pushAll

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.push_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.push_returned

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.pushAll_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.pushAll_returned

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.pushAll_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.pushAll_bounded

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.push_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.push_failure

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.pushAll_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.pushAll_failed

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.pushAll_not_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.pushAll_not_div

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.pushAll_observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.pushAll_observe

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.pushAll_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.pushAll_covers

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.pushAll_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.pushAll_comp

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.pushAllState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.pushAllState

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.pushAllState_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.pushAllState_returned

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.pushAllState_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.pushAllState_refusal

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.pushAllState_failed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.pushAllState_failed

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.pushAllState_not_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.pushAllState_not_div

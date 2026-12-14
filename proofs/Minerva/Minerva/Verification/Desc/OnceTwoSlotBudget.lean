import Minerva.Transition.SingleSlotReplay
import Minerva.Verification.Desc.OnceTwoSlot

set_option autoImplicit false

/-!
# AND at the two native suspension ports

The environment chooses one of four home Stores or the separate foreign
Store. Clients see only the public reply and inventory. On the all-true
entrance, an exact classifier must distinguish changing either cell on its
own. Free discard destroys the opportunity to read that cell.
-/

namespace Minerva.Verification.Desc.OnceTwoSlot

open Minerva.Transition.TypedExitTesting (Client Ending)
open Minerva.Transition.PairedRowSpend (Runs Safe initial ends_iff_exists_runs)
open Minerva.Transition.SingleSlotReplay (Rules replay_of_runs card_le_of_passing_run)
open Minerva.Transition.AffineProbeBudget (Signed)

def target : Entrance → Bool
  | .home left right => left && right
  | .foreign => false

/-- Each command chooses one continuation per public response. The evaluator
uses the deterministic row proved in step_iff, including its paired charge. -/
def evaluate : {d : Nat} → {v : interface.View} → Client interface d v → Entrance → Bool × Nat
  | _, _, .halt pass, _ => (pass, 0)
  | _, _, .act a branch, i =>
    let child := evaluate (branch (answer a.port a.pick.side i)) i
    (child.1, fee a.port i + child.2)

theorem runs_iff_evaluate {d : Nat} {v : interface.View} (c : Client interface d v)
    (i : Entrance) (e : Ending Empty) (k : Nat) :
    Runs pricing c i e k ↔ e = .verdict (evaluate c i).1 ∧ k = (evaluate c i).2 := by
  induction c generalizing k with
  | halt => rfl
  | act a branch ih =>
    constructor
    · rintro (⟨z, _, _⟩ | ⟨r, j, inc, rest, row, run, rfl⟩)
      · exact z.elim
      · obtain ⟨reply, state, charge⟩ := (step_iff ..).1 row
        change Entrance at j
        subst j
        subst inc
        subst r
        obtain ⟨verdict, cost⟩ := (ih _ _).1 run
        exact ⟨verdict, congrArg (_ + ·) cost⟩
    · rintro ⟨verdict, rfl⟩
      exact Or.inr ⟨_, i, _, _, (step_iff ..).2 ⟨rfl, rfl, rfl⟩,
        (ih _ _).2 ⟨verdict, rfl⟩, rfl⟩

private theorem signs_iff {d : Nat} (c : Client interface d .both) :
    Signed Empty.elim c (fun i => target i = true) (fun i => target i = false) ↔
      ∀ i, (evaluate c i).1 = target i := by
  rw [Minerva.Transition.PairedRowSpend.signed_iff_priced pricing]
  constructor
  · rintro ⟨pos, neg⟩ i
    cases sign : target i with
    | true =>
      exact pos i sign _ _ ((runs_iff_evaluate ..).2 ⟨rfl, rfl⟩)
    | false =>
      obtain ⟨e, k, run, reject⟩ := neg i sign
      obtain ⟨rfl, _⟩ := (runs_iff_evaluate ..).1 run
      change ¬ (evaluate c i).1 = true at reject
      exact Bool.eq_false_iff.mpr reject
  · intro correct
    constructor
    · intro i hi e k run
      obtain ⟨rfl, _⟩ := (runs_iff_evaluate ..).1 run
      exact (correct i).trans hi
    · intro i hi
      refine ⟨_, _, (runs_iff_evaluate ..).2 ⟨rfl, rfl⟩, ?_⟩
      change ¬ (evaluate c i).1 = true
      rw [correct i, hi]
      decide

/-- Short-circuit AND. Only a returned true on the left reaches the right port. -/
def andClient : Client interface 2 .both :=
  .act ⟨.first .left, .force⟩ fun
    | none => .halt false
    | some false => .halt false
    | some true => .act ⟨.last .left .force, .force⟩ fun
      | none => .halt false
      | some bit => .halt bit

def andCost : Entrance → Nat
  | .home true _ => 2
  | .home false _ => 1
  | .foreign => 0

/-- All four bit pairs have their AND verdict. The additional foreign entrance
rejects on the genuine, free, first-call startup refusal. -/
theorem and_runs_iff (i : Entrance) (e : Ending Empty) (k : Nat) :
    Runs pricing andClient i e k ↔ e = .verdict (target i) ∧ k = andCost i := by
  rw [runs_iff_evaluate]
  cases i with
  | foreign => rfl
  | home l r => cases l <;> cases r <;> rfl

theorem budget_two_witness :
    Signed Empty.elim andClient (fun i => target i = true) (fun i => target i = false) ∧
    Safe pricing andClient (initial (fun _ => True)) 2 := by
  constructor
  · apply (signs_iff _).2
    intro i
    cases i with
    | foreign => rfl
    | home l r => cases l <;> cases r <;> rfl
  · apply (Minerva.Transition.PairedRowSpend.safe_initial_iff ..).2
    intro i _ e k run
    obtain ⟨_, rfl⟩ := (and_runs_iff ..).1 run
    cases i with
    | foreign => decide
    | home l r => cases l <;> cases r <;> decide

private def oriented : Side → Bool → Bool → Entrance
  | .left, here, there => .home here there
  | .right, here, there => .home there here

private inductive Twin : Side → Entrance → Entrance → Prop where
  | home (slot : Side) (a b other : Bool) :
    Twin slot (oriented slot a other) (oriented slot b other)
  | foreign (slot : Side) : Twin slot .foreign .foreign

/-- A delivered force bit, including false, observes the addressed slot. -/
private def observation {v : View} (a : Command v) : Reply a.port → Option Side :=
  match a with
  | ⟨pick, .force⟩ => fun reply => reply.map (fun _ => pick.side)
  | ⟨_, .discard⟩ => fun _ => none

private theorem answer_eq_of_uncredited {v : View} {s twin : Entrance} {slot : Side}
    (a : Command v) (related : Twin slot s twin)
    (uncredited : observation a (answer a.port a.pick.side s) ≠ some slot) :
    answer a.port a.pick.side twin = answer a.port a.pick.side s := by
  obtain ⟨pick, port⟩ := a
  cases related with
  | foreign => rfl
  | home l r other =>
    cases port with
    | discard => cases slot <;> rfl
    | force =>
      cases slot <;> cases side : pick.side <;>
        simp [observation, answer, oriented, side] at uncredited ⊢ <;> rfl

private def singleSlotRules : Rules pricing Side where
  related slot := fun {_} => Twin slot
  credit _ a out _ := match out with
    | .inl ⟨reply, _⟩ => observation a reply
    | .inr reason => reason.elim
  paid := by
    intro v s a out k slot row credit
    rcases out with ⟨reply, t⟩ | reason
    · change Step s a reply t k at row
      obtain ⟨rfl, _, rfl⟩ := (step_iff ..).1 row
      obtain ⟨pick, port⟩ := a
      cases s with
      | home =>
        cases port with
        | force => exact Nat.le_refl 1
        | discard => cases credit
      | foreign => cases port <;> cases credit
    · exact reason.elim
  continuing := by
    intro v slot s twin a reply t k related row uncredited
    change Step s a reply t k at row
    obtain ⟨rfl, ht, _⟩ := (step_iff ..).1 row
    change Entrance at t
    subst t
    have matched := answer_eq_of_uncredited a related uncredited
    exact ⟨twin, fee a.port twin, (step_iff ..).2 ⟨matched.symm, rfl, rfl⟩, related⟩
  terminal := by
    intro _ _ _ _ _ reason
    exact reason.elim

/-- The free left discard replays on the left-bit twin and changes its Store. -/
theorem free_discard_replays :
    let c : Client interface 1 .both :=
      .act ⟨.first .left, .discard⟩ fun
        | none => .halt false
        | some () => .halt true
    Runs pricing c (.home true true) (.verdict true) 0 ∧
      Runs pricing c (.home false true) (.verdict true) 0 ∧
      store (.one .left .discard) (.home false true) ≠ store .both (.home false true) := by
  intro c
  have positive : Runs pricing c (.home true true) (.verdict true) 0 :=
    (runs_iff_evaluate ..).2 ⟨rfl, rfl⟩
  obtain ⟨seen, length, replay⟩ := replay_of_runs singleSlotRules c positive
  have empty : seen = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero length)
  subst seen
  obtain ⟨k, twinRun⟩ := replay .left _ (Twin.home .left true false true) (by simp)
  have charge := ((runs_iff_evaluate ..).1 twinRun).2
  change k = 0 at charge
  subst k
  exact ⟨positive, twinRun, (discard_effect (.first .left) false true).2.2.2.2⟩

local instance : Fintype Side where
  elems := {.left, .right}
  complete slot := by cases slot <;> simp

/-- Any passing all-true run of an exact home-AND client pays for both slots. -/
theorem all_true_run_requires_two {d : Nat} (c : Client interface d .both)
    (correct : ∀ l r, (evaluate c (.home l r)).1 = (l && r))
    {k : Nat} (run : Runs pricing c (.home true true) (.verdict true) k) :
    2 ≤ k := by
  have related (slot : Side) :
      singleSlotRules.related slot (v := .both) (.home true true) (oriented slot false true) := by
    cases slot <;> exact Twin.home _ _ _ _
  have blocked (slot : Side) : ¬ c.MayPass Empty.elim (oriented slot false true) := by
    rintro ⟨e, ends, accepted⟩
    obtain ⟨l, matched⟩ := (ends_iff_exists_runs pricing _ _ _).1 ends
    obtain ⟨rfl, _⟩ := (runs_iff_evaluate ..).1 matched
    change (evaluate c (oriented slot false true)).1 = true at accepted
    cases slot with
    | left => exact Bool.noConfusion ((correct false true).symm.trans accepted)
    | right => exact Bool.noConfusion ((correct true false).symm.trans accepted)
  have bound := card_le_of_passing_run singleSlotRules Empty.elim run rfl
    (fun slot => oriented slot false true) related blocked
  have two : Fintype.card Side = 2 := by decide
  exact two ▸ bound

/-- The budget lower bound holds at the all-true entrance. -/
theorem exact_requires_two {d : Nat} (c : Client interface d .both)
    (correct : ∀ l r, (evaluate c (.home l r)).1 = (l && r)) :
    2 ≤ (evaluate c (.home true true)).2 :=
  all_true_run_requires_two c correct
    ((runs_iff_evaluate ..).2 ⟨congrArg Ending.verdict (correct true true).symm, rfl⟩)

/-- Every finite-depth client loses at budget one, even with unrestricted
retries of a refused force or discard. The contradiction is a complete run
on the all-true home entrance. -/
theorem budget_one_losing_certificate {d : Nat} (c : Client interface d .both) :
    ¬ (Signed Empty.elim c (fun i => target i = true) (fun i => target i = false) ∧
      Safe pricing c (initial (fun _ => True)) 1) := by
  rintro ⟨signed, safe⟩
  have cost := exact_requires_two c (fun l r => (signs_iff _).1 signed (.home l r))
  have bound := (Minerva.Transition.PairedRowSpend.safe_initial_iff ..).1 safe
    (.home true true) trivial _ _ ((runs_iff_evaluate ..).2 ⟨rfl, rfl⟩)
  omega

end Minerva.Verification.Desc.OnceTwoSlot

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.target' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.target

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.evaluate

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.runs_iff_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.runs_iff_evaluate

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.andClient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.andClient

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.andCost' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.andCost

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.and_runs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.and_runs_iff

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.budget_two_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.budget_two_witness

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.free_discard_replays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.free_discard_replays

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.all_true_run_requires_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.all_true_run_requires_two

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.exact_requires_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.exact_requires_two

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.budget_one_losing_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.budget_one_losing_certificate

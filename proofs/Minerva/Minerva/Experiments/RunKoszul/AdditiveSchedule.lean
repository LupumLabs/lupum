import Minerva.Experiments.RunKoszul.EndingCells
import Mathlib.Data.Fintype.Basic

/-!
# Additive schedules on three chains

The input lists the prefix heights of each nonempty chain. A state records
how many events have occurred on each chain. Legal steps increment exactly
one coordinate, and the declared exchanges are precisely the safe squares
on distinct axes.
-/

namespace Minerva.Experiments.RunKoszul.AdditiveSchedule

open EndingCells

inductive Axis where
  | a | b | c
  deriving DecidableEq, Repr

instance : Ord Axis where
  compare := compareOn Axis.ctorIdx

instance : Std.TransOrd Axis :=
  inferInstanceAs (Std.TransCmp (compareOn Axis.ctorIdx))

instance : Std.LawfulEqOrd Axis where
  compare_self := by
    intro axis
    cases axis <;> rfl
  eq_of_compare := by
    intro first second
    cases first <;> cases second <;> decide

structure Progress where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

namespace Progress

def zero : Progress := ⟨0, 0, 0⟩

def count (p : Progress) : Axis → Nat
  | .a => p.a
  | .b => p.b
  | .c => p.c

def advance (p : Progress) : Axis → Progress
  | .a => { p with a := p.a + 1 }
  | .b => { p with b := p.b + 1 }
  | .c => { p with c := p.c + 1 }

@[simp] theorem count_zero (axis : Axis) : zero.count axis = 0 := by
  cases axis <;> rfl

@[simp] theorem count_advance_same (p : Progress) (axis : Axis) :
    (p.advance axis).count axis = p.count axis + 1 := by
  cases axis <;> rfl

theorem count_advance_of_ne (p : Progress) {axis other : Axis} (different : axis ≠ other) :
    (p.advance axis).count other = p.count other := by
  cases axis <;> cases other <;> first | rfl | exact False.elim (different rfl)

theorem advance_comm (p : Progress) (first second : Axis) :
    (p.advance first).advance second = (p.advance second).advance first := by
  cases first <;> cases second <;> rfl

theorem advance_ne_self (p : Progress) (axis : Axis) : p.advance axis ≠ p := by
  intro same
  have counter := congrArg (fun q => q.count axis) same
  rw [count_advance_same] at counter
  omega

/-- The progress of a word before checking bounds and load. -/
def follow (p : Progress) (word : List Axis) : Progress := word.foldl advance p

@[simp] theorem follow_nil (p : Progress) : p.follow [] = p := rfl

@[simp] theorem follow_cons (p : Progress) (axis : Axis) (tail : List Axis) :
    p.follow (axis :: tail) = (p.advance axis).follow tail := rfl

theorem follow_append (p : Progress) (head tail : List Axis) :
    p.follow (head ++ tail) = (p.follow head).follow tail := List.foldl_append

theorem follow_count (p : Progress) (word : List Axis) (axis : Axis) :
    (p.follow word).count axis = p.count axis + word.count axis := by
  induction word generalizing p with
  | nil => simp
  | cons first tail ih =>
    rw [follow_cons, ih]
    by_cases same : first = axis
    · subst first
      simp only [count_advance_same, List.count_cons_self]
      omega
    · rw [count_advance_of_ne p same, List.count_cons_of_ne same]

end Progress

namespace Profile

/-- Read a height. Admitted profiles provide an entry at every in-bounds index. -/
def readHeight (heights : List Nat) (index : Nat) : Nat := heights[index]?.getD 0

/-- Natural heights encode nonnegative prefixes, with each change exactly one unit. -/
def Admissible (length : Nat) (heights : List Nat) : Prop :=
  0 < length ∧ heights.length = length + 1 ∧ readHeight heights 0 = 0 ∧
    readHeight heights length = 0 ∧ ∀ k : Fin length,
      readHeight heights (k.val + 1) = readHeight heights k.val + 1 ∨
      readHeight heights k.val = readHeight heights (k.val + 1) + 1

instance (length : Nat) (heights : List Nat) : Decidable (Admissible length heights) := by
  unfold Admissible
  infer_instance

end Profile

structure Profile where
  length : Nat
  heights : List Nat
  admitted : Profile.Admissible length heights

namespace Profile

def height (profile : Profile) (index : Nat) : Nat := readHeight profile.heights index

@[simp] theorem height_zero (profile : Profile) : profile.height 0 = 0 :=
  profile.admitted.2.2.1

@[simp] theorem height_end (profile : Profile) : profile.height profile.length = 0 :=
  profile.admitted.2.2.2.1

theorem unit_effect (profile : Profile) {k : Nat} (within : k < profile.length) :
    (profile.height (k + 1) : Int) - (profile.height k : Int) = 1 ∨
    (profile.height (k + 1) : Int) - (profile.height k : Int) = -1 := by
  rcases profile.admitted.2.2.2.2 ⟨k, within⟩ with up | down
  · left
    change profile.height (k + 1) = profile.height k + 1 at up
    omega
  · right
    change profile.height k = profile.height (k + 1) + 1 at down
    omega

end Profile

structure Model where
  a : Profile
  b : Profile
  c : Profile
  cap : Nat

namespace Model

def profile (M : Model) : Axis → Profile
  | .a => M.a
  | .b => M.b
  | .c => M.c

def target (M : Model) : Progress := ⟨M.a.length, M.b.length, M.c.length⟩

@[simp] theorem target_count (M : Model) (axis : Axis) :
    M.target.count axis = (M.profile axis).length := by
  cases axis <;> rfl

def inside (M : Model) (p : Progress) : Prop :=
  p.a ≤ M.a.length ∧ p.b ≤ M.b.length ∧ p.c ≤ M.c.length

def load (M : Model) (p : Progress) : Nat :=
  M.a.height p.a + M.b.height p.b + M.c.height p.c

def safe (M : Model) (p : Progress) : Prop := M.inside p ∧ M.load p ≤ M.cap

instance (M : Model) (p : Progress) : Decidable (M.safe p) := by
  unfold safe inside
  infer_instance

theorem safe_zero (M : Model) : M.safe .zero := by
  simp [safe, inside, load, Progress.zero]

theorem safe_target (M : Model) : M.safe M.target := by
  simp [safe, inside, load, target]

def step (M : Model) (p : Progress) (axis : Axis) : Option Progress :=
  if M.safe p ∧ M.safe (p.advance axis) then some (p.advance axis) else none

theorem step_eq_some_iff (M : Model) {p q : Progress} {axis : Axis} :
    M.step p axis = some q ↔ M.safe p ∧ M.safe (p.advance axis) ∧ q = p.advance axis := by
  by_cases h : M.safe p ∧ M.safe (p.advance axis)
  · simp [step, h, eq_comm]
  · simp only [step, h, if_false, reduceCtorEq, false_iff]
    exact fun ⟨hp, hq, _⟩ => h ⟨hp, hq⟩

/-- The four safe corners of a cross-axis positive unit square. -/
def safeSquare (M : Model) (p : Progress) (firstAxis secondAxis : Axis) : Prop :=
  firstAxis ≠ secondAxis ∧ M.safe p ∧ M.safe (p.advance firstAxis) ∧ M.safe (p.advance secondAxis) ∧
    M.safe ((p.advance firstAxis).advance secondAxis)

instance (M : Model) (p : Progress) (firstAxis secondAxis : Axis) : Decidable (M.safeSquare p firstAxis secondAxis) := by
  unfold safeSquare
  infer_instance

def automaton (M : Model) : Automaton Progress Axis where
  step := M.step
  declared := M.safeSquare
  symmetric := by
    rintro p firstAxis secondAxis ⟨different, source, first, second, top⟩
    exact ⟨different.symm, source, second, first, p.advance_comm firstAxis secondAxis ▸ top⟩
  irreflexive _ _ square := square.1 rfl
  square := by
    rintro p firstAxis secondAxis ⟨_, source, first, second, top⟩
    have otherTop : M.safe ((p.advance secondAxis).advance firstAxis) :=
      p.advance_comm firstAxis secondAxis ▸ top
    have sa := (M.step_eq_some_iff).mpr ⟨source, first, rfl⟩
    have sb := (M.step_eq_some_iff).mpr ⟨source, second, rfl⟩
    have sab := (M.step_eq_some_iff).mpr ⟨first, top, rfl⟩
    have sba := (M.step_eq_some_iff).mpr ⟨second, otherTop, p.advance_comm firstAxis secondAxis⟩
    refine ⟨(p.advance firstAxis).advance secondAxis, ?_, ?_⟩
    · rw [sa]
      exact sab
    · rw [sb]
      exact sba

instance (M : Model) (p : Progress) (firstAxis secondAxis : Axis) :
    Decidable (M.automaton.declared p firstAxis secondAxis) :=
  inferInstanceAs (Decidable (M.safeSquare p firstAxis secondAxis))

theorem declared_iff (M : Model) {p : Progress} {firstAxis secondAxis : Axis} :
    M.automaton.declared p firstAxis secondAxis ↔
      firstAxis ≠ secondAxis ∧ M.safe p ∧ M.safe (p.advance firstAxis) ∧ M.safe (p.advance secondAxis) ∧
        M.safe ((p.advance firstAxis).advance secondAxis) := Iff.rfl

/-- A cross-axis swap is declared exactly when both orders can run. -/
theorem declared_iff_executable_orders (M : Model) {p : Progress} {firstAxis secondAxis : Axis} :
    M.automaton.declared p firstAxis secondAxis ↔ firstAxis ≠ secondAxis ∧ ∃ corner,
      (M.step p firstAxis >>= fun next => M.step next secondAxis) = some corner ∧
      (M.step p secondAxis >>= fun next => M.step next firstAxis) = some corner := by
  constructor
  · intro declared
    exact ⟨(M.declared_iff.mp declared).1, M.automaton.square declared⟩
  · rintro ⟨different, corner, forward, backward⟩
    obtain ⟨first, firstStep, lastStep⟩ := Option.bind_eq_some_iff.mp forward
    obtain ⟨second, otherStep, _⟩ := Option.bind_eq_some_iff.mp backward
    obtain ⟨bottom, safeFirst, rfl⟩ := M.step_eq_some_iff.mp firstStep
    obtain ⟨_, safeSecond, rfl⟩ := M.step_eq_some_iff.mp otherStep
    exact M.declared_iff.mpr
      ⟨different, bottom, safeFirst, safeSecond, (M.step_eq_some_iff.mp lastStep).2.1⟩

theorem execute_eq_some_follow (M : Model) {p q : Progress} {word : List Axis}
    (ran : M.automaton.execute p word = some q) : q = p.follow word := by
  induction word generalizing p with
  | nil => exact (Option.some.inj ran).symm
  | cons axis tail ih =>
    change (M.step p axis >>= fun next => M.automaton.execute next tail) = some q at ran
    obtain ⟨next, moved, reached⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, rfl⟩ := M.step_eq_some_iff.mp moved
    exact ih reached

theorem execute_target_safe (M : Model) {p q : Progress} {word : List Axis}
    (start : M.safe p) (ran : M.automaton.execute p word = some q) : M.safe q := by
  induction word generalizing p with
  | nil =>
    have same := Option.some.inj ran
    exact same ▸ start
  | cons axis tail ih =>
    change (M.step p axis >>= fun next => M.automaton.execute next tail) = some q at ran
    obtain ⟨next, moved, reached⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, safe, rfl⟩ := M.step_eq_some_iff.mp moved
    exact ih safe reached

def execute (M : Model) (word : List Axis) : Option Progress :=
  M.automaton.execute .zero word

abbrev Complete (M : Model) :=
  { run : Run M.automaton Progress.zero // run.target = M.target }

def completeOf (M : Model) (word : List Axis) (ran : M.execute word = some M.target) :
    M.Complete :=
  ⟨⟨word, M.target, ran⟩, rfl⟩

def checkComplete (M : Model) (word : List Axis) : Bool :=
  decide (M.execute word = some M.target)

theorem checkComplete_iff (M : Model) {word : List Axis} :
    M.checkComplete word = true ↔ M.execute word = some M.target := by
  simp [checkComplete]

theorem complete_execute (M : Model) (run : M.Complete) :
    M.execute run.1.word = some M.target :=
  run.1.executed.trans (congrArg some run.2)

theorem complete_count (M : Model) (run : M.Complete) (axis : Axis) :
    run.1.word.count axis = (M.profile axis).length := by
  have progress := congrArg (fun p => p.count axis)
    (M.execute_eq_some_follow (M.complete_execute run))
  simpa [Progress.follow_count] using progress.symm

end Model

/-- The immutable event name, with a one-based ordinal on its chain. -/
structure Marker where
  axis : Axis
  ordinal : Nat
  deriving DecidableEq, Repr

def Marker.Valid (m : Marker) (M : Model) : Prop :=
  0 < m.ordinal ∧ m.ordinal ≤ (M.profile m.axis).length

instance (m : Marker) (M : Model) : Decidable (m.Valid M) := by
  unfold Marker.Valid
  infer_instance

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveSchedule.Model.declared_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Model.declared_iff

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveSchedule.Model.declared_iff_executable_orders' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Model.declared_iff_executable_orders

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveSchedule.Profile.unit_effect' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Profile.unit_effect

end Minerva.Experiments.RunKoszul.AdditiveSchedule

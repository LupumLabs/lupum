import Minerva.Process.Deadlock.Clock.Product
import Minerva.Process.Deadlock.Clock.Defs

/-!
# A clock and one thread per counter: a cover by 35 products per plane

## The question

`table n cs` has as many excluded pairs as its words are long. Which products of value sets
exclude enough of them to keep the reachable vectors? The walls suffice, and they are periodic:
next to a band the difference of the two counters is 9 or 2 modulo the spacing, and rows and
windows repeat with the period.

## What the module owns

* `IsRow`, `One`: the clock stands on a row; a check on one counter with one value.
* `ClockA`, `ClockB`: the two sides of the 35 products of a clock plane. Product 0: the clock at
  1 against values off its bands. Product 1: the clock from 2 on against value 1. Products 2 to
  11 and 12 to 21: one residue of the clock off the rows against the residue 9, respectively 2,
  further. Products 22, 23, 24: below a row, above a row, leaving a row. Products 25 to 34: the
  cut bands, by offset in the window and by slack.
* `PairA`, `PairB`: the two sides of the 5 products of a plane of two counter threads, one per
  offset in the window; products of different checks share a lock.
* `SideCore`, `tableP`: the product maze, with the step words of `table`.

## Non-claims

No theorem here; `Few` proves that `tableP` reaches `goal` iff the machine accepts. The cover is
not exact: in a plane of two counter threads a product also excludes pairs that `table` allows
(one check's window against another check's values); they stand on no run to the goal.
-/

namespace Minerva.Process.Deadlock.Clock

open Minerva.Process.Deadlock.Exclusion

variable {k : ℕ}

section Sides

variable (n : ℕ) (cs : List (Check k))

/-- The clock stands on a row. -/
def IsRow (x : ℕ) : Prop := ∃ i, i ≤ cs.length ∧ x = row k n i

/-- The check is on the one counter of thread `t`, with one value in range. -/
def One (c : Check k) (t : ℕ) : Prop :=
  c.c1 = c.c2 ∧ c.r1 = c.r2 ∧ c.r1 ≤ n ∧ c.c1.val + 1 = t

/-- The clock side of product `c` of the plane of the clock and thread `t`. -/
def ClockA (t c x : ℕ) : Prop :=
  if c = 0 then x = 1
  else if c = 1 then 2 ≤ x
  else if c < 22 then x % 10 = (c - 2) % 10 ∧ ¬IsRow n cs x
  else if c < 24 then IsRow n cs x
  else if c = 24 then ∃ i, i ≤ cs.length ∧ x = row k n i + 1
  else ∃ ci ∈ cs.zipIdx, One n ci.1 t ∧ x = win k n ci.2 + (c - 25) / 2

/-- The side of thread `t` in product `c` of its clock plane. -/
def ClockB (t c y : ℕ) : Prop :=
  if c = 0 then ¬Band k n t 1 y
  else if c = 1 then y = 1
  else if c < 12 then y % 10 = (c - 2 + 9) % 10
  else if c < 22 then y % 10 = (c - 12 + 2) % 10
  else if c = 22 then ∃ i, i ≤ cs.length ∧ y + 1 = row k n i
  else if c = 23 then ∃ i, i ≤ cs.length ∧ y = row k n i + lead k n t n + 2
  else if c = 24 then ∃ i, i ≤ cs.length ∧ row k n i ≤ y ∧ y ≤ row k n i + lead k n t n + 1 ∧
    ¬Band k n t (row k n i + 1) y
  else ∃ ci ∈ cs.zipIdx, One n ci.1 t ∧
    y = win k n ci.2 + (c - 25) / 2 + lead k n t ci.1.r1 + (c - 25) % 2

/-- The side of thread `t` in product `c` of the plane of counter threads `t < u`. -/
def PairA (t u c x : ℕ) : Prop :=
  c < 5 ∧ ∃ ci ∈ cs.zipIdx, ci.1.r1 ≤ n ∧ ci.1.r2 ≤ n ∧
    ((ci.1.c1.val + 1 = t ∧ ci.1.c2.val + 1 = u ∧ x = win k n ci.2 + lead k n t ci.1.r1 + c) ∨
      (ci.1.c1.val + 1 = u ∧ ci.1.c2.val + 1 = t ∧ x = win k n ci.2 + lead k n t ci.1.r2 + c))

/-- The side of thread `u` in product `c` of the plane of counter threads `t < u`. -/
def PairB (t u c y : ℕ) : Prop :=
  c < 5 ∧ ∃ ci ∈ cs.zipIdx, ci.1.r1 ≤ n ∧ ci.1.r2 ≤ n ∧
    ((ci.1.c1.val + 1 = t ∧ ci.1.c2.val + 1 = u ∧
        win k n ci.2 + lead k n u ci.1.r2 + c ≤ y + 3 ∧
        y ≤ win k n ci.2 + lead k n u ci.1.r2 + c + 3) ∨
      (ci.1.c1.val + 1 = u ∧ ci.1.c2.val + 1 = t ∧
        win k n ci.2 + lead k n u ci.1.r1 + c ≤ y + 3 ∧
        y ≤ win k n ci.2 + lead k n u ci.1.r1 + c + 3))

/-- The side of thread `i` in product `c` of the pair `{i, j}`, by thread index. -/
def SideCore (i j c p : ℕ) : Prop :=
  if i = 0 then (if j = 0 then False else ClockA n cs j c p)
  else if j = 0 then ClockB n cs i c p
  else if i < j then PairA n cs i j c p
  else if j < i then PairB n cs j i c p
  else False

instance (x : ℕ) : Decidable (IsRow n cs x) := by unfold IsRow; infer_instance
instance (c : Check k) (t : ℕ) : Decidable (One n c t) := by unfold One; infer_instance
instance (t c x : ℕ) : Decidable (ClockA n cs t c x) := by unfold ClockA; infer_instance
instance (t c y : ℕ) : Decidable (ClockB n cs t c y) := by unfold ClockB; infer_instance
instance (t u c x : ℕ) : Decidable (PairA n cs t u c x) := by unfold PairA; infer_instance
instance (t u c y : ℕ) : Decidable (PairB n cs t u c y) := by unfold PairB; infer_instance
instance (i j c p : ℕ) : Decidable (SideCore n cs i j c p) := by unfold SideCore; infer_instance

end Sides

/-- The product maze: the step words of `table`, 35 products per pair of threads. -/
def tableP (n : ℕ) (cs : List (Check k)) : PMaze (Fin (k + 1)) 35 where
  steps := stepWord n cs.length
  side i j c p :=
    decide (0 < p ∧ p < rounds k n cs.length i.val ∧ SideCore n cs i.val j.val c.val p)
  irrefl := (table n cs).irrefl
  zero_free i j c := by simp
  last_free i j c := by
    rw [count_stepWord]
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]

end Minerva.Process.Deadlock.Clock

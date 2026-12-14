import Minerva.Process.Deadlock.RoundRobin

/-!
# A clock, a token and one thread per counter: the table

## The question

`Clock` shows that reaching a position vector with `k + 1` lock threads is as hard as acceptance
of a nondecreasing counter machine with `k` counters. Its rejected choices leave dead ends, so it
says nothing about deadlock. Is there a table whose only dead end is reached iff the machine
accepts?

## What the module owns

* `g`, `top`, `stride`, `period`, `free`, `time`, `col`, `tailStart`, `meet`, `wallP`, `wall`,
  `rounds`: the arithmetic. Thread `0` is the clock C, thread `1` the token thread P, thread
  `a + 2` carries counter `a` as its lead `g w` over the clock. P carries the number of checks
  passed as its lead `j * stride` over the clock.
* `BandP`, `RowP`, `LegalP`: plane (C, P). P changes band on the row of a rule, while the clock
  stands at the time of the rule.
* `BandR`, `RowR`, `LegalR`: plane (C, counter thread): bands and free rows, then the tail, where
  a counter thread runs free above the clock and only the last one is bounded.
* `Box`, `WallP`, `BadP`: plane (P, counter thread): the box of a rule stops P at the first cell
  of the row iff the guarded counter holds the forbidden value; the wall of P.
* `BadR`: plane of two consecutive counter threads: the wall.
* `Core`, `table`, `target`: the maze over `Fin (k + 3)` for `k + 1` counters and its dead end.

## Non-claims

No theorem here beyond symmetry. `Main` proves that `target` is the only dead end and that it is
reached iff the machine accepts. A check that names a value above `n` never rejects. Machines
without counters are not covered: the wait cycle needs a counter thread.

## Citations

Bodlaender, Groenland, Nederlof, Swennenhuis, Inform. Comput. 300 (2024) 105195, Section 3.4 and
Theorem 14 (Accepting NNCCM). The table is the candidate found by exact search in the Q480
stuck-table note of 15 November 2026 (a research note outside the repository), restated.
-/

namespace Minerva.Process.Deadlock.Token

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock.Clock (Check AcceptsFrom Accepts)

variable {k : ℕ}

/-- Band spacing of the counter threads. -/
def g : ℕ := 10

/-- The largest lead of a counter thread. -/
def top (n : ℕ) : ℕ := g * n

/-- Band spacing of the token thread. -/
def stride (n : ℕ) : ℕ := 2 * top n + 20

/-- Clock rounds per check. -/
def period (n : ℕ) : ℕ := top n + 18

/-- The free row of check `q`, where the counters may grow. -/
def free (n q : ℕ) : ℕ := 2 + q * period n

/-- The clock time of rule `s` (`0` or `1`) of check `q`. -/
def time (n q s : ℕ) : ℕ := free n q + 4 + s * (top n + 8)

/-- The column of P at which rule `s` of check `q` is tested. -/
def col (n q s : ℕ) : ℕ := time n q s + q * stride n + 2

/-- The clock round at which the tail starts, after `r` checks. -/
def tailStart (n r : ℕ) : ℕ := free n r + 4

/-- The clock round of the dead end. -/
def meet (n r : ℕ) : ℕ := tailStart n r + 2

/-- The wall of the token thread. -/
def wallP (n r : ℕ) : ℕ := meet n r + r * stride n

/-- The wall of the counter threads. -/
def wall (n r : ℕ) : ℕ := meet n r + top n + 3

/-- Rounds of thread `t`. -/
def rounds (n r t : ℕ) : ℕ :=
  if t = 0 then meet n r + 2 else if t = 1 then wallP n r + 2 else wall n r + 2

/-- Plane (C, P), bands: P leads the clock by `j` strides; band `j ≥ 1` exists from the first
rule of check `j - 1` on. -/
def BandP (n r x y : ℕ) : Prop :=
  ∃ j, j ≤ r ∧ (y = x + j * stride n ∨ y = x + j * stride n + 1) ∧
    (j = 0 ∨ time n (j - 1) 0 ≤ x)

/-- Plane (C, P), rows: at the time of a rule of check `q`, from band `q` to band `q + 1`. -/
def RowP (n r x y : ℕ) : Prop :=
  ∃ q, q < r ∧ ∃ s, s ≤ 1 ∧ x = time n q s ∧ x + q * stride n ≤ y ∧
    y ≤ x + (q + 1) * stride n + 1

/-- Legal cells of plane (C, P). -/
def LegalP (n r x y : ℕ) : Prop := BandP n r x y ∨ RowP n r x y

/-- Plane (C, counter thread), bands. -/
def BandR (n x y : ℕ) : Prop := ∃ w, w ≤ n ∧ (y = x + g * w ∨ y = x + g * w + 1)

/-- Plane (C, counter thread), free rows. -/
def RowR (n r x y : ℕ) : Prop := ∃ q, q < r ∧ x = free n q ∧ x ≤ y ∧ y ≤ x + top n + 1

/-- Legal cells of plane (C, counter thread `a` of `k + 1`): bands and free rows, then the tail. -/
def LegalR (n r k a x y : ℕ) : Prop :=
  if x < tailStart n r then BandR n x y ∨ RowR n r x y
  else x ≤ y + 1 ∧ (a = k → y ≤ x + top n + 1)

/-- Plane (P, counter thread `a`): the boxes of the rules guarded by counter `a`. -/
def Box (n : ℕ) (cs : List (Check (k + 1))) (a x y : ℕ) : Prop :=
  ∃ ci ∈ cs.zipIdx,
    (ci.1.c1.val = a ∧ ci.1.r1 ≤ n ∧ x = col n ci.2 0 ∧
        time n ci.2 0 + g * ci.1.r1 ≤ y + 2 ∧ y ≤ time n ci.2 0 + g * ci.1.r1 + 2) ∨
      (ci.1.c2.val = a ∧ ci.1.r2 ≤ n ∧ x = col n ci.2 1 ∧
        time n ci.2 1 + g * ci.1.r2 ≤ y + 2 ∧ y ≤ time n ci.2 1 + g * ci.1.r2 + 2)

/-- Plane (P, first counter thread): the wall of P. -/
def WallP (n r a x y : ℕ) : Prop := a = 0 ∧ x = wallP n r ∧ 1 ≤ y ∧ y ≤ wall n r

/-- Excluded cells of plane (P, counter thread `a`). -/
def BadP (n : ℕ) (cs : List (Check (k + 1))) (a x y : ℕ) : Prop :=
  Box n cs a x y ∨ WallP n cs.length a x y

/-- Excluded cells of the plane of counter threads `a < b`: the wall of `a` when `b = a + 1`. -/
def BadR (n r a b x y : ℕ) : Prop := b = a + 1 ∧ x = wall n r ∧ 1 ≤ y ∧ y ≤ wall n r

/-- Excluded cells by thread index: `p` is the counter of `i` against `j`, `q` the converse. -/
def Core (n : ℕ) (cs : List (Check (k + 1))) (i j p q : ℕ) : Prop :=
  if i = j then False
  else if i = 0 then
    (if j = 1 then ¬LegalP n cs.length p q else ¬LegalR n cs.length k (j - 2) p q)
  else if j = 0 then
    (if i = 1 then ¬LegalP n cs.length q p else ¬LegalR n cs.length k (i - 2) q p)
  else if i = 1 then BadP n cs (j - 2) p q
  else if j = 1 then BadP n cs (i - 2) q p
  else if i < j then BadR n cs.length (i - 2) (j - 2) p q
  else BadR n cs.length (j - 2) (i - 2) q p

instance (n r x y : ℕ) : Decidable (BandP n r x y) := by unfold BandP; infer_instance
instance (n r x y : ℕ) : Decidable (RowP n r x y) := by unfold RowP; infer_instance
instance (n r x y : ℕ) : Decidable (LegalP n r x y) := by unfold LegalP; infer_instance
instance (n x y : ℕ) : Decidable (BandR n x y) := by unfold BandR; infer_instance
instance (n r x y : ℕ) : Decidable (RowR n r x y) := by unfold RowR; infer_instance
instance (n r k a x y : ℕ) : Decidable (LegalR n r k a x y) := by unfold LegalR; infer_instance
instance (n : ℕ) (cs : List (Check (k + 1))) (a x y : ℕ) : Decidable (Box n cs a x y) := by
  unfold Box; infer_instance
instance (n r a x y : ℕ) : Decidable (WallP n r a x y) := by unfold WallP; infer_instance
instance (n : ℕ) (cs : List (Check (k + 1))) (a x y : ℕ) : Decidable (BadP n cs a x y) := by
  unfold BadP; infer_instance
instance (n r a b x y : ℕ) : Decidable (BadR n r a b x y) := by unfold BadR; infer_instance
instance (n : ℕ) (cs : List (Check (k + 1))) (i j p q : ℕ) : Decidable (Core n cs i j p q) := by
  unfold Core; infer_instance

theorem core_symm (n : ℕ) (cs : List (Check (k + 1))) (i j p q : ℕ) :
    Core n cs i j p q ↔ Core n cs j i q p := by
  unfold Core
  by_cases hij : i = j
  · subst hij; simp
  · have hji : ¬j = i := fun h => hij h.symm
    simp only [hij, hji, if_false]
    by_cases hi0 : i = 0
    · have hj0 : ¬j = 0 := fun h => hij (hi0.trans h.symm)
      simp only [hi0, hj0, if_true, if_false]
    · by_cases hj0 : j = 0
      · simp only [hi0, hj0, if_true, if_false]
      · simp only [hi0, hj0, if_false]
        by_cases hi1 : i = 1
        · have hj1 : ¬j = 1 := fun h => hij (hi1.trans h.symm)
          simp only [hi1, hj1, if_true, if_false]
        · by_cases hj1 : j = 1
          · simp only [hi1, hj1, if_true, if_false]
          · simp only [hi1, hj1, if_false]
            by_cases hlt : i < j
            · have : ¬j < i := by omega
              simp only [hlt, this, if_true, if_false]
            · have : j < i := by omega
              simp only [hlt, this, if_true, if_false]

/-- The rounds of the threads of the maze. -/
def roundsOf (n r : ℕ) (i : Fin (k + 3)) : ℕ := rounds n r i.val

/-- The maze: thread `0` the clock, thread `1` the token thread, thread `a + 2` counter `a`. -/
def table (n : ℕ) (cs : List (Check (k + 1))) : Maze (Fin (k + 3)) where
  steps := RoundRobin.word (roundsOf n cs.length)
  bad i j p q :=
    0 < p ∧ p < rounds n cs.length i.val ∧ 0 < q ∧ q < rounds n cs.length j.val ∧
      Core n cs i.val j.val p q
  decBad _ _ _ _ := by infer_instance
  irrefl i := RoundRobin.not_mem_word _ i
  symm i j p q := by
    rw [core_symm]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨h3, h4, h1, h2, h5⟩
  zero_free i j q h := Nat.lt_irrefl 0 h.1
  last_free i j q h := by
    rw [RoundRobin.count_word] at h
    by_cases hji : j = i
    · rw [if_pos hji] at h
      exact Nat.lt_irrefl 0 h.1
    · rw [if_neg hji] at h
      exact Nat.lt_irrefl _ h.2.1

theorem robin (n : ℕ) (cs : List (Check (k + 1))) :
    RoundRobin.Robin (table n cs) (roundsOf n cs.length) :=
  fun _ => rfl

/-- The dead end: the clock at `meet`, P at its wall, every counter thread but the last at the
wall, the last one `top + 1` above the clock. Each waits for the next, the last for the clock. -/
def target (n : ℕ) (cs : List (Check (k + 1))) : Fin (k + 3) → ℕ := fun i =>
  if i.val = 0 then meet n cs.length * (k + 2)
  else if i.val = 1 then (wallP n cs.length - 1) * (k + 2) + 1
  else if i.val = k + 2 then (meet n cs.length + top n + 1) * (k + 2)
  else (wall n cs.length - 1) * (k + 2) + i.val

/-- No pair of the vector is excluded. -/
def Legal (n : ℕ) (cs : List (Check (k + 1))) (σ : Fin (k + 3) → ℕ) : Prop :=
  ∀ a b, ¬(table n cs).bad a b (val (table n cs) a b (σ a)) (val (table n cs) b a (σ b))

end Minerva.Process.Deadlock.Token

/-- info: 'Minerva.Process.Deadlock.Token.core_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.core_symm

/-- info: 'Minerva.Process.Deadlock.Token.robin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Token.robin

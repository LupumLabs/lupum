import Minerva.Process.Deadlock.ExclusionBoundary

/-!
# A clock and one thread per counter: the table

## The question

For three lock threads, reaching a position vector is as hard as graph reachability
(`EntrySelection`). What does the number of threads cost? A nondecreasing counter machine with
`k` counters and a list of checks (BGNS24) is simulated by `k + 1` threads: a clock and one
thread per counter.

## What the module owns

* `Check`, `Check.Passes`, `AcceptsFrom`, `Accepts`: the machine. Before each check every counter
  may grow, up to the bound `n`; the check rejects iff its two named counters hold its two named
  values.
* `g`, `lead`, `span`, `period`, `row`, `win`, `horizon`, `rounds`: the arithmetic. Thread `t ≥ 1`
  carries counter `t - 1` as its lead over the clock, `(k n + t) g w` for value `w`. Leads change
  on the rows; check `i` is tested in the window after row `i`.
* `Band`, `OnRow`, `Unary`, `Strip`, `BadClock`, `BadPair`, `Core`: the excluded cells.
* `partners`, `table`, `goal`: the maze over `Fin (k + 1)` and the vector to reach.

## Non-claims

No theorem here. `Main` proves that `table` reaches `goal` iff the machine accepts. A check that
names a value above `n` excludes nothing.

## Citations

H. L. Bodlaender, C. Groenland, J. Nederlof, C. M. F. Swennenhuis, Parameterized problems complete
for nondeterministic FPT time and logarithmic space, Information and Computation 300 (2024)
105195, Section 3.4 and Theorem 14 (Accepting NNCCM). The table is the one-representative
construction of the RQ619a research packet of 15 November 2026 (its linear proof, kept outside the
repository), restated.
-/

namespace Minerva.Process.Deadlock.Clock

open Minerva.Process.Deadlock.Exclusion

/-- A check: reject iff counter `c1` holds `r1` and counter `c2` holds `r2`. -/
structure Check (k : ℕ) where
  c1 : Fin k
  c2 : Fin k
  r1 : ℕ
  r2 : ℕ

variable {k : ℕ}

/-- The counter vector `v` survives the check. -/
def Check.Passes (c : Check k) (v : Fin k → ℕ) : Prop :=
  ¬(v c.c1 = c.r1 ∧ v c.c2 = c.r2)

/-- The machine with counters at `v` survives the remaining checks: before each check every
counter may grow, up to `n`. -/
def AcceptsFrom (n : ℕ) : List (Check k) → (Fin k → ℕ) → Prop
  | [], _ => True
  | c :: cs, v => ∃ v' : Fin k → ℕ,
      (∀ a, v a ≤ v' a) ∧ (∀ a, v' a ≤ n) ∧ c.Passes v' ∧ AcceptsFrom n cs v'

/-- The machine accepts from all counters at zero. -/
def Accepts (n : ℕ) (cs : List (Check k)) : Prop :=
  AcceptsFrom n cs fun _ => 0

/-- Band spacing. -/
def g : ℕ := 10

/-- The lead of thread `t` over the clock at counter value `w`. -/
def lead (k n t w : ℕ) : ℕ := (k * n + t) * g * w

/-- The largest lead. -/
def span (k n : ℕ) : ℕ := lead k n k n

/-- Rounds between rows. -/
def period (k n : ℕ) : ℕ := 2 * span k n + 20

/-- The clock round of row `i`, where leads may grow. -/
def row (k n i : ℕ) : ℕ := 2 + i * period k n

/-- The first clock round of the window of check `i`. -/
def win (k n i : ℕ) : ℕ := row k n i + span k n + 8

/-- The clock round of the goal, after `r` checks. -/
def horizon (k n r : ℕ) : ℕ := row k n r + span k n + 8

/-- Rounds of thread `t`. -/
def rounds (k n r t : ℕ) : ℕ :=
  if t = 0 then horizon k n r + 8 else horizon k n r + 8 + lead k n t n + 8

section Cells

variable (n : ℕ) (cs : List (Check k))

/-- Thread `t` at `y` leads the clock at `x` by the lead of some value. -/
def Band (k n t x y : ℕ) : Prop :=
  ∃ w, w ≤ n ∧ (y = x + lead k n t w ∨ y = x + lead k n t w + 1)

/-- The clock stands on a row and thread `t` is within the row. -/
def OnRow (t x y : ℕ) : Prop :=
  ∃ i, i ≤ cs.length ∧ x = row k n i ∧ x ≤ y ∧ y ≤ x + lead k n t n + 1

/-- A check on one counter with one value cuts that band in its window. -/
def Unary (t x y : ℕ) : Prop :=
  ∃ ci ∈ cs.zipIdx, ci.1.c1 = ci.1.c2 ∧ ci.1.r1 = ci.1.r2 ∧ ci.1.r1 ≤ n ∧ ci.1.c1.val + 1 = t ∧
    win k n ci.2 ≤ x ∧ x ≤ win k n ci.2 + 4 ∧
    (y = x + lead k n t ci.1.r1 ∨ y = x + lead k n t ci.1.r1 + 1)

/-- Excluded cells of the plane of the clock (at `x`) and thread `t` (at `y`). -/
def BadClock (t x y : ℕ) : Prop :=
  ¬(Band k n t x y ∨ OnRow n cs t x y) ∨ Unary n cs t x y

/-- The strip of check `i` for values `p` of thread `t` (at `x`) and `q` of thread `u` (at `y`):
the window shifted by the lead of `p`, and the difference of the two leads up to 3. -/
def Strip (k n i t u p q x y : ℕ) : Prop :=
  win k n i + lead k n t p ≤ x ∧ x ≤ win k n i + 4 + lead k n t p ∧
    x + lead k n u q ≤ y + lead k n t p + 3 ∧ y + lead k n t p ≤ x + lead k n u q + 3

/-- Excluded cells of the plane of threads `t < u`, both counters. -/
def BadPair (t u x y : ℕ) : Prop :=
  ∃ ci ∈ cs.zipIdx, ci.1.r1 ≤ n ∧ ci.1.r2 ≤ n ∧
    ((ci.1.c1.val + 1 = t ∧ ci.1.c2.val + 1 = u ∧ Strip k n ci.2 t u ci.1.r1 ci.1.r2 x y) ∨
      (ci.1.c1.val + 1 = u ∧ ci.1.c2.val + 1 = t ∧ Strip k n ci.2 t u ci.1.r2 ci.1.r1 x y))

/-- Excluded cells by thread index: `p` is the counter of `i` against `j`, `q` the converse. -/
def Core (i j p q : ℕ) : Prop :=
  if i = 0 then (if j = 0 then False else BadClock n cs j p q)
  else if j = 0 then BadClock n cs i q p
  else if i < j then BadPair n cs i j p q
  else if j < i then BadPair n cs j i q p
  else False

instance (k n t x y : ℕ) : Decidable (Band k n t x y) := by unfold Band; infer_instance
instance (t x y : ℕ) : Decidable (OnRow n cs t x y) := by unfold OnRow; infer_instance
instance (t x y : ℕ) : Decidable (Unary n cs t x y) := by unfold Unary; infer_instance
instance (t x y : ℕ) : Decidable (BadClock n cs t x y) := by unfold BadClock; infer_instance
instance (k n i t u p q x y : ℕ) : Decidable (Strip k n i t u p q x y) := by
  unfold Strip; infer_instance
instance (t u x y : ℕ) : Decidable (BadPair n cs t u x y) := by unfold BadPair; infer_instance
instance (i j p q : ℕ) : Decidable (Core n cs i j p q) := by unfold Core; infer_instance

theorem core_symm (i j p q : ℕ) : Core n cs i j p q ↔ Core n cs j i q p := by
  unfold Core
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, if_true, if_false]
  by_cases h1 : i < j
  · have h2 : ¬j < i := by omega
    simp only [h1, h2, if_true, if_false]
  · by_cases h2 : j < i
    · simp only [h1, h2, if_true, if_false]
    · simp only [h1, h2, if_false]

end Cells

/-- The partners of a thread, in increasing order. -/
def partners (i : Fin (k + 1)) : List (Fin (k + 1)) :=
  (List.finRange (k + 1)).filter (· ≠ i)

theorem partners_nodup (i : Fin (k + 1)) : (partners i).Nodup :=
  (List.nodup_finRange _).filter _

theorem mem_partners {i j : Fin (k + 1)} : j ∈ partners i ↔ j ≠ i := by
  simp [partners]

theorem count_partners (i j : Fin (k + 1)) :
    (partners i).count j = if j = i then 0 else 1 := by
  by_cases h : j = i
  · rw [if_pos h, List.count_eq_zero]
    exact fun hm => mem_partners.mp hm h
  · rw [if_neg h]
    exact List.count_eq_one_of_mem (partners_nodup i) (mem_partners.mpr h)

/-- The step word of a thread: its rounds, each through all partners. -/
def stepWord (n r : ℕ) (i : Fin (k + 1)) : List (Fin (k + 1)) :=
  (List.replicate (rounds k n r i.val) (partners i)).flatten

theorem count_stepWord (n r : ℕ) (i j : Fin (k + 1)) :
    (stepWord n r i).count j = if j = i then 0 else rounds k n r i.val := by
  unfold stepWord
  rw [List.count_flatten, List.map_replicate, List.sum_replicate, count_partners]
  by_cases h : j = i <;> simp [h]

/-- The maze: `k + 1` threads, thread `0` the clock, thread `a + 1` counter `a`. -/
def table (n : ℕ) (cs : List (Check k)) : Maze (Fin (k + 1)) where
  steps := stepWord n cs.length
  bad i j p q :=
    0 < p ∧ p < rounds k n cs.length i.val ∧ 0 < q ∧ q < rounds k n cs.length j.val ∧
      Core n cs i.val j.val p q
  decBad _ _ _ _ := by infer_instance
  irrefl i h := by
    obtain ⟨l, hl, hi⟩ := List.mem_flatten.mp h
    rw [List.eq_of_mem_replicate hl] at hi
    exact mem_partners.mp hi rfl
  symm i j p q := by
    rw [core_symm]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨h3, h4, h1, h2, h5⟩
  zero_free i j q h := Nat.lt_irrefl 0 h.1
  last_free i j q h := by
    rw [count_stepWord] at h
    by_cases hji : j = i
    · rw [if_pos hji] at h
      exact Nat.lt_irrefl 0 h.1
    · rw [if_neg hji] at h
      exact Nat.lt_irrefl _ h.2.1

/-- The vector to reach: the clock at the horizon, every counter at `n`, all at round ends. -/
def goal (n : ℕ) (cs : List (Check k)) : Fin (k + 1) → ℕ :=
  fun i => (if i.val = 0 then horizon k n cs.length
    else horizon k n cs.length + lead k n i.val n) * k

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.core_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.core_symm

/-- info: 'Minerva.Process.Deadlock.Clock.partners_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.partners_nodup

/-- info: 'Minerva.Process.Deadlock.Clock.mem_partners' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.mem_partners

/-- info: 'Minerva.Process.Deadlock.Clock.count_partners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.count_partners

/-- info: 'Minerva.Process.Deadlock.Clock.count_stepWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.count_stepWord

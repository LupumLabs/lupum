import Minerva.Intuit.WeightedObserver.MenuReachability
import Minerva.Intuit.WeightedObserver.NeutralSpending
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD

/-! # Rieger-Nishimura index of a one-atom credit frame

The question. On missing credits `c : ℕ`, credit `c` reaches `c'` when
`c' ≤ c` and `c - c'` is a sum of demands of the menu, and reaches the true
point when `t ≤ c`. Which Rieger-Nishimura index does each credit carry, and
when is that index unbounded?

What the module owns. `Spendable` (the additive semigroup of the menu, as count
vectors), the index `index menu t` by recursion on credit, its cone law
(`access_iff`, `forth_drain`, `forth_top`, `back`), the row lemma
`index_add_minimum` (one step of the least demand `g` raises the index by 0 or
2), its parity corollary, and the zigzag `zigzag_strictMono`: for `0 < t < g` and
a demand not divisible by `g`, an explicit credit sequence has strictly
increasing index.

Non-claims. Nothing here mentions formulas or executions; `Ladder` and
`CheapAtom` connect the index to forcing. The recursion is noncomputable
(classical membership); an `#eval` explorer kept outside the repository
(register Q497) computes the same recursion. -/

namespace Minerva.Experiments.WeightedFrames

open Minerva.Intuit.WeightedObserver
open Minerva.Intuit.WeightedObserver.NeutralSpending (BudgetAccess)
open Classical

/-- `s` is the expenditure of some count vector over the menu. -/
def Spendable (menu : Menu) (s : ℕ) : Prop := ∃ counts : menu.Counts, menu.spend counts = s

section Spendable

variable (menu : Menu)

theorem spendable_zero : Spendable menu 0 := ⟨0, menu.spend_zero⟩

theorem spendable_add {a b : ℕ} (first : Spendable menu a) (second : Spendable menu b) :
    Spendable menu (a + b) := by
  obtain ⟨x, rfl⟩ := first
  obtain ⟨y, rfl⟩ := second
  exact ⟨x + y, menu.spend_add x y⟩

theorem spendable_mul {d : ℕ} (member : d ∈ menu.demands) (k : ℕ) : Spendable menu (k * d) :=
  ⟨Function.update 0 ⟨d, member⟩ k, menu.spend_single ⟨d, member⟩ k⟩

theorem minimum_le_of_spendable (nonempty : menu.demands.Nonempty) {s : ℕ}
    (spendable : Spendable menu s) (positive : 0 < s) : menu.minimum nonempty ≤ s := by
  obtain ⟨counts, rfl⟩ := spendable
  have nonzero : ∑ demand : menu.demands, counts demand * demand.val ≠ 0 := by
    unfold Menu.spend at positive
    omega
  obtain ⟨demand, _, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  have least := menu.minimum_le nonempty demand.property
  have single : counts demand * demand.val ≤ menu.spend counts :=
    Finset.single_le_sum (f := fun d : menu.demands => counts d * d.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ demand)
  have count : 1 ≤ counts demand := by
    rcases Nat.eq_zero_or_pos (counts demand) with zero | pos
    · simp [zero] at term
    · exact pos
  have : demand.val ≤ counts demand * demand.val := Nat.le_mul_of_pos_left _ count
  omega

end Spendable

/-! ## Classification of a successor index set -/

/-- The successor-index set shape: no zero, closed under the ladder order. -/
def Closed (U : Finset ℕ) : Prop := 0 ∉ U ∧ ∀ j ∈ U, ∀ m, 0 < m → m + 2 ≤ j → m ∈ U

/-- Index of a point whose strict successors carry the indices `U`. -/
def classify (U : Finset ℕ) : ℕ :=
  if U.sup id ≤ 1 ∨ U.sup id - 1 ∈ U then U.sup id + 2 else U.sup id

theorem classify_spec {U : Finset ℕ} (closed : Closed U) :
    2 ≤ classify U ∧ ∀ m, 0 < m → (BudgetAccess (classify U) m ↔ m = classify U ∨ m ∈ U) := by
  have below : ∀ j ∈ U, j ≤ U.sup id := fun j member => Finset.le_sup (f := id) member
  have top : 0 < U.sup id → U.sup id ∈ U := by
    intro positive
    rcases U.eq_empty_or_nonempty with empty | nonempty
    · simp [empty] at positive
    · obtain ⟨i, member, value⟩ := Finset.exists_mem_eq_sup U nonempty id
      rw [value]
      exact member
  unfold classify BudgetAccess
  by_cases full : U.sup id ≤ 1 ∨ U.sup id - 1 ∈ U
  · rw [if_pos full]
    refine ⟨by omega, fun m positive => ?_⟩
    have members : m ∈ U ↔ m ≤ U.sup id := by
      refine ⟨below m, fun small => ?_⟩
      rcases full with low | previous
      · have : m = U.sup id := by omega
        rw [this]
        exact top (by omega)
      · by_cases same : m = U.sup id
        · rw [same]; exact top (by omega)
        · by_cases next : m = U.sup id - 1
          · rw [next]; exact previous
          · exact closed.2 _ (top (by omega)) m positive (by omega)
    rw [members]
    omega
  · rw [if_neg full]
    have big : 2 ≤ U.sup id := by omega
    have gap : U.sup id - 1 ∉ U := by tauto
    refine ⟨big, fun m positive => ?_⟩
    have members : m ∈ U ↔ m = U.sup id ∨ m + 2 ≤ U.sup id := by
      constructor
      · intro member
        have := below m member
        have : m ≠ U.sup id - 1 := fun eq => gap (eq ▸ member)
        omega
      · rintro (same | low)
        · rw [same]; exact top (by omega)
        · exact closed.2 _ (top (by omega)) m positive low
    rw [members]
    omega

/-! ## The index recursion -/

variable (menu : Menu) (t : ℕ)

/-- Index of the missing point of credit `c` with acquisition threshold `t`. -/
noncomputable def index (c : ℕ) : ℕ :=
  classify ((if t ≤ c then {1} else ∅) ∪
    ((Finset.univ.filter (fun i : Fin c => Spendable menu (c - i))).image
      (fun i => index i.val)))
termination_by c
decreasing_by exact i.isLt

/-- Indices of the strict successors of credit `c`, the true point included. -/
noncomputable def seen (c : ℕ) : Finset ℕ :=
  (if t ≤ c then {1} else ∅) ∪
    ((Finset.univ.filter (fun i : Fin c => Spendable menu (c - i))).image
      (fun i => index menu t i.val))

theorem index_eq (c : ℕ) : index menu t c = classify (seen menu t c) := by
  rw [index]
  rfl

theorem mem_seen {c m : ℕ} : m ∈ seen menu t c ↔
    (m = 1 ∧ t ≤ c) ∨ ∃ c' < c, Spendable menu (c - c') ∧ index menu t c' = m := by
  unfold seen
  rw [Finset.mem_union]
  apply or_congr
  · split_ifs with h <;> simp [h]
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, spendable, value⟩
      exact ⟨i.val, i.isLt, spendable, value⟩
    · rintro ⟨c', lt, spendable, value⟩
      exact ⟨⟨c', lt⟩, spendable, value⟩

private theorem spec (c : ℕ) : Closed (seen menu t c) ∧ 2 ≤ index menu t c ∧
    ∀ m, 0 < m → (BudgetAccess (index menu t c) m ↔
      m = index menu t c ∨ m ∈ seen menu t c) := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    have closed : Closed (seen menu t c) := by
      constructor
      · intro zero
        rcases (mem_seen menu t).mp zero with ⟨one, _⟩ | ⟨c', lt, _, value⟩
        · omega
        · have := (ih c' lt).2.1
          omega
      · intro j member m positive low
        rcases (mem_seen menu t).mp member with ⟨one, _⟩ | ⟨c', lt, spendable, rfl⟩
        · omega
        · have access : BudgetAccess (index menu t c') m := Or.inr low
          rcases ((ih c' lt).2.2 m positive).mp access with same | inner
          · omega
          · apply (mem_seen menu t).mpr
            rcases (mem_seen menu t).mp inner with ⟨one, threshold⟩ | ⟨c'', lt', spendable', value⟩
            · exact Or.inl ⟨one, by omega⟩
            · refine Or.inr ⟨c'', by omega, ?_, value⟩
              have split : c - c'' = (c - c') + (c' - c'') := by omega
              rw [split]
              exact spendable_add menu spendable spendable'
    have result := classify_spec closed
    rw [← index_eq] at result
    exact ⟨closed, result⟩

theorem two_le_index (c : ℕ) : 2 ≤ index menu t c := (spec menu t c).2.1

theorem access_iff (c : ℕ) {m : ℕ} (positive : 0 < m) :
    BudgetAccess (index menu t c) m ↔ m = index menu t c ∨ m ∈ seen menu t c :=
  (spec menu t c).2.2 m positive

/-- Forth along a drain that keeps the mask. -/
theorem forth_drain {c c' : ℕ} (le : c' ≤ c) (spendable : Spendable menu (c - c')) :
    BudgetAccess (index menu t c) (index menu t c') := by
  rcases Nat.lt_or_ge c' c with lt | ge
  · apply (access_iff menu t c (by have := two_le_index menu t c'; omega)).mpr
    exact Or.inr ((mem_seen menu t).mpr (Or.inr ⟨c', lt, spendable, rfl⟩))
  · have : c' = c := by omega
    subst this
    exact Or.inl rfl

/-- Forth to the true point. -/
theorem forth_top {c : ℕ} (threshold : t ≤ c) : BudgetAccess (index menu t c) 1 :=
  (access_iff menu t c one_pos).mpr (Or.inr ((mem_seen menu t).mpr (Or.inl ⟨rfl, threshold⟩)))

/-- Back: every index in the cone is carried by the true point or by a drain. -/
theorem back {c m : ℕ} (positive : 0 < m) (access : BudgetAccess (index menu t c) m) :
    (m = 1 ∧ t ≤ c) ∨ ∃ c' ≤ c, Spendable menu (c - c') ∧ index menu t c' = m := by
  rcases (access_iff menu t c positive).mp access with same | member
  · exact Or.inr ⟨c, le_rfl, by simpa using spendable_zero menu, same.symm⟩
  · rcases (mem_seen menu t).mp member with top | ⟨c', lt, spendable, value⟩
    · exact Or.inl top
    · exact Or.inr ⟨c', lt.le, spendable, value⟩

/-! ## Rows of the least demand -/

variable (nonempty : menu.demands.Nonempty)

/-- Below the least demand a credit has no drain: index 2 below the threshold, 3 above. -/
theorem index_of_lt_minimum {r : ℕ} (small : r < menu.minimum nonempty) :
    index menu t r = if t ≤ r then 3 else 2 := by
  have empty : seen menu t r = if t ≤ r then {1} else ∅ := by
    ext m
    rw [mem_seen]
    have none : ¬ ∃ c' < r, Spendable menu (r - c') ∧ index menu t c' = m := by
      rintro ⟨c', lt, spendable, _⟩
      have := minimum_le_of_spendable menu nonempty spendable (by omega)
      omega
    split_ifs with h <;> simp [h, none]
  rw [index_eq, empty]
  split_ifs <;> decide

/-- The row lemma: one step of the least demand raises the index by 0 or 2. -/
theorem index_add_minimum (c : ℕ) :
    index menu t (c + menu.minimum nonempty) = index menu t c ∨
      index menu t (c + menu.minimum nonempty) = index menu t c + 2 := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    have gpos := menu.minimum_positive nonempty
    have spendableMin : Spendable menu (menu.minimum nonempty) := by
      simpa using spendable_mul menu (menu.minimum_mem nonempty) 1
    have first := forth_drain menu t (c := c + menu.minimum nonempty) (c' := c) (by omega)
      (by simpa using spendableMin)
    rcases first with same | above
    · exact Or.inl same
    · by_contra neither
      have big : index menu t c + 3 ≤ index menu t (c + menu.minimum nonempty) := by omega
      rcases back menu t (c := c + menu.minimum nonempty) (m := index menu t c + 1) (by omega)
          (Or.inr (by omega)) with ⟨one, _⟩ | ⟨e, le, spendable, value⟩
      · have := two_le_index menu t c
        omega
      · have different : e ≠ c + menu.minimum nonempty := by
          rintro rfl
          omega
        have least := minimum_le_of_spendable menu nonempty spendable (by omega)
        by_cases high : menu.minimum nonempty ≤ e
        · have drain := forth_drain menu t (c := c) (c' := e - menu.minimum nonempty)
            (by omega) (by
              have : c - (e - menu.minimum nonempty) = c + menu.minimum nonempty - e := by omega
              rw [this]
              exact spendable)
          have row := ih (e - menu.minimum nonempty) (by omega)
          have back : e - menu.minimum nonempty + menu.minimum nonempty = e := by omega
          rw [back] at row
          unfold BudgetAccess at drain
          omega
        · have bottom := index_of_lt_minimum menu t nonempty (r := e) (by omega)
          split_ifs at bottom with threshold
          · have top := forth_top menu t (c := c) (by omega)
            unfold BudgetAccess at top
            omega
          · have := two_le_index menu t c
            omega

/-- Parity is constant along each residue class of the least demand. -/
theorem index_mod_two (c : ℕ) :
    index menu t c % 2 = index menu t (c % menu.minimum nonempty) % 2 := by
  have rows : ∀ q r, index menu t (r + menu.minimum nonempty * q) % 2 = index menu t r % 2 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have step : r + menu.minimum nonempty * (q + 1) =
          (r + menu.minimum nonempty * q) + menu.minimum nonempty := by ring
      rw [step]
      rcases index_add_minimum menu t nonempty (r + menu.minimum nonempty * q) with same | two
      · rw [same, ih]
      · rw [two, ← ih]
        omega
  have split := Nat.mod_add_div c (menu.minimum nonempty)
  conv_lhs => rw [← split]
  exact rows _ _

/-! ## The zigzag -/

/-- Credits alternate between a row below the threshold (even index) and a row at
or above it (odd index); each crossing raises the index by at least three. -/
theorem zigzag_strictMono (low : 0 < t) (cheap : t < menu.minimum nonempty)
    {d : ℕ} (member : d ∈ menu.demands) (mixed : ¬ menu.minimum nonempty ∣ d) :
    ∃ credit : ℕ → ℕ, StrictMono (fun k => index menu t (credit k)) := by
  set g := menu.minimum nonempty with hg
  have gpos : 0 < g := menu.minimum_positive nonempty
  set h := Nat.gcd d g with hh
  have hpos : 0 < h := Nat.gcd_pos_of_pos_left _ (menu.positive d member)
  have hlt : h < g := by
    rcases Nat.lt_or_ge h g with lt | ge
    · exact lt
    · exfalso
      have : h = g := le_antisymm (Nat.le_of_dvd gpos (Nat.gcd_dvd_right d g)) ge
      exact mixed (this ▸ Nat.gcd_dvd_left d g)
  obtain ⟨m₀, _, hm⟩ := Nat.exists_mul_mod_eq_gcd (k := g) (n := d) hlt
  set u := d * m₀ with hu
  have hum : u % g = h := hm
  set r₁ := t - min t h with hr₁
  have r₁_lt : r₁ < t := by omega
  have r₂_ge : t ≤ r₁ + h := by omega
  have r₂_lt : r₁ + h < g := by omega
  let a : ℕ → ℕ := fun k => r₁ + k * (u * g)
  let b : ℕ → ℕ := fun k => a k + u
  have spendU : ∀ q, Spendable menu (u * q) := by
    intro q
    have : u * q = (m₀ * q) * d := by rw [hu]; ring
    rw [this]
    exact spendable_mul menu member _
  have a_mod : ∀ k, a k % g = r₁ := by
    intro k
    have : a k = r₁ + (k * u) * g := by simp only [a]; ring
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have b_mod : ∀ k, b k % g = r₁ + h := by
    intro k
    have : b k = (r₁ + u) + (k * u) * g := by simp only [b, a]; ring
    rw [this, Nat.add_mul_mod_self_right, Nat.add_mod, hum, Nat.mod_eq_of_lt (by omega : r₁ < g),
      Nat.mod_eq_of_lt r₂_lt]
  have even : ∀ k, index menu t (a k) % 2 = 0 := by
    intro k
    rw [index_mod_two menu t nonempty, ← hg, a_mod,
      index_of_lt_minimum menu t nonempty (by omega), if_neg (by omega)]
  have odd : ∀ k, index menu t (b k) % 2 = 1 := by
    intro k
    rw [index_mod_two menu t nonempty, ← hg, b_mod,
      index_of_lt_minimum menu t nonempty (by omega), if_pos r₂_ge]
  have up : ∀ k, index menu t (a k) + 3 ≤ index menu t (b k) := by
    intro k
    have drain := forth_drain menu t (c := b k) (c' := a k) (by simp only [b]; omega) (by
      have : b k - a k = u * 1 := by simp only [b]; omega
      rw [this]
      exact spendU 1)
    have e := even k
    have o := odd k
    unfold BudgetAccess at drain
    omega
  have across : ∀ k, index menu t (b k) + 3 ≤ index menu t (a (k + 1)) := by
    intro k
    have ug : u ≤ u * g := Nat.le_mul_of_pos_right u gpos
    have shape : a (k + 1) = a k + u * g := by simp only [a]; ring
    have drain := forth_drain menu t (c := a (k + 1)) (c' := b k) (by simp only [b]; omega) (by
      have : a (k + 1) - b k = u * (g - 1) := by
        simp only [b]
        rw [shape, Nat.mul_sub, Nat.mul_one]
        omega
      rw [this]
      exact spendU _)
    have e := even (k + 1)
    have o := odd k
    unfold BudgetAccess at drain
    omega
  refine ⟨a, strictMono_nat_of_lt_succ fun k => ?_⟩
  have := up k
  have := across k
  show index menu t (a k) < index menu t (a (k + 1))
  omega

end Minerva.Experiments.WeightedFrames

/-- info: 'Minerva.Experiments.WeightedFrames.spendable_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.spendable_zero

/-- info: 'Minerva.Experiments.WeightedFrames.spendable_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.spendable_add

/-- info: 'Minerva.Experiments.WeightedFrames.spendable_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.spendable_mul

/-- info: 'Minerva.Experiments.WeightedFrames.minimum_le_of_spendable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.minimum_le_of_spendable

/-- info: 'Minerva.Experiments.WeightedFrames.classify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.classify_spec

/-- info: 'Minerva.Experiments.WeightedFrames.index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.index_eq

/-- info: 'Minerva.Experiments.WeightedFrames.mem_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.mem_seen

/-- info: 'Minerva.Experiments.WeightedFrames.two_le_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.two_le_index

/-- info: 'Minerva.Experiments.WeightedFrames.access_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.access_iff

/-- info: 'Minerva.Experiments.WeightedFrames.forth_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.forth_drain

/-- info: 'Minerva.Experiments.WeightedFrames.forth_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.forth_top

/-- info: 'Minerva.Experiments.WeightedFrames.back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.back

/-- info: 'Minerva.Experiments.WeightedFrames.index_of_lt_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.index_of_lt_minimum

/-- info: 'Minerva.Experiments.WeightedFrames.index_add_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.index_add_minimum

/-- info: 'Minerva.Experiments.WeightedFrames.index_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.index_mod_two

/-- info: 'Minerva.Experiments.WeightedFrames.zigzag_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.zigzag_strictMono

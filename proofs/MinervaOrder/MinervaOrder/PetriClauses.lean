import MinervaOrder.OccurrenceHistory
import MinervaOrder.PetriNet
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite unary clauses as ordinary resource nets

Each clause has one reader. Its token count is the number of true coordinate
tests; every other transition maintains its own summand. Coordinate chains
enforce the next increment independently of the clause tests.
-/

namespace MinervaOrder.PetriClauses

open OccurrenceHistory

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {h : ι → ℕ} {C : Context h}

abbrev Clause (e : Increment C) :=
  (i : {i : ι // i ≠ e.coordinate}) → Finset (Fin (h i.1 + 1))

namespace Clause

def test {e : Increment C} (c : Clause e) (i : ι) (k : ℕ) : ℕ :=
  if hi : i ≠ e.coordinate then
    if k ∈ (c ⟨i, hi⟩).image Fin.val then 1 else 0
  else 0

omit [Fintype ι] in
theorem test_le_one {e : Increment C} (c : Clause e) (i : ι) (k : ℕ) :
    c.test i k ≤ 1 := by
  simp only [test]
  split
  · split <;> omega
  · omega

omit [Fintype ι] in
@[simp] theorem test_target {e : Increment C} (c : Clause e) (k : ℕ) :
    c.test e.coordinate k = 0 := by simp [test]

def count {e : Increment C} (c : Clause e) (s : State C) : ℕ :=
  ∑ i, c.test i (s.1.1 i)

theorem test_le_count {e : Increment C} (c : Clause e) (s : State C) (i : ι) :
    c.test i (s.1.1 i) ≤ c.count s := by
  unfold count
  exact Finset.single_le_sum (f := fun j => c.test j (s.1.1 j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem count_update {e : Increment C} (c : Clause e) (s t : State C) (i : ι)
    (same : ∀ j, j ≠ i → t.1.1 j = s.1.1 j) :
    c.count t + c.test i (s.1.1 i) = c.count s + c.test i (t.1.1 i) := by
  have hs := Finset.sum_erase_add (s := Finset.univ)
    (fun j => c.test j (s.1.1 j)) (Finset.mem_univ i)
  have ht := Finset.sum_erase_add (s := Finset.univ)
    (fun j => c.test j (t.1.1 j)) (Finset.mem_univ i)
  have he : (∑ j ∈ Finset.univ.erase i, c.test j (t.1.1 j)) =
      ∑ j ∈ Finset.univ.erase i, c.test j (s.1.1 j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [same j (Finset.mem_erase.mp hj).1]
  unfold count
  omega

def support {e : Increment C} (c : Clause e) : Finset ι :=
  Finset.univ.filter fun i =>
    if hi : i ≠ e.coordinate then (c ⟨i, hi⟩).Nonempty else False

theorem test_zero_of_not_mem {e : Increment C} (c : Clause e) {i : ι}
    (absent : i ∉ c.support) (k : ℕ) : c.test i k = 0 := by
  by_cases hi : i ≠ e.coordinate
  · have empty : c ⟨i, hi⟩ = ∅ := by
      simpa [support, hi, Finset.not_nonempty_iff_eq_empty] using absent
    simp [test, hi, empty]
  · simp [test, hi]

def width {e : Increment C} (c : Clause e) : ℕ := c.support.card

theorem count_le_width {e : Increment C} (c : Clause e) (s : State C) :
    c.count s ≤ c.width := by
  have restricted : c.count s = ∑ i ∈ c.support, c.test i (s.1.1 i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ absent
    exact c.test_zero_of_not_mem absent _
  rw [restricted]
  calc
    (∑ i ∈ c.support, c.test i (s.1.1 i)) ≤ ∑ _i ∈ c.support, 1 :=
      Finset.sum_le_sum fun i _ => c.test_le_one i _
    _ = c.width := by simp [width]

end Clause

structure Clauses (C : Context h) where
  size : Increment C → ℕ
  clause : (e : Increment C) → Fin (size e) → Clause e

namespace Clauses

abbrev Cell (C : Context h) := Σ i, {k : Fin (h i + 1) // C.seed.1 i ≤ k.val}

abbrev Place (K : Clauses C) := Cell C ⊕ Σ e, Fin (K.size e)

def before (e : Increment C) : Cell C :=
  ⟨e.coordinate, ⟨⟨e.level.val - 1, by have := e.level.isLt; omega⟩,
    by change C.seed.1 e.coordinate ≤ e.level.val - 1; have := e.after_seed; omega⟩⟩

def after (e : Increment C) : Cell C :=
  ⟨e.coordinate, ⟨e.level, Nat.le_of_lt e.after_seed⟩⟩

def cellEquiv (C : Context h) : Cell C ≃ Increment C ⊕ ι where
  toFun cell := if hk : C.seed.1 cell.1 = cell.2.1.val then .inr cell.1 else
    .inl ⟨cell.1, cell.2.1, by have := cell.2.2; omega⟩
  invFun
    | .inl e => after e
    | .inr i => ⟨i, ⟨⟨C.seed.1 i, Nat.lt_succ_of_le (C.seed.2 i)⟩, le_rfl⟩⟩
  left_inv cell := by
    obtain ⟨i, k, hk⟩ := cell
    dsimp
    by_cases same : C.seed.1 i = k.val
    · simp only [dif_pos same]
      congr 1
      apply Subtype.ext
      apply Fin.ext
      exact same
    · simp only [dif_neg same]
      rfl
  right_inv cell := by
    cases cell with
    | inl e =>
      have different : C.seed.1 e.coordinate ≠ e.level.val := Nat.ne_of_lt e.after_seed
      simp [after, different]
    | inr i => simp

omit [DecidableEq ι] in
theorem card_cell (C : Context h) :
    Fintype.card (Cell C) = Fintype.card (Increment C) + Fintype.card ι := by
  rw [Fintype.card_congr (cellEquiv C), Fintype.card_sum]

omit [DecidableEq ι] in
theorem card_place (K : Clauses C) :
    Fintype.card K.Place = Fintype.card (Increment C) + Fintype.card ι +
      ∑ e, K.size e := by
  change Fintype.card (Cell C ⊕ Σ e, Fin (K.size e)) = _
  rw [Fintype.card_sum, card_cell, Fintype.card_sigma]
  simp only [Fintype.card_fin]

def encode (K : Clauses C) (s : State C) : K.Place → ℕ
  | .inl ⟨i, k⟩ => if k.1.val = s.1.1 i then 1 else 0
  | .inr ⟨e, j⟩ => (K.clause e j).count s

def net (K : Clauses C) : PetriNet.Net K.Place (Increment C) where
  pre p a := match p with
    | .inl k => if k = before a then 1 else 0
    | .inr ⟨e, j⟩ => if a = e then 1 else
        (K.clause e j).test a.coordinate (a.level.val - 1) -
          (K.clause e j).test a.coordinate a.level.val
  post p a := match p with
    | .inl k => if k = after a then 1 else 0
    | .inr ⟨e, j⟩ => if a = e then 1 else
        (K.clause e j).test a.coordinate a.level.val -
          (K.clause e j).test a.coordinate (a.level.val - 1)
  initial := K.encode (seed C)

def Formula (K : Clauses C) (s : State C) (e : Increment C) : Prop :=
  ∀ j, 0 < (K.clause e j).count s

instance (K : Clauses C) (s : State C) (e : Increment C) : Decidable (K.Formula s e) :=
  inferInstanceAs (Decidable (∀ j, 0 < (K.clause e j).count s))

/-- Agreement is with the strict step, under the chain's next-level condition. -/
structure GuardEvidence (K : Clauses C) : Prop where
  enabled_iff : ∀ s e, e.level.val = s.1.1 e.coordinate + 1 →
    (K.Formula s e ↔ SignedEnvelope.Enabled C.network s.1 e.coordinate)

theorem encode_initial (K : Clauses C) : K.net.initial = K.encode (seed C) := rfl

theorem ordinary (K : Clauses C) : PetriNet.Ordinary K.net := by
  intro p a
  cases p with
  | inl k => simp only [net]; constructor <;> split <;> omega
  | inr q =>
    obtain ⟨e, j⟩ := q
    have h₀ := (K.clause e j).test_le_one a.coordinate (a.level.val - 1)
    have h₁ := (K.clause e j).test_le_one a.coordinate a.level.val
    simp only [net]
    split <;> constructor <;> omega

theorem maintenance_nonblocking (K : Clauses C) (s : State C) (a e : Increment C)
    (j : Fin (K.size e)) (next : a.level.val = s.1.1 a.coordinate + 1) :
    (K.clause e j).test a.coordinate (a.level.val - 1) -
        (K.clause e j).test a.coordinate a.level.val ≤ (K.clause e j).count s := by
  have old : a.level.val - 1 = s.1.1 a.coordinate := by omega
  rw [old]
  exact (Nat.sub_le _ _).trans ((K.clause e j).test_le_count s a.coordinate)

theorem enabled_encode_iff_formula (K : Clauses C) (s : State C) (a : Increment C) :
    PetriNet.Enabled K.net (K.encode s) a ↔
      a.level.val = s.1.1 a.coordinate + 1 ∧ K.Formula s a := by
  constructor
  · intro enabled
    have chain := enabled (.inl (before a))
    simp only [net, encode, before, ite_true] at chain
    have next : a.level.val = s.1.1 a.coordinate + 1 := by
      have := a.after_seed
      split at chain <;> omega
    refine ⟨next, fun j => ?_⟩
    have clause := enabled (.inr ⟨a, j⟩)
    simpa [net, encode, Nat.succ_le_iff] using clause
  · rintro ⟨next, formula⟩ p
    cases p with
    | inl k =>
      by_cases hk : k = before a
      · subst k
        have old : a.level.val - 1 = s.1.1 a.coordinate := by omega
        simp [net, encode, before, old]
      · simp [net, hk]
    | inr q =>
      obtain ⟨e, j⟩ := q
      by_cases he : a = e
      · subst e
        simpa [net, encode, Nat.succ_le_iff] using formula j
      · simpa only [net, encode, if_neg he] using K.maintenance_nonblocking s a e j next

theorem enabled_encode_iff (K : Clauses C) (valid : K.GuardEvidence)
    (s : State C) (a : Increment C) :
    PetriNet.Enabled K.net (K.encode s) a ↔ Available C s a := by
  rw [K.enabled_encode_iff_formula]
  constructor
  · rintro ⟨next, formula⟩
    exact ⟨(valid.enabled_iff s a next).mp formula, next⟩
  · rintro ⟨enabled, next⟩
    exact ⟨next, (valid.enabled_iff s a next).mpr enabled⟩

omit [Fintype ι] in
theorem advance_val (s : State C) (a : Increment C) (ha : Available C s a) :
    (advance C s a.coordinate).1.1 = Function.update s.1.1 a.coordinate a.level.val := by
  funext i
  by_cases hi : i = a.coordinate
  · subst i
    simpa only [Function.update_self] using step_level (show (system C).step s a _ from ⟨ha, rfl⟩)
  · simp [advance, SignedEnvelope.unit_of_enabled ha.1, SignedEnvelope.fire,
      SignedEnvelope.raise, SignedFeedback.raise, hi]

theorem fire_encode (K : Clauses C) (s : State C) (a : Increment C)
    (ha : Available C s a) (enabled : PetriNet.Enabled K.net (K.encode s) a) :
    PetriNet.fire K.net (K.encode s) a enabled = K.encode (advance C s a.coordinate) := by
  have old : a.level.val - 1 = s.1.1 a.coordinate := by have := ha.2; omega
  have changed := advance_val s a ha
  funext p
  cases p with
  | inl cell =>
    obtain ⟨i, k⟩ := cell
    by_cases hi : i = a.coordinate
    · subst i
      have hb : (⟨a.coordinate, k⟩ : Cell C) = before a ↔ k.1.val = a.level.val - 1 := by
        simp [before, Subtype.ext_iff, Fin.ext_iff]
      have hn : (⟨a.coordinate, k⟩ : Cell C) = after a ↔ k.1.val = a.level.val := by
        simp [after, Subtype.ext_iff, Fin.ext_iff]
      simp only [PetriNet.fire, net, encode, hb, hn, changed, Function.update_self, old]
      split <;> split <;> omega
    · have hb : (⟨i, k⟩ : Cell C) ≠ before a := fun eq => hi (congrArg Sigma.fst eq)
      have hn : (⟨i, k⟩ : Cell C) ≠ after a := fun eq => hi (congrArg Sigma.fst eq)
      simp [PetriNet.fire, net, encode, hb, hn, changed, Function.update_of_ne hi]
  | inr q =>
    obtain ⟨e, j⟩ := q
    have count := (K.clause e j).count_update s (advance C s a.coordinate) a.coordinate
      (fun i hi => by rw [changed, Function.update_of_ne hi])
    rw [changed, Function.update_self, ← old] at count
    have demand := enabled (.inr ⟨e, j⟩)
    by_cases he : a = e
    · subst e
      simp only [Clause.test_target, Nat.add_zero] at count
      simp only [net, ite_true, encode] at demand
      simp only [PetriNet.fire, net, encode, ite_true]
      omega
    · simp only [net, if_neg he, encode] at demand
      simp only [PetriNet.fire, net, encode, if_neg he]
      omega

def capacity (K : Clauses C) : ℕ :=
  max 1 (Finset.univ.sup fun q : Σ e, Fin (K.size e) => (K.clause q.1 q.2).width)

theorem encode_bounded (K : Clauses C) (s : State C) (p : K.Place) :
    K.encode s p ≤ K.capacity := by
  cases p with
  | inl k =>
    have bound : 1 ≤ K.capacity := Nat.le_max_left _ _
    simp only [encode]
    split <;> omega
  | inr q =>
    exact ((K.clause q.1 q.2).count_le_width s).trans
      ((Finset.le_sup (f := fun r : Σ e, Fin (K.size e) => (K.clause r.1 r.2).width)
        (Finset.mem_univ q)).trans (Nat.le_max_right 1 _))

end Clauses

end MinervaOrder.PetriClauses

/-- info: 'MinervaOrder.PetriClauses.Clause.test_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clause.test_le_one

/-- info: 'MinervaOrder.PetriClauses.Clause.test_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clause.test_target

/-- info: 'MinervaOrder.PetriClauses.Clause.test_le_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clause.test_le_count

/-- info: 'MinervaOrder.PetriClauses.Clause.count_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clause.count_update

/-- info: 'MinervaOrder.PetriClauses.Clause.test_zero_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clause.test_zero_of_not_mem

/-- info: 'MinervaOrder.PetriClauses.Clause.count_le_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clause.count_le_width

/-- info: 'MinervaOrder.PetriClauses.Clauses.cellEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.cellEquiv

/-- info: 'MinervaOrder.PetriClauses.Clauses.card_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.card_cell

/-- info: 'MinervaOrder.PetriClauses.Clauses.card_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.card_place

/-- info: 'MinervaOrder.PetriClauses.Clauses.encode_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.encode_initial

/-- info: 'MinervaOrder.PetriClauses.Clauses.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.ordinary

/-- info: 'MinervaOrder.PetriClauses.Clauses.maintenance_nonblocking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.maintenance_nonblocking

/-- info: 'MinervaOrder.PetriClauses.Clauses.enabled_encode_iff_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.enabled_encode_iff_formula

/-- info: 'MinervaOrder.PetriClauses.Clauses.enabled_encode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.enabled_encode_iff

/-- info: 'MinervaOrder.PetriClauses.Clauses.advance_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.advance_val

/-- info: 'MinervaOrder.PetriClauses.Clauses.fire_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.fire_encode

/-- info: 'MinervaOrder.PetriClauses.Clauses.encode_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.encode_bounded

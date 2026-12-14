import Minerva.Experiments.FutureEvidence.ProfileRelationalTails

/-! Overlapping rules, absent ambient reflection, and two missing-hypothesis controls. -/

namespace Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension ProfileRelationalTails

private noncomputable def cumulative {X : ℕ ⥤ Type} (constant : ∀ m, ℕ → X.obj m)
    (natural : ∀ {m n} (f : m ⟶ n) j, X.map f (constant m j) = constant n j) (m : ℕ) :
    Behavior X m where
  app {n} _ := by classical exact (Finset.range (n + 1)).image (constant n)
  transport := by
    classical
    intro n k f g a member
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp member
    refine Finset.mem_image.mpr ⟨j, ?_, (natural g j).symm⟩
    have earlier := Finset.mem_range.mp hj
    have later := leOfHom g
    exact Finset.mem_range.mpr (by omega)

private theorem mem_cumulative {X : ℕ ⥤ Type} (constant : ∀ m, ℕ → X.obj m)
    (natural : ∀ {m n} (f : m ⟶ n) j, X.map f (constant m j) = constant n j)
    {m n : ℕ} (f : m ⟶ n) (j : ℕ) (hj : j ≤ n) :
    constant n j ∈ (cumulative constant natural m).app f := by
  classical
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩

abbrev coordinates : ℕ → Type := fun _ => ℕ

theorem world_not_finiteFutures : ¬ FiniteFutures ℕ := by
  intro finite
  haveI : FiniteFutures ℕ := finite
  haveI : Infinite (Σ n : ℕ, (0 : ℕ) ⟶ n) :=
    Infinite.of_injective (fun n : ℕ => (⟨n, homOfLE (Nat.zero_le n)⟩ : Σ k : ℕ, (0 : ℕ) ⟶ k))
      (fun _ _ same => congrArg Sigma.fst same)
  exact not_finite (Σ n : ℕ, (0 : ℕ) ⟶ n)

def nextTwoRule (i : ℕ) : Rule coordinates i where
  scope := {i, i + 1, i + 2}
  anchor := by simp
  after k member := by simp only [Finset.mem_insert, Finset.mem_singleton] at member; omega
  holds x := x ⟨i, by simp⟩ ≤ max (x ⟨i + 1, by simp⟩) (x ⟨i + 2, by simp⟩)
  join x y hx hy := _root_.sup_le
    (hx.trans (sup_le_sup le_sup_left le_sup_left))
    (hy.trans (sup_le_sup le_sup_right le_sup_right))
  zero_anchor x hx := by rw [hx]; exact Nat.zero_le _

def nextTwoRules (i : ℕ) (_ : Unit) : Rule coordinates i := nextTwoRule i

def constant (m j : ℕ) : Value nextTwoRules m :=
  ⟨fun _ => j, fun _ _ _ => le_max_left j j⟩

noncomputable def staircase (m : ℕ) : Behavior (values nextTwoRules) m :=
  cumulative constant (fun _ _ => rfl) m

def staircaseTail (m : ℕ) : Value nextTwoRules m :=
  ⟨fun k => k.1, by intro i _ _; exact (Nat.le_succ i).trans (le_max_left _ _)⟩

theorem staircase_value : evaluate nextTwoRules (staircase 0) = staircaseTail 0 := by
  classical
  apply (joins nextTwoRules).antisymm
  · apply evaluate_least
    intro n f a member k
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp member
    have earlier := Finset.mem_range.mp hj
    change j ≤ k.1
    have later := k.2
    omega
  · intro k
    have bound := evaluate_upper nextTwoRules (staircase 0) k.1 (homOfLE k.2) (constant k.1 k.1)
      (mem_cumulative (X := values nextTwoRules) constant (fun _ _ => rfl) (homOfLE k.2) k.1 le_rfl)
    exact bound ⟨k.1, le_rfl⟩

theorem staircase_coordinate (k : ℕ) :
    (evaluate nextTwoRules (staircase 0)).1 ⟨k, Nat.zero_le k⟩ = k := by
  rw [staircase_value]
  rfl

theorem action_staircase : (algebra nextTwoRules).a.app 0 (staircase 0) = staircaseTail 0 :=
  staircase_value

/-- This ambient tuple is deliberately not an admitted profile value. -/
def isolated : Tail coordinates 0 := fun k => if k.1 = 0 then 1 else 0

def evenMajorant : Value nextTwoRules 0 :=
  ⟨fun k => if k.1 % 2 = 0 then 1 else 0, by
    intro i _ r
    cases r
    change (if i % 2 = 0 then 1 else 0) ≤
      max (if (i + 1) % 2 = 0 then 1 else 0) (if (i + 2) % 2 = 0 then 1 else 0)
    by_cases hi : i % 2 = 0
    · have next : (i + 2) % 2 = 0 := by omega
      rw [if_pos hi, if_pos next]
      exact le_max_right _ _
    · rw [if_neg hi]
      exact Nat.zero_le _⟩

def oddMajorant : Value nextTwoRules 0 :=
  ⟨fun k => if k.1 = 0 ∨ k.1 % 2 = 1 then 1 else 0, by
    intro i _ r
    cases r
    change (if i = 0 ∨ i % 2 = 1 then 1 else 0) ≤
      max (if i + 1 = 0 ∨ (i + 1) % 2 = 1 then 1 else 0)
        (if i + 2 = 0 ∨ (i + 2) % 2 = 1 then 1 else 0)
    by_cases hi : i = 0 ∨ i % 2 = 1
    · rcases hi with rfl | hi
      · decide
      · have next : i + 2 = 0 ∨ (i + 2) % 2 = 1 := Or.inr (by omega)
        rw [if_pos (Or.inr hi), if_pos next]
        exact le_max_right _ _
    · rw [if_neg hi]
      exact Nat.zero_le _⟩

theorem isolated_not_satisfies : ¬ Satisfies nextTwoRules 0 isolated := by
  intro valid
  have first := valid 0 le_rfl ()
  change 1 ≤ max 0 0 at first
  exact (by decide : ¬ (1 ≤ max 0 0)) first

private theorem isolated_le_even (k : { k : ℕ // 0 ≤ k }) : isolated k ≤ evenMajorant.1 k := by
  change (if k.1 = 0 then 1 else 0) ≤ (if k.1 % 2 = 0 then 1 else 0)
  by_cases hk : k.1 = 0
  · have hm : k.1 % 2 = 0 := by omega
    rw [if_pos hk, if_pos hm]
  · rw [if_neg hk]
    exact Nat.zero_le _

private theorem isolated_le_odd (k : { k : ℕ // 0 ≤ k }) : isolated k ≤ oddMajorant.1 k := by
  change (if k.1 = 0 then 1 else 0) ≤ (if k.1 = 0 ∨ k.1 % 2 = 1 then 1 else 0)
  by_cases hk : k.1 = 0
  · rw [if_pos hk, if_pos (Or.inl hk)]
  · rw [if_neg hk]
    exact Nat.zero_le _

private theorem majorants_meet (k : { k : ℕ // 0 ≤ k }) :
    min (evenMajorant.1 k) (oddMajorant.1 k) = isolated k := by
  change min (if k.1 % 2 = 0 then 1 else 0) (if k.1 = 0 ∨ k.1 % 2 = 1 then 1 else 0) =
    (if k.1 = 0 then 1 else 0)
  by_cases hk : k.1 = 0
  · simp only [hk, Nat.zero_mod, if_pos, true_or]
    rfl
  · by_cases hm : k.1 % 2 = 0
    · have ho : ¬ (k.1 = 0 ∨ k.1 % 2 = 1) := by omega
      rw [if_pos hm, if_neg ho, if_neg hk]
      rfl
    · have ho : k.1 = 0 ∨ k.1 % 2 = 1 := Or.inr (by omega)
      rw [if_neg hm, if_pos ho, if_neg hk]
      rfl

theorem isolated_no_least_majorant :
    ¬ ∃ x : Value nextTwoRules 0, (∀ k, isolated k ≤ x.1 k) ∧
      ∀ y : Value nextTwoRules 0, (∀ k, isolated k ≤ y.1 k) → (joins nextTwoRules).le x y := by
  rintro ⟨x, bound, least⟩
  have evenBound := least evenMajorant isolated_le_even
  have oddBound := least oddMajorant isolated_le_odd
  have same : x.1 = isolated := by
    funext k
    apply le_antisymm
    · exact (le_min (evenBound k) (oddBound k)).trans_eq (majorants_meet k)
    · exact bound k
  exact isolated_not_satisfies (same ▸ x.2)

namespace Bounded

/-- The existential bound belongs to each value, not to a finite rule scope. -/
abbrev Value (m : ℕ) := { x : Tail coordinates m // ∃ B, ∀ k, x k ≤ B }

def restrict {m n : ℕ} (h : m ≤ n) (x : Value m) : Value n :=
  ⟨fun k => x.1 ⟨k.1, h.trans k.2⟩, by obtain ⟨B, bound⟩ := x.2; exact ⟨B, fun k => bound _⟩⟩

def values : ℕ ⥤ Type where
  obj := Value
  map f := ↾restrict (leOfHom f)
  map_id _ := by ext x k; rfl
  map_comp _ _ := by ext x k; rfl

def joins : Joins values where
  order _ := {
    le x y := ∀ k, x.1 k ≤ y.1 k
    le_refl _ _ := le_rfl
    le_trans _ _ _ first last k := (first k).trans (last k)
    le_antisymm _ _ first last := Subtype.ext (funext (fun k => le_antisymm (first k) (last k)))
    sup x y := ⟨fun k => max (x.1 k) (y.1 k), by
      obtain ⟨B, hb⟩ := x.2
      obtain ⟨C, hc⟩ := y.2
      exact ⟨max B C, fun k => max_le_max (hb k) (hc k)⟩⟩
    le_sup_left _ _ _ := le_max_left _ _
    le_sup_right _ _ _ := le_max_right _ _
    sup_le _ _ _ first last k := max_le (first k) (last k) }
  bottom m := ⟨fun _ => 0, ⟨0, fun _ => le_rfl⟩⟩
  bottom_le _ _ _ := Nat.zero_le _
  map_bottom _ := rfl
  map_sup _ _ _ := rfl

def constant (m j : ℕ) : Value m := ⟨fun _ => j, ⟨j, fun _ => le_rfl⟩⟩

noncomputable def births (m : ℕ) : Behavior values m := cumulative constant (fun _ _ => rfl) m

theorem births_no_upperBound : ¬ ∃ x, joins.ordered.UpperBound (births 0) x := by
  rintro ⟨x, bound⟩
  obtain ⟨B, bounded⟩ := x.2
  let k := B + 1
  have lower := bound k (homOfLE (Nat.zero_le k)) (constant k k)
    (mem_cumulative (X := values) constant (fun _ _ => rfl) (homOfLE (Nat.zero_le k)) k le_rfl)
  have impossible := (lower ⟨k, le_rfl⟩).trans (bounded ⟨k, Nat.zero_le k⟩)
  change B + 1 ≤ B at impossible
  exact Nat.not_succ_le_self B impossible

theorem no_stableSuprema : ¬ Nonempty (OrderedDiagram.StableSuprema joins.ordered) := by
  rintro ⟨S⟩
  exact births_no_upperBound ⟨S.sup (births 0), S.upper (births 0)⟩

def emptyRules (i : ℕ) : Empty → Rule coordinates i := Empty.elim

/-- An injective natural map into the exact empty-rule carrier is insufficient. -/
def inclusion : values ⟶ ProfileRelationalTails.values emptyRules where
  app _ := ↾fun x => ⟨x.1, fun _ _ r => r.elim⟩
  naturality _ _ _ := rfl

theorem inclusion_injective (m : ℕ) : Function.Injective (inclusion.app m) := by
  intro x y same
  apply Subtype.ext
  exact congrArg (fun z : ProfileRelationalTails.Value emptyRules m => z.1) same

theorem inclusion_preserves_order {m : ℕ} (x y : Value m) :
    joins.le x y ↔ (ProfileRelationalTails.joins emptyRules).le (inclusion.app m x) (inclusion.app m y) :=
  Iff.rfl

theorem inclusion_not_surjective : ¬ Function.Surjective (inclusion.app 0) := by
  intro onto
  let staircase : ProfileRelationalTails.Value emptyRules 0 := ⟨fun k => k.1, fun _ _ r => r.elim⟩
  obtain ⟨x, same⟩ := onto staircase
  obtain ⟨B, bound⟩ := x.2
  have raw := congrArg (fun v => v.1 ⟨B + 1, Nat.zero_le _⟩) same
  have below := bound ⟨B + 1, Nat.zero_le _⟩
  change x.1 ⟨B + 1, Nat.zero_le _⟩ = B + 1 at raw
  change x.1 ⟨B + 1, Nat.zero_le _⟩ ≤ B at below
  rw [raw] at below
  exact Nat.not_succ_le_self B below

end Bounded

namespace Nonincreasing

abbrev Value (m : ℕ) :=
  { x : Tail coordinates m // ∀ i (hi : m ≤ i), x ⟨i + 1, hi.trans (Nat.le_succ i)⟩ ≤ x ⟨i, hi⟩ }

def values : ℕ ⥤ Type where
  obj := Value
  map f := ↾fun x => ⟨fun k => x.1 ⟨k.1, (leOfHom f).trans k.2⟩,
    fun i hi => x.2 i ((leOfHom f).trans hi)⟩
  map_id _ := by ext x k; rfl
  map_comp _ _ := by ext x k; rfl

/-- Copy the first retained value into the discarded prefix. -/
def leftFill {m n : ℕ} (_h : m ≤ n) (x : Value n) : Value m := by
  refine ⟨fun k => if hk : n ≤ k.1 then x.1 ⟨k.1, hk⟩ else x.1 ⟨n, le_rfl⟩, ?_⟩
  intro i _
  change (if hk : n ≤ i + 1 then x.1 ⟨i + 1, hk⟩ else x.1 ⟨n, le_rfl⟩) ≤
    (if hk : n ≤ i then x.1 ⟨i, hk⟩ else x.1 ⟨n, le_rfl⟩)
  by_cases hi : n ≤ i
  · rw [dif_pos (hi.trans (Nat.le_succ i)), dif_pos hi]
    exact x.2 i hi
  · by_cases hs : n ≤ i + 1
    · rw [dif_pos hs, dif_neg hi]
      have indices : i + 1 = n := by omega
      have same : (⟨i + 1, hs⟩ : { k : ℕ // n ≤ k }) = ⟨n, le_rfl⟩ := Subtype.ext indices
      rw [same]
    · rw [dif_neg hs, dif_neg hi]

theorem map_leftFill {m n : ℕ} (h : m ≤ n) (x : Value n) :
    values.map (homOfLE h) (leftFill h x) = x := by
  apply Subtype.ext
  funext k
  change (if hk : n ≤ k.1 then x.1 ⟨k.1, hk⟩ else x.1 ⟨n, le_rfl⟩) = x.1 k
  rw [dif_pos k.2]

theorem map_surjective {m n : ℕ} (h : m ≤ n) : Function.Surjective (values.map (homOfLE h)) :=
  fun x => ⟨leftFill h x, map_leftFill h x⟩

def ordered : OrderedDiagram ℕ where
  P := values
  le x y := ∀ k, x.1 k ≤ y.1 k
  refl _ _ := le_rfl
  trans first last k := (first k).trans (last k)
  antisymm first last := Subtype.ext (funext (fun k => le_antisymm (first k) (last k)))
  map_mono := fun {_ _} f {_ _} below k => below ⟨k.1, (leOfHom f).trans k.2⟩

def constant (m j : ℕ) : Value m := ⟨fun _ => j, fun _ _ => le_rfl⟩

noncomputable def births (m : ℕ) : Behavior values m := cumulative constant (fun _ _ => rfl) m

theorem join_closed {m : ℕ} (x y : Value m) :
    ∀ i (hi : m ≤ i), max (x.1 ⟨i + 1, hi.trans (Nat.le_succ i)⟩) (y.1 ⟨i + 1, hi.trans (Nat.le_succ i)⟩) ≤
      max (x.1 ⟨i, hi⟩) (y.1 ⟨i, hi⟩) :=
  fun i hi => max_le_max (x.2 i hi) (y.2 i hi)

theorem zero_anchor_fails : ¬ ∀ x y : ℕ, x = 0 → y ≤ x := by
  intro all
  have impossible := all 0 1 rfl
  omega

theorem births_no_upperBound : ¬ ∃ x, ordered.UpperBound (births 0) x := by
  rintro ⟨x, bound⟩
  have descending : ∀ k, x.1 ⟨k, Nat.zero_le k⟩ ≤ x.1 ⟨0, le_rfl⟩ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (x.2 k (Nat.zero_le k)).trans ih
  let k := x.1 ⟨0, le_rfl⟩ + 1
  have lower := bound k (homOfLE (Nat.zero_le k)) (constant k k)
    (mem_cumulative (X := values) constant (fun _ _ => rfl) (homOfLE (Nat.zero_le k)) k le_rfl)
  have impossible := (lower ⟨k, le_rfl⟩).trans (descending k)
  change k ≤ x.1 ⟨0, le_rfl⟩ at impossible
  exact Nat.not_succ_le_self (x.1 ⟨0, le_rfl⟩) impossible

theorem no_stableSuprema : ¬ Nonempty (OrderedDiagram.StableSuprema ordered) := by
  rintro ⟨S⟩
  exact births_no_upperBound ⟨S.sup (births 0), S.upper (births 0)⟩

end Nonincreasing

end Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.coordinates' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.coordinates

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.world_not_finiteFutures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.world_not_finiteFutures

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.nextTwoRule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.nextTwoRule

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.nextTwoRules' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.nextTwoRules

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.constant

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.staircase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.staircase

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.staircaseTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.staircaseTail

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.staircase_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.staircase_value

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.staircase_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.staircase_coordinate

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.action_staircase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.action_staircase

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.isolated' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.isolated

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.evenMajorant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.evenMajorant

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.oddMajorant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.oddMajorant

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.isolated_not_satisfies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.isolated_not_satisfies

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.isolated_no_least_majorant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.isolated_no_least_majorant

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.Value' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.Value

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.restrict' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.restrict

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.values' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.values

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.joins' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.joins

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.constant' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.constant

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.births' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.births

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.births_no_upperBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.births_no_upperBound

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.no_stableSuprema' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.no_stableSuprema

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.emptyRules' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.emptyRules

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.inclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.inclusion

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.inclusion_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.inclusion_injective

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.inclusion_preserves_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.inclusion_preserves_order

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.inclusion_not_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Bounded.inclusion_not_surjective

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.Value' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.Value

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.values' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.values

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.leftFill' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.leftFill

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.map_leftFill' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.map_leftFill

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.map_surjective' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.map_surjective

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.ordered' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.ordered

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.constant' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.constant

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.births' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.births

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.join_closed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.join_closed

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.zero_anchor_fails' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.zero_anchor_fails

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.births_no_upperBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.births_no_upperBound

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.no_stableSuprema' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTailsExamples.Nonincreasing.no_stableSuprema

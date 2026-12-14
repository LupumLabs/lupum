import Cubical.ReachWitnessPure

/-! # The forward cube axiom as a scan: pure lemmas

No generated code. `Lone S x a b c`: the cube at `x` on `a, b, c` has `x + e a + e c` as its
only illegal vertex, the eight vertices listed as `lone_at` tests them.

* `forall_subset_ne_pair`: the subsets of `{a, b, c}` other than `{a, c}` are the seven that
  `lone_at` tests, for distinct axes.
* `lone_comm`: `Lone` is symmetric in `a` and `c`.
* `ForwardAt S y`: no `Lone` at `y` with `a < c` and `b` apart from both, as `forward_at`
  scans; `forwardCube_iff_scan`: `ForwardCube S` is `ForwardAt` at every reached vector.
* `forall_cell_iff`: over the cells marked by the reach table, `ForwardAt` at every cell is
  `ForwardCube` of the denoted system. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

section Pure

variable {Θ : Type*} [DecidableEq Θ] (S : VSys Θ)

/-- `x + e a + e c` is the only illegal vertex of the cube at `x` on `a, b, c`. -/
def Lone (x : Θ → ℕ) (a b c : Θ) : Prop :=
  ¬ S.legal (up x {a, c}) ∧ S.legal (up x ∅) ∧ S.legal (up x {a}) ∧ S.legal (up x {b}) ∧
    S.legal (up x {c}) ∧ S.legal (up x {a, b}) ∧ S.legal (up x {b, c}) ∧
    S.legal (up x {a, b, c})

omit S in
/-- The eight subsets of `{a, b, c}`, by membership of `a`, `b` and `c`. -/
theorem subset_triple_cases {a b c : Θ} {A : Finset Θ} (hA : A ⊆ ({a, b, c} : Finset Θ)) :
    A = ∅ ∨ A = {a} ∨ A = {b} ∨ A = {c} ∨ A = {a, b} ∨ A = {b, c} ∨ A = {a, c} ∨
      A = {a, b, c} := by
  have key : ∀ y, y ∈ A ↔ (y = a ∧ a ∈ A) ∨ (y = b ∧ b ∈ A) ∨ (y = c ∧ c ∈ A) := by
    intro y
    constructor
    · intro hy
      have := hA hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> simp [hy]
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
    simp only [ha, hb, hc, and_true, and_false, or_false, false_or] at key
  all_goals repeat
    (first | (refine Or.inl (Finset.ext fun y => ?_); simp [key]; done) | refine Or.inr ?_)
  all_goals ext y; simp [key]

/-- The subsets of `{a, b, c}` other than `{a, c}` are the seven that `lone_at` tests. -/
theorem forall_subset_ne_pair {a b c : Θ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (P : Finset Θ → Prop) :
    (∀ A ⊆ ({a, b, c} : Finset Θ), A ≠ {a, c} → P A) ↔
      P ∅ ∧ P {a} ∧ P {b} ∧ P {c} ∧ P {a, b} ∧ P {b, c} ∧ P {a, b, c} := by
  have hne : ∀ A : Finset Θ, (A = {a, c} → False) → A ≠ {a, c} := fun _ h => h
  constructor
  · intro h
    refine ⟨h _ (by simp) (hne _ fun e => ?_), h _ (by simp) (hne _ fun e => ?_),
      h _ (by simp) (hne _ fun e => ?_), h _ (by simp) (hne _ fun e => ?_),
      h _ (by simp [Finset.insert_subset_iff]) (hne _ fun e => ?_),
      h _ (by simp) (hne _ fun e => ?_),
      h _ subset_rfl (hne _ fun e => ?_)⟩
    all_goals
      have ea := congrArg (a ∈ ·) e
      have eb := congrArg (b ∈ ·) e
      have ec := congrArg (c ∈ ·) e
      simp [hab, hbc, hac, hab.symm, hac.symm] at ea eb ec
  · rintro ⟨h0, ha, hb, hc, hab', hbc', habc⟩ A hA hA'
    rcases subset_triple_cases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | assumption | exact absurd rfl hA'

/-- `Lone` is symmetric in `a` and `c`. -/
theorem lone_comm {x : Θ → ℕ} {a b c : Θ} : Lone S x a b c ↔ Lone S x c b a := by
  have h3 : ({c, b, a} : Finset Θ) = {a, b, c} := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  unfold Lone
  rw [h3, Finset.pair_comm c a, Finset.pair_comm c b, Finset.pair_comm b a]
  tauto

/-- No `Lone` at `y` with `a < c` and `b` apart from both: what `forward_at` scans. -/
def ForwardAt [LinearOrder Θ] (y : Θ → ℕ) : Prop :=
  ∀ a c : Θ, a < c → ∀ b, b ≠ a → b ≠ c → ¬ Lone S y a b c

/-- The forward cube axiom is `ForwardAt` at every reached vector. -/
theorem forwardCube_iff_scan [LinearOrder Θ] :
    ForwardCube S ↔ ∀ x, Reached S x → ForwardAt S x := by
  constructor
  · intro h x hx a c hac b hba hbc hl
    have hall := (forall_subset_ne_pair hba.symm hbc (ne_of_lt hac)
      (fun A => S.legal (up x A))).mpr hl.2
    exact hl.1 (h x hx a b c hba.symm hbc (ne_of_lt hac) hall)
  · intro h x hx a b c hab hbc hac hall
    by_contra hn
    have hl : Lone S x a b c := ⟨hn, (forall_subset_ne_pair hab hbc hac _).mp hall⟩
    rcases lt_or_gt_of_ne hac with hlt | hlt
    · exact h x hx a c hlt b hab.symm hbc hl
    · exact h x hx c a hlt b hbc hab.symm ((lone_comm S).mp hl)

end Pure

/-- With `seen` the reach table, `ForwardAt` at the vertex of every marked cell is the forward
cube axiom of the denoted system: a reached vector is legal, so in the box. -/
theorem forall_cell_iff {K : Usize} (extent : Array Usize K) (marks seen : Slice Bool)
    (hl : seen.val.length = size extent)
    (hs : ∀ x, InBox extent x → (seen.val[pos extent x]! = true ↔
      Reached (denote extent marks) x)) :
    (∀ j < seen.val.length, seen.val[j]! = true →
      ForwardAt (denote extent marks) (digitsOf extent j)) ↔
      ForwardCube (denote extent marks) := by
  rw [forwardCube_iff_scan]
  constructor
  · intro h x hx
    have hin : InBox extent x := (legal_of_reached hx).1
    have := h (pos extent x) (hl ▸ pos_lt_size hin) ((hs x hin).mpr hx)
    rwa [digitsOf_pos hin] at this
  · intro h j hj hsj
    apply h
    have hin := digitsOf_inBox extent j
    rw [← hs _ hin, pos_digitsOf_of_lt (hl ▸ hj)]
    exact hsj

end cubical

/-- info: 'cubical.subset_triple_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.subset_triple_cases

/-- info: 'cubical.forall_subset_ne_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forall_subset_ne_pair

/-- info: 'cubical.lone_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.lone_comm

/-- info: 'cubical.forwardCube_iff_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forwardCube_iff_scan

/-- info: 'cubical.forall_cell_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forall_cell_iff

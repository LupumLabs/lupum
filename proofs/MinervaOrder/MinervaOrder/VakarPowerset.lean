/-
The intersection proposal in Vákár, thesis §5.3.3.5 (printed p. 216),
fails the composition law of Definition 5.3.2 (printed p. 210).

These are actual sets and the full powerset bind. The counterexample uses
only three outcomes, two intermediate branches, and one evidence value.
The general criterion identifies precisely when this particular filtered
operation composes. A separate four-equation argument then rules out every
operation satisfying the necessary Set-level fragment of Definition 5.3.2
on unrestricted families. This does not rule out changing the value model.
-/
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

namespace MinervaOrder.VakarPowerset

variable {α β ι : Type*}

/-- Ordinary powerset Kleisli extension. -/
def bind (S : Set α) (f : α → Set β) : Set β :=
  {b | ∃ a ∈ S, b ∈ f a}

/-- A subfamily of a common evidence carrier, sufficient for a counterexample
to the unrestricted families-of-sets proposal. -/
def BranchesIn (B : Set α → Set β) (f : α → Set β) : Prop :=
  ∀ a, f a ⊆ B {a}

/-- The operation proposed on printed p. 216: union, then intersection. -/
def filtered (B : Set α → Set β) (f : α → Set β) (S : Set α) : Set β :=
  bind S f ∩ B S

theorem filtered_subset (B : Set α → Set β) (f : α → Set β) (S : Set α) :
    filtered B f S ⊆ B S := fun _ h => h.2

theorem bind_singleton (f : α → Set β) (a : α) : bind {a} f = f a := by
  ext b
  simp [bind]

theorem filtered_singleton {B : Set α → Set β} {f : α → Set β}
    (hf : BranchesIn B f) (a : α) : filtered B f {a} = f a := by
  rw [filtered, bind_singleton]
  exact Set.inter_eq_left.mpr (hf a)

theorem filtered_const {K : Set β} {f : α → Set β}
    (hf : ∀ a, f a ⊆ K) (S : Set α) :
    filtered (fun _ => K) f S = bind S f := by
  apply Set.inter_eq_left.mpr
  rintro b ⟨a, _, hb⟩
  exact hf a hb

/-- The family on the source powerset required by the composition law. -/
def pullFamily (B : Set α → Set β) (g : ι → Set α) : Set ι → Set β :=
  fun S => B (bind S g)

/-- The right-hand side really has well-typed singleton branches. -/
theorem staged_branches_in (B : Set α → Set β) (g : ι → Set α)
    (f : α → Set β) :
    BranchesIn (pullFamily B g) (fun i => filtered B f (g i)) := by
  intro i
  simpa [pullFamily, bind_singleton] using filtered_subset B f (g i)

/-- Filtering at intermediate worlds can only lose final evidence. -/
theorem staged_subset_flat (B : Set α → Set β) (g : ι → Set α)
    (f : α → Set β) (S : Set ι) :
    filtered (pullFamily B g) (fun i => filtered B f (g i)) S ⊆
      filtered B f (bind S g) := by
  rintro b ⟨⟨i, hi, ⟨⟨a, ha, hb⟩, _⟩⟩, hB⟩
  exact ⟨⟨a, ⟨i, hi, ha⟩, hb⟩, hB⟩

/-- Evidence accepted at a singleton and a larger world must survive every
intermediate world containing that singleton. This is weaker than monotonicity. -/
def NoResurrection (B : Set α → Set β) : Prop :=
  ∀ (a : α) (S T : Set α), a ∈ S → S ⊆ T → B {a} ∩ B T ⊆ B S

/-- The exact sufficient condition for the proposed operation's composition. -/
theorem filtered_comp {B : Set α → Set β} (hB : NoResurrection B)
    (g : ι → Set α) {f : α → Set β} (hf : BranchesIn B f) (S : Set ι) :
    filtered B f (bind S g) =
      filtered (pullFamily B g) (fun i => filtered B f (g i)) S := by
  apply Set.Subset.antisymm
  · rintro b ⟨⟨a, ⟨i, hi, ha⟩, hb⟩, hT⟩
    refine ⟨⟨i, hi, ⟨⟨a, ha, hb⟩, ?_⟩⟩, hT⟩
    exact hB a (g i) (bind S g) ha (fun x hx => ⟨i, hi, hx⟩) ⟨hf a hb, hT⟩
  · exact staged_subset_flat B g f S

/-- Only two intermediate branches suffice to test the condition. -/
def BinaryComposition (B : Set α → Set β) : Prop :=
  ∀ (g : Bool → Set α) (f : α → Set β), BranchesIn B f →
    filtered B f (bind Set.univ g) =
      filtered (pullFamily B g) (fun i => filtered B f (g i)) Set.univ

theorem binaryComposition_iff_noResurrection (B : Set α → Set β) :
    BinaryComposition B ↔ NoResurrection B := by
  constructor
  · intro h a S T ha hST b hb
    let g : Bool → Set α := fun i => if i then S else T \ S
    let f : α → Set β := fun x => {y | x = a ∧ y = b}
    have hg : bind Set.univ g = T := by
      ext x
      simp only [bind, Set.mem_setOf_eq, Set.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        cases i with
        | false => exact hi.1
        | true => exact hST hi
      · intro hx
        by_cases hs : x ∈ S
        · exact ⟨true, hs⟩
        · exact ⟨false, hx, hs⟩
    have hf : BranchesIn B f := by
      rintro x y ⟨rfl, rfl⟩
      exact hb.1
    have hflat : b ∈ filtered B f (bind Set.univ g) := by
      rw [hg]
      exact ⟨⟨a, hST ha, rfl, rfl⟩, hb.2⟩
    rw [h g f hf] at hflat
    obtain ⟨⟨i, _, ⟨⟨x, hx, hxa, _⟩, hi⟩⟩, _⟩ := hflat
    subst x
    cases i with
    | false => exact False.elim (hx.2 ha)
    | true => exact hi
  · intro h g f hf
    exact filtered_comp h g hf Set.univ

/-- Covariant inclusion transport is a sufficient, stronger discipline. -/
theorem monotone_noResurrection {B : Set α → Set β} (hB : Monotone B) :
    NoResurrection B := by
  intro a S T ha _ b hb
  exact hB (Set.singleton_subset_iff.mpr ha) hb.1

/-- Two outcomes cannot exhibit this failure, whatever the evidence carrier. -/
theorem bool_noResurrection (B : Set Bool → Set β) : NoResurrection B := by
  classical
  intro a S T ha hST b hb
  by_cases hother : (!a) ∈ S
  · have hTS : T ⊆ S := by
      intro x _
      cases a <;> cases x <;> simp_all
    have hEq : S = T := Set.Subset.antisymm hST hTS
    simpa [hEq] using hb.2
  · have hEq : S = {a} := by
      ext x
      cases a <;> cases x <;> simp_all
    simpa [hEq] using hb.1

namespace Counterexample

/-- Acceptance requires outcome 0; admitting outcome 1 additionally requires 2. -/
def family (S : Set (Fin 3)) : Set Unit :=
  { _u | 0 ∈ S ∧ (1 ∈ S → 2 ∈ S) }

/-- Only outcome 0 supplies the sole evidence value. -/
def branch (a : Fin 3) : Set Unit := { _u | a = 0 }

/-- One intermediate choice encounters the forbidden world {0,1}. -/
def step (i : Bool) : Set (Fin 3) := if i then {0, 1} else {2}

theorem branches_in : BranchesIn family branch := by
  intro a u hu
  change a = 0 at hu
  subst a
  simp [family]

theorem flat_eq : filtered family branch (bind Set.univ step) = Set.univ := by
  ext u
  simp [filtered, bind, step, branch, family]

theorem staged_eq :
    filtered (pullFamily family step) (fun i => filtered family branch (step i))
      Set.univ = ∅ := by
  ext u
  simp [filtered, bind, step, branch, family]

/-- Both sides are well typed, but the required equality is false. -/
theorem composition_fails :
    filtered family branch (bind Set.univ step) ≠
      filtered (pullFamily family step) (fun i => filtered family branch (step i))
        Set.univ := by
  rw [flat_eq, staged_eq]
  intro h
  have hu : () ∈ (Set.univ : Set Unit) := Set.mem_univ ()
  rw [h] at hu
  exact hu

theorem not_noResurrection : ¬ NoResurrection family := by
  intro h
  exact composition_fails (filtered_comp h step branches_in Set.univ)

end Counterexample

/-! ## No extension on unrestricted families

`Extension` is a necessary fragment, not a complete categorical model.
Composition is Definition 5.3.2 with empty contexts and free computation
types; ordinary-bind agreement identifies the extension of `g` with `bind`.
All evidence fibers are subsets of `Unit`. The operation is given arbitrary
values on ill-typed branch data, but no law is required there. A typed-only
operation can be totalized by returning the empty set on those inputs.
-/

/-- A necessary fragment of the unrestricted powerset/families extension laws. -/
structure Extension where
  run : {A : Type} → (Set A → Set Unit) → (A → Set Unit) → Set A → Set Unit
  typed : ∀ {A : Type} (B : Set A → Set Unit) (f : A → Set Unit),
    BranchesIn B f → ∀ S, run B f S ⊆ B S
  singleton : ∀ {A : Type} (B : Set A → Set Unit) (f : A → Set Unit),
    BranchesIn B f → ∀ a, run B f {a} = f a
  comp : ∀ {A I : Type} (B : Set A → Set Unit) (g : I → Set A)
    (f : A → Set Unit), BranchesIn B f → ∀ S,
    run B f (bind S g) = run (pullFamily B g) (fun i => run B f (g i)) S

/-- The same necessary laws restricted to finite outcome carriers. -/
structure FiniteExtension where
  run : ∀ {A : Type} [Finite A], (Set A → Set Unit) → (A → Set Unit) → Set A → Set Unit
  typed : ∀ {A : Type} [Finite A] (B : Set A → Set Unit) (f : A → Set Unit),
    BranchesIn B f → ∀ S, run B f S ⊆ B S
  singleton : ∀ {A : Type} [Finite A] (B : Set A → Set Unit) (f : A → Set Unit),
    BranchesIn B f → ∀ a, run B f {a} = f a
  comp : ∀ {A I : Type} [Finite A] [Finite I] (B : Set A → Set Unit) (g : I → Set A)
    (f : A → Set Unit), BranchesIn B f → ∀ S,
    run B f (bind S g) = run (pullFamily B g) (fun i => run B f (g i)) S

/-- Full powerset extension supplies the finite-carrier restriction. -/
def Extension.restrictFinite (E : Extension) : FiniteExtension where
  run := fun B f S => E.run B f S
  typed := fun B f hf S => E.typed B f hf S
  singleton := fun B f hf a => E.singleton B f hf a
  comp := fun B g f hf S => E.comp B g f hf S

theorem FiniteExtension.run_eq_empty (E : FiniteExtension) {A : Type} [Finite A]
    {B : Set A → Set Unit} {f : A → Set Unit} (hf : BranchesIn B f)
    {S : Set A} (hB : B S = ∅) : E.run B f S = ∅ := by
  apply Set.Subset.antisymm
  · simpa [hB] using E.typed B f hf S
  · exact Set.empty_subset _

namespace Nonexistence

/-- The common pulled-back family: the successful source branch is `true`. -/
def common (S : Set Bool) : Set Unit := {_u | true ∈ S}

def zero {A : Type} : A → Set Unit := fun _ => ∅

def token : Bool → Set Unit := fun i => {_u | i = true}

/-- One source branch fails and the other returns the only target value. -/
def collapse (i : Bool) : Set Unit := if i then {()} else ∅

private theorem collapse_union : bind Set.univ collapse = {()} := by
  ext u
  simp [bind, collapse]

private theorem collapse_pull : pullFamily (fun S : Set Unit => S) collapse = common := by
  funext S
  ext u
  cases u
  simp [pullFamily, bind, collapse, common]

private theorem zero_in : BranchesIn (fun S : Set Unit => S) zero := by
  intro a
  exact Set.empty_subset _

private theorem one_in :
    BranchesIn (fun S : Set Unit => S) (fun _ => Set.univ) := by
  intro a u _
  cases a
  cases u
  rfl

/-- Composition with failure/return forces the zero section to stay empty. -/
theorem common_zero (E : FiniteExtension) : E.run common zero Set.univ = ∅ := by
  have stages :
      (fun i => E.run (fun S : Set Unit => S) zero (collapse i)) = zero := by
    funext i
    cases i with
    | false => exact E.run_eq_empty zero_in rfl
    | true => exact E.singleton _ _ zero_in ()
  have h := E.comp (fun S : Set Unit => S) collapse zero zero_in Set.univ
  rw [collapse_union, E.singleton _ _ zero_in (), collapse_pull, stages] at h
  exact h.symm

/-- The same composition forces a token at `true` to survive. -/
theorem common_token (E : FiniteExtension) : E.run common token Set.univ = Set.univ := by
  have stages :
      (fun i => E.run (fun S : Set Unit => S) (fun _ => Set.univ) (collapse i)) =
        token := by
    funext i
    cases i with
    | false => simpa [token, collapse] using E.run_eq_empty one_in (S := ∅) rfl
    | true => simpa [token, collapse] using E.singleton _ _ one_in ()
  have h := E.comp (fun S : Set Unit => S) collapse (fun _ => Set.univ)
    one_in Set.univ
  rw [collapse_union, E.singleton _ _ one_in (), collapse_pull, stages] at h
  exact h.symm

/-- Exactly {0}, {1}, and {0,1,2} admit evidence. -/
def family (S : Set (Fin 3)) : Set Unit :=
  {_u | (0 ∈ S ∨ 1 ∈ S) ∧ (2 ∈ S ↔ 0 ∈ S ∧ 1 ∈ S)}

def branch (a : Fin 3) : Set Unit := {_u | a = 0}

/-- This grouping loses the only token in the empty fiber at {0,2}. -/
def left (i : Bool) : Set (Fin 3) := if i then {1} else {0, 2}

/-- This grouping retains it at the singleton {0}. -/
def right (i : Bool) : Set (Fin 3) := if i then {0} else {1, 2}

private theorem branch_in : BranchesIn family branch := by
  intro a u hu
  change a = 0 at hu
  subst a
  simp [family]

private theorem left_union : bind Set.univ left = Set.univ := by
  ext a
  fin_cases a <;> simp [bind, left]

private theorem right_union : bind Set.univ right = Set.univ := by
  ext a
  fin_cases a <;> simp [bind, right]

private theorem left_pull : pullFamily family left = common := by
  funext S
  ext u
  simp [pullFamily, bind, left, family, common]
  tauto

private theorem right_pull : pullFamily family right = common := by
  funext S
  ext u
  simp [pullFamily, bind, right, family, common]
  tauto

theorem forced_empty (E : FiniteExtension) : E.run family branch Set.univ = ∅ := by
  have stages : (fun i => E.run family branch (left i)) = zero := by
    funext i
    cases i with
    | false =>
      apply E.run_eq_empty branch_in
      ext u
      simp [left, family]
    | true => simpa [left, branch, zero] using E.singleton family branch branch_in 1
  have h := E.comp family left branch branch_in Set.univ
  rw [left_union, left_pull, stages, common_zero] at h
  exact h

theorem forced_univ (E : FiniteExtension) : E.run family branch Set.univ = Set.univ := by
  have stages : (fun i => E.run family branch (right i)) = token := by
    funext i
    cases i with
    | false =>
      have he := E.run_eq_empty branch_in (S := right false) (by
        ext u
        simp [right, family])
      simpa [token] using he
    | true => simpa [right, branch, token] using E.singleton family branch branch_in 0
  have h := E.comp family right branch branch_in Set.univ
  rw [right_union, right_pull, stages, common_token] at h
  exact h

end Nonexistence

/-- No choice of dependent extension satisfies even this necessary fragment.
The contradiction uses four composition instances on finite sets. -/
theorem no_finite_extension : IsEmpty FiniteExtension := by
  constructor
  intro E
  have h : (∅ : Set Unit) = Set.univ :=
    (Nonexistence.forced_empty E).symm.trans (Nonexistence.forced_univ E)
  have hu : () ∈ (Set.univ : Set Unit) := Set.mem_univ ()
  rw [← h] at hu
  exact hu

/-- The full-powerset interface is excluded by its finite restriction. -/
theorem no_extension : IsEmpty Extension :=
  ⟨fun E => no_finite_extension.false E.restrictFinite⟩

end MinervaOrder.VakarPowerset

/-! Exact public theorem axiom footprints. -/

/-- info: 'MinervaOrder.VakarPowerset.filtered_subset' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.filtered_subset

/-- info: 'MinervaOrder.VakarPowerset.bind_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.bind_singleton

/-- info: 'MinervaOrder.VakarPowerset.filtered_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.filtered_singleton

/-- info: 'MinervaOrder.VakarPowerset.filtered_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.filtered_const

/-- info: 'MinervaOrder.VakarPowerset.staged_branches_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.staged_branches_in

/-- info: 'MinervaOrder.VakarPowerset.staged_subset_flat' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.staged_subset_flat

/-- info: 'MinervaOrder.VakarPowerset.filtered_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.filtered_comp

/-- info: 'MinervaOrder.VakarPowerset.binaryComposition_iff_noResurrection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.binaryComposition_iff_noResurrection

/-- info: 'MinervaOrder.VakarPowerset.monotone_noResurrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.monotone_noResurrection

/-- info: 'MinervaOrder.VakarPowerset.bool_noResurrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.bool_noResurrection

/-- info: 'MinervaOrder.VakarPowerset.Counterexample.branches_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.Counterexample.branches_in

/-- info: 'MinervaOrder.VakarPowerset.Counterexample.flat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.Counterexample.flat_eq

/-- info: 'MinervaOrder.VakarPowerset.Counterexample.staged_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.Counterexample.staged_eq

/-- info: 'MinervaOrder.VakarPowerset.Counterexample.composition_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.Counterexample.composition_fails

/-- info: 'MinervaOrder.VakarPowerset.Counterexample.not_noResurrection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.Counterexample.not_noResurrection

/-- info: 'MinervaOrder.VakarPowerset.FiniteExtension.run_eq_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.FiniteExtension.run_eq_empty

/-- info: 'MinervaOrder.VakarPowerset.Nonexistence.common_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.Nonexistence.common_zero

/-- info: 'MinervaOrder.VakarPowerset.Nonexistence.common_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.Nonexistence.common_token

/-- info: 'MinervaOrder.VakarPowerset.Nonexistence.forced_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.Nonexistence.forced_empty

/-- info: 'MinervaOrder.VakarPowerset.Nonexistence.forced_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.Nonexistence.forced_univ

/-- info: 'MinervaOrder.VakarPowerset.no_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.no_extension

/-- info: 'MinervaOrder.VakarPowerset.no_finite_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarPowerset.no_finite_extension

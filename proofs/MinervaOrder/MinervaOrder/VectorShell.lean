/-
The vector-grade shell decision (S479 intake).

The brief (completeness refinement under entangled observables)
declined to predict the vector shell's shape from published theory: it
prescribed the GRS relative-shell generator, its continuity discharge,
and a Moore-closure computation, and it recorded as open which of four
outcomes holds for the have-set grade vector under union and
intersection. This file decides the question on the shorter route the
S478 scalar chapter already opened: the shell of a saturation
abstraction is the Cartesian closure of the full observable family,
over arbitrary set maps, with no continuity spent. The vector-specific
landscape is then settled by witnesses.

The carrier is `FiniteSupport.Support`. Canonical have-sets use stations
`1..`; the floor reads the 1-based gap-free prefix, and every theorem
holds at the larger carrier. The grade vector of a set is
`(total, floor)`; the excess `total - floor` is definitionally dependent
(`vgrade_congr_excess`), so the pair is the whole vector.

Contents, by section:
* The generic shell theorem: observable-completeness of the joint and
  Cartesian closures, and Cartesian maximality over arbitrary set maps
  (`cartClosure_greatest`). The scalar `complete_le_profileClosure` is
  the three-observable instance; the base and the output observables
  are peers.
* The imported floor algebra: prefix subset, leastness, monotonicity,
  meet-exactness (`floor_inter`), and supermodularity. The plan's
  set-level ladder, items 2 through 4.
* The imported excess algebra: the exchange balance in exact additive
  form
  (`exchange_balance`, the R-163 identity with the surplus equal to
  the prefix advance), submodularity, and non-monotonicity.
* The no-majorant family: the even/odd witness makes the union floor
  exceed any function of the input floors (`floor_no_majorant`, the
 prompt's V1 at arbitrary bound), and the insert floor jump is
  unbounded (`insert_floor_jump`).
* The vector closures: the base saturation by input grade vectors, the
  shell (`vecShell`, Cartesian over input, union, and intersection
  grades), the joint closure, the defect-style repair, and the
  scalar-marginal closure.
* The decision: the base is incomplete already at a principal input;
  the shell is complete for both operations and greatest over
  arbitrary set maps; the shell is a proper abstraction, so the
  no-majorant observable does NOT degenerate the shell to the concrete
  domain (`no_majorant_yet_shell_proper` refutes the V1-to-identity
  inference the brief warned against); the joint closure is strictly
  finer than the shell (the mixed witness); the modular repair of the
  scalar chapter dies (`vecDefectClosure_incomplete`: input grades plus
  intersection grade do not determine the union floor); and the shell
  does not factor through scalar marginals
  (`vecMarginals_incomplete`): the vector observables must be matched
  as tuples. Verdict: the vector lane may state a shell claim, in the
  extended-vocabulary Cartesian form, never in a per-coordinate basis.
-/
import MinervaOrder.GradeAbstraction
import MinervaOrder.FiniteSupport

namespace MinervaOrder

namespace VectorShell

open FiniteSupport GradeAbstraction

/-! ## The generic shell theorem

Completeness is per observable: a refinement is complete for an
observable when refining adds no observable values. The joint and
Cartesian closures of a family are complete for every member, and the
Cartesian closure is greatest among all set maps whose observable
images do not grow. No closure axioms and no continuity are spent; the
base abstraction and the operation outputs enter as peer observables. -/

section Shell

variable {α γ : Type*} {ι : Type*} {β : ι → Type*}

/-- Completeness of an input refinement for one observable, at one
input set: refining adds no observable values. -/
def ObsCompleteAt (o : α → γ) (η : Set α → Set α) (X : Set α) : Prop :=
  o '' η X = o '' X

/-- Global observable-completeness: complete at every input set. -/
def ObsComplete (o : α → γ) (η : Set α → Set α) : Prop :=
  ∀ X, ObsCompleteAt o η X

/-- The joint closure is complete for every observable of its
family. -/
theorem jointClosure_obsComplete (o : ∀ i, α → β i) (i : ι) :
    ObsComplete (o i) (jointClosure o) := by
  intro X
  apply Set.Subset.antisymm
  · rintro _ ⟨y, ⟨x, hx, h⟩, rfl⟩
    exact ⟨x, hx, (h i).symm⟩
  · exact Set.image_mono (jointClosure_extensive o X)

/-- The Cartesian closure is complete for every observable of its
family. -/
theorem cartClosure_obsComplete (o : ∀ i, α → β i) (i : ι) :
    ObsComplete (o i) (cartClosure o) := by
  intro X
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, h⟩ := hy i
    exact ⟨x, hx, h.symm⟩
  · exact Set.image_mono (cartClosure_extensive o X)

/-- The generic shell theorem: every set map whose observable images
do not grow sits inside the Cartesian closure of the family. With
`cartClosure_obsComplete`, the Cartesian closure is the greatest
complete refinement; no closure axioms are spent on the competitor. -/
theorem cartClosure_greatest (o : ∀ i, α → β i) (η : Set α → Set α)
    (h : ∀ i X, o i '' η X ⊆ o i '' X) :
    ∀ X, η X ⊆ cartClosure o X := by
  intro X y hy i
  obtain ⟨x, hx, hxy⟩ := h i X ⟨y, hy, rfl⟩
  exact ⟨x, hx, hxy.symm⟩

end Shell

/-! ## The no-majorant family

The even/odd family realizes input floors `1` and `0` with an
arbitrarily deep union floor: no function of the input floors alone
majorizes the union floor. The insert floor jump is the unary twin. -/

/-- `n` stations on odd values `1, 3, ..`. -/
def odds1 (n : ℕ) : Support :=
  (Finset.range n).map
    ⟨fun i => 2 * i + 1, fun _ _ h => by dsimp only at h; omega⟩

/-- `n` stations on even values `2, 4, ..`. -/
def evens1 (n : ℕ) : Support :=
  (Finset.range n).map
    ⟨fun i => 2 * i + 2, fun _ _ h => by dsimp only at h; omega⟩

@[simp] theorem mem_odds1 {n x : ℕ} :
    x ∈ odds1 n ↔ ∃ i < n, 2 * i + 1 = x := by
  simp [odds1]

@[simp] theorem mem_evens1 {n x : ℕ} :
    x ∈ evens1 n ↔ ∃ i < n, 2 * i + 2 = x := by
  simp [evens1]

/-- Odds and evens interleave into a full prefix. -/
theorem odds1_union_evens1 (n : ℕ) :
    odds1 n ∪ evens1 n = Finset.Icc 1 (2 * n) := by
  ext x
  simp only [Finset.mem_union, mem_odds1, mem_evens1, Finset.mem_Icc]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega
  · rintro ⟨h1, h2⟩
    rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr ⟨k - 1, by omega, by omega⟩
    · exact Or.inl ⟨k, by omega, by omega⟩

theorem floor_odds1 {n : ℕ} (hn : 1 ≤ n) : floor (odds1 n) = 1 := by
  refine le_antisymm ?_ (le_floor ?_)
  · by_contra hlt
    rw [not_le] at hlt
    have h2 : 2 ∈ odds1 n :=
      floor_subset _ (Finset.mem_Icc.mpr ⟨by omega, hlt⟩)
    rw [mem_odds1] at h2
    obtain ⟨i, _, hi⟩ := h2
    omega
  · intro x hx
    rw [Finset.mem_Icc] at hx
    rw [mem_odds1]
    exact ⟨0, by omega, by omega⟩

theorem floor_evens1 (n : ℕ) : floor (evens1 n) = 0 := by
  by_contra h
  have h1 : 1 ∈ evens1 n :=
    floor_subset _ (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
  rw [mem_evens1] at h1
  obtain ⟨i, _, hi⟩ := h1
  omega

/-- V1 at arbitrary bound: the union floor escapes every function of
the input floors alone. -/
theorem floor_no_majorant (F : ℕ × ℕ → ℕ) :
    ∃ A B : Support, F (floor A, floor B) < floor (A ∪ B) := by
  refine ⟨odds1 (F (1, 0) + 1), evens1 (F (1, 0) + 1), ?_⟩
  rw [floor_odds1 (by omega), floor_evens1, odds1_union_evens1,
    floor_Icc]
  omega

/-- The unary twin: one insert grows the floor past any bound. -/
theorem insert_floor_jump (n : ℕ) :
    ∃ (S : Support) (s : ℕ), floor S = 0 ∧ n ≤ floor (insert s S) := by
  refine ⟨Finset.Icc 2 (n + 1), 1, ?_, ?_⟩
  · by_contra h
    have h1 : 1 ∈ Finset.Icc 2 (n + 1) :=
      floor_subset _ (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
    rw [Finset.mem_Icc] at h1
    omega
  · have hins : insert 1 (Finset.Icc 2 (n + 1)) = Finset.Icc 1 (n + 1) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hins, floor_Icc]
    omega

/-! ## The vector observables and their closures -/

/-- The grade vector: total and floor. -/
def vgrade (S : Support) : ℕ × ℕ := (S.card, floor S)

/-- The grade vector determines the excess: the third coordinate is
definitionally dependent, so the pair is the whole vector. -/
theorem vgrade_congr_excess {S T : Support} (h : vgrade S = vgrade T) :
    excess S = excess T := by
  simp only [vgrade, Prod.mk.injEq] at h
  simp only [excess, h.1, h.2]

/-- The input observable: the pair of grade vectors. -/
def vpair (x : Support × Support) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (vgrade x.1, vgrade x.2)

/-- The union output observable. -/
def unionGrade (x : Support × Support) : ℕ × ℕ := vgrade (x.1 ∪ x.2)

/-- The intersection output observable. -/
def interGrade (x : Support × Support) : ℕ × ℕ := vgrade (x.1 ∩ x.2)

/-- The three observables of the binary vector model. -/
inductive VIdx : Type
  | inp
  | un
  | int

/-- Codomains of the three observables. -/
abbrev vCod : VIdx → Type
  | .inp => (ℕ × ℕ) × (ℕ × ℕ)
  | .un => ℕ × ℕ
  | .int => ℕ × ℕ

/-- The observable family itself. -/
def vObs : ∀ i, Support × Support → vCod i
  | .inp => vpair
  | .un => unionGrade
  | .int => interGrade

/-- The base abstraction: saturate by the input grade vectors. -/
def vecBaseClosure (X : Set (Support × Support)) : Set (Support × Support) :=
  {y | ∃ x ∈ X, vpair y = vpair x}

/-- The vector shell: the Cartesian closure of the full family. -/
def vecShell : Set (Support × Support) → Set (Support × Support) :=
  cartClosure vObs

/-- The joint closure: one witness for the whole profile. -/
def vecJoint : Set (Support × Support) → Set (Support × Support) :=
  jointClosure vObs

/-- The defect-style repair: input grades plus the intersection
grade, one witness. The scalar chapter's complete repair shape. -/
def vecDefectClosure (X : Set (Support × Support)) : Set (Support × Support) :=
  {y | ∃ x ∈ X, vpair y = vpair x ∧ interGrade y = interGrade x}

/-- The four support parts a scalar coordinate can read. -/
inductive MPart : Type
  | left
  | right
  | uni
  | intr

/-- The part read by a marginal coordinate. -/
def mset : MPart → Support × Support → Support
  | .left => fun x => x.1
  | .right => fun x => x.2
  | .uni => fun x => x.1 ∪ x.2
  | .intr => fun x => x.1 ∩ x.2

/-- The eight scalar coordinates: grade or floor of each part. -/
def mObs : MPart × Bool → Support × Support → ℕ
  | (p, true) => fun x => (mset p x).card
  | (p, false) => fun x => floor (mset p x)

/-- The scalar-marginal closure: every coordinate matched
independently. -/
def vecMarginals : Set (Support × Support) → Set (Support × Support) :=
  cartClosure (fun p : MPart × Bool => mObs p)

/-! ## The decision

The base saturation is incomplete already at a principal input (V1 as
a completeness failure). The shell is complete for union and
intersection, greatest over arbitrary set maps, and a proper
abstraction: the no-majorant floor does not force the concrete
domain. The joint closure is strictly finer than the shell, the
scalar chapter's modular repair fails, and the scalar-marginal
closure is incomplete: the shell does not factor through coordinates. -/

/-- The principal witness: equal input grade vectors. -/
def dotsP : Support × Support := ({1}, {2})

/-- Same input grade vectors as `dotsP`, different union floor. -/
def dotsQ : Support × Support := ({1}, {3})

/-- The base saturation is incomplete for union at a principal input:
the union floor is not a function of the input grade vectors. -/
theorem vecBaseClosure_incomplete_at_principal :
    ¬ ObsCompleteAt unionGrade vecBaseClosure {dotsP} := by
  intro h
  have hq : unionGrade dotsQ ∈ unionGrade '' vecBaseClosure {dotsP} :=
    ⟨dotsQ, ⟨dotsP, rfl, by decide⟩, rfl⟩
  rw [h] at hq
  obtain ⟨x, hx, hg⟩ := hq
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact absurd hg (by decide)

/-- Global incompleteness of the base saturation. -/
theorem vecBase_incomplete : ¬ ObsComplete unionGrade vecBaseClosure :=
  fun h => vecBaseClosure_incomplete_at_principal (h {dotsP})

/-- The shell is complete for every observable of the family. -/
theorem vecShell_complete (i : VIdx) : ObsComplete (vObs i) vecShell :=
  cartClosure_obsComplete vObs i

/-- The shell refines the base saturation. -/
theorem vecShell_le_vecBaseClosure (X : Set (Support × Support)) :
    vecShell X ⊆ vecBaseClosure X :=
  fun _ hy => hy .inp

/-- Shell maximality: every set map below the base saturation that is
complete for union and intersection sits inside the shell. No closure
axioms are spent on the competitor. -/
theorem vecShell_greatest (η : Set (Support × Support) → Set (Support × Support))
    (hbase : ∀ X, η X ⊆ vecBaseClosure X)
    (hun : ObsComplete unionGrade η)
    (hint : ObsComplete interGrade η) :
    ∀ X, η X ⊆ vecShell X := by
  apply cartClosure_greatest
  intro i X
  cases i with
  | inp =>
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, h⟩ := hbase X hy
    exact ⟨x, hx, h.symm⟩
  | un => exact (hun X).subset
  | int => exact (hint X).subset

/-- On principal inputs the shell collapses to the joint profile: the
principal-basis caveat, generically inherited. -/
theorem vecShell_singleton (x : Support × Support) :
    vecShell {x} = vecJoint {x} :=
  cartClosure_singleton vObs x

/-- The shell is a proper abstraction: it identifies distinct
concrete inputs, so it is not the identity refinement. -/
theorem vecShell_proper :
    ∃ x y : Support × Support, y ≠ x ∧ y ∈ vecShell {x} := by
  refine ⟨({1}, {3}), ({1}, {4}), by decide, ?_⟩
  intro i
  cases i with
  | inp => exact ⟨({1}, {3}), rfl, by decide⟩
  | un => exact ⟨({1}, {3}), rfl, by decide⟩
  | int => exact ⟨({1}, {3}), rfl, by decide⟩

/-- The headline pair: the floor has no input-local majorant, and the
shell is still a proper abstraction. The inference from a missing
majorant to a concrete shell is refuted by witness. -/
theorem no_majorant_yet_shell_proper :
    (∀ F : ℕ × ℕ → ℕ, ∃ A B : Support,
      F (floor A, floor B) < floor (A ∪ B)) ∧
      ∃ x y : Support × Support, y ≠ x ∧ y ∈ vecShell {x} :=
  ⟨floor_no_majorant, vecShell_proper⟩

/-- The mixed-profile witness: input grades from one element, union
grade from another. -/
def dotsA : Support × Support := ({1}, {2})

/-- The union-grade donor for the mixed witness. -/
def dotsB : Support × Support := ({1, 3}, ∅)

/-- The mixed element itself. -/
def dotsMixed : Support × Support := ({1}, {3})

theorem dotsMixed_mem_vecShell :
    dotsMixed ∈ vecShell {dotsA, dotsB} := by
  intro i
  cases i with
  | inp => exact ⟨dotsA, Set.mem_insert _ _, by decide⟩
  | un => exact ⟨dotsB, Set.mem_insert_of_mem _ rfl, by decide⟩
  | int => exact ⟨dotsA, Set.mem_insert _ _, by decide⟩

theorem dotsMixed_not_mem_vecJoint :
    dotsMixed ∉ vecJoint {dotsA, dotsB} := by
  rintro ⟨x, hx, hall⟩
  rcases hx with rfl | hx
  · exact absurd (hall .un) (by decide)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact absurd (hall .inp) (by decide)

/-- The shell is strictly coarser than the joint closure: the shell
claim has content beyond single-witness profiles. -/
theorem vecJoint_lt_vecShell :
    ∃ X : Set (Support × Support), ∃ y,
      y ∈ vecShell X ∧ y ∉ vecJoint X :=
  ⟨{dotsA, dotsB}, dotsMixed, dotsMixed_mem_vecShell,
    dotsMixed_not_mem_vecJoint⟩

/-- The defect-repair witness: equal input grades, equal intersection
grades. -/
def dotsE : Support × Support := ({1, 3}, {2})

/-- Same input and intersection grades as `dotsE`, different union
floor. -/
def dotsF : Support × Support := ({1, 3}, {5})

/-- The scalar chapter's modular repair dies in the vector lane:
input grades plus the intersection grade do not determine the union
grade. -/
theorem vecDefectClosure_incomplete : ¬ ObsComplete unionGrade vecDefectClosure := by
  intro h
  have hf : unionGrade dotsF ∈ unionGrade '' vecDefectClosure {dotsE} :=
    ⟨dotsF, ⟨dotsE, rfl, by decide, by decide⟩, rfl⟩
  rw [h {dotsE}] at hf
  obtain ⟨x, hx, hg⟩ := hf
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact absurd hg (by decide)

/-- Tuple matches give coordinate matches: the shell refines the
scalar-marginal closure. -/
theorem vecShell_le_vecMarginals (X : Set (Support × Support)) :
    vecShell X ⊆ vecMarginals X := by
  rintro y hy ⟨s, b⟩
  cases s with
  | left =>
    obtain ⟨x, hx, h⟩ := hy .inp
    cases b with
    | true => exact ⟨x, hx, congrArg (fun q => q.1.1) h⟩
    | false => exact ⟨x, hx, congrArg (fun q => q.1.2) h⟩
  | right =>
    obtain ⟨x, hx, h⟩ := hy .inp
    cases b with
    | true => exact ⟨x, hx, congrArg (fun q => q.2.1) h⟩
    | false => exact ⟨x, hx, congrArg (fun q => q.2.2) h⟩
  | uni =>
    obtain ⟨x, hx, h⟩ := hy .un
    cases b with
    | true => exact ⟨x, hx, congrArg Prod.fst h⟩
    | false => exact ⟨x, hx, congrArg Prod.snd h⟩
  | intr =>
    obtain ⟨x, hx, h⟩ := hy .int
    cases b with
    | true => exact ⟨x, hx, congrArg Prod.fst h⟩
    | false => exact ⟨x, hx, congrArg Prod.snd h⟩

/-- The marginal-factorization witnesses: `dotsC` donates the union
grade coordinate `total = 2`, `dotsD` donates `floor = 1`. -/
def dotsC : Support × Support := ({1}, {2})

/-- The second marginal donor. -/
def dotsD : Support × Support := ({1, 3}, {5})

/-- The fresh mixed element for the marginal witness. -/
def dotsY : Support × Support := ({1}, {3})

theorem dotsY_mem_vecMarginals :
    dotsY ∈ vecMarginals {dotsC, dotsD} := by
  rintro ⟨s, b⟩
  cases s with
  | left =>
    cases b with
    | true => exact ⟨dotsC, Set.mem_insert _ _, by decide⟩
    | false => exact ⟨dotsC, Set.mem_insert _ _, by decide⟩
  | right =>
    cases b with
    | true => exact ⟨dotsC, Set.mem_insert _ _, by decide⟩
    | false => exact ⟨dotsC, Set.mem_insert _ _, by decide⟩
  | uni =>
    cases b with
    | true => exact ⟨dotsC, Set.mem_insert _ _, by decide⟩
    | false => exact ⟨dotsD, Set.mem_insert_of_mem _ rfl, by decide⟩
  | intr =>
    cases b with
    | true => exact ⟨dotsC, Set.mem_insert _ _, by decide⟩
    | false => exact ⟨dotsC, Set.mem_insert _ _, by decide⟩

/-- The shell does not factor through scalar marginals: matching
every coordinate independently is incomplete for union, so the
vector observables must be matched as tuples. The recoding
conjecture fails in the per-coordinate basis. -/
theorem vecMarginals_incomplete :
    ¬ ObsComplete unionGrade vecMarginals := by
  intro h
  have hy : unionGrade dotsY ∈ unionGrade '' vecMarginals {dotsC, dotsD} :=
    ⟨dotsY, dotsY_mem_vecMarginals, rfl⟩
  rw [h {dotsC, dotsD}] at hy
  obtain ⟨x, hx, hg⟩ := hy
  rcases hx with rfl | hx
  · exact absurd hg (by decide)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact absurd hg (by decide)

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.VectorShell.jointClosure_obsComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.jointClosure_obsComplete

/-- info: 'MinervaOrder.VectorShell.cartClosure_obsComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.cartClosure_obsComplete

/-- info: 'MinervaOrder.VectorShell.cartClosure_greatest' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.cartClosure_greatest

/-- info: 'MinervaOrder.VectorShell.vgrade_congr_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.vgrade_congr_excess

/-- info: 'MinervaOrder.VectorShell.mem_odds1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.mem_odds1

/-- info: 'MinervaOrder.VectorShell.mem_evens1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.mem_evens1

/-- info: 'MinervaOrder.VectorShell.odds1_union_evens1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.odds1_union_evens1

/-- info: 'MinervaOrder.VectorShell.floor_odds1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.floor_odds1

/-- info: 'MinervaOrder.VectorShell.floor_evens1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.floor_evens1

/-- info: 'MinervaOrder.VectorShell.floor_no_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.floor_no_majorant

/-- info: 'MinervaOrder.VectorShell.insert_floor_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.insert_floor_jump

/-- info: 'MinervaOrder.VectorShell.vecBaseClosure_incomplete_at_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.vecBaseClosure_incomplete_at_principal

/-- info: 'MinervaOrder.VectorShell.vecBase_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.vecBase_incomplete

/-- info: 'MinervaOrder.VectorShell.vecShell_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.vecShell_complete

/-- info: 'MinervaOrder.VectorShell.vecShell_le_vecBaseClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.vecShell_le_vecBaseClosure

/-- info: 'MinervaOrder.VectorShell.vecShell_greatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.vecShell_greatest

/-- info: 'MinervaOrder.VectorShell.vecShell_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.vecShell_singleton

/-- info: 'MinervaOrder.VectorShell.vecShell_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.vecShell_proper

/-- info: 'MinervaOrder.VectorShell.no_majorant_yet_shell_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.no_majorant_yet_shell_proper

/-- info: 'MinervaOrder.VectorShell.dotsMixed_mem_vecShell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.dotsMixed_mem_vecShell

/-- info: 'MinervaOrder.VectorShell.dotsMixed_not_mem_vecJoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.dotsMixed_not_mem_vecJoint

/-- info: 'MinervaOrder.VectorShell.vecJoint_lt_vecShell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.vecJoint_lt_vecShell

/-- info: 'MinervaOrder.VectorShell.vecDefectClosure_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.vecDefectClosure_incomplete

/-- info: 'MinervaOrder.VectorShell.vecShell_le_vecMarginals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.vecShell_le_vecMarginals

/-- info: 'MinervaOrder.VectorShell.dotsY_mem_vecMarginals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.dotsY_mem_vecMarginals

/-- info: 'MinervaOrder.VectorShell.vecMarginals_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VectorShell.vecMarginals_incomplete

end VectorShell

end MinervaOrder

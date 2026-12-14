import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Challenge: Helly presentations of abstract matroids

The first question is representation-independent: which local compatibility
checks suffice to extend a finite collection of elements to one basis?
"Non-linear" here means that no vector representation is assumed. This file
does not yet construct a matroid proved nonrepresentable over every field.

All ambient structures are Mathlib's actual structures. The definitions below
are challenge-local presentations and contracts. No new axiom or admitted proof
is used. Check from `proofs/` with
`lake env lean challenges/NonLinearHellyMatroids.lean`.
This file is outside the default library targets; promote reusable results to
the mathematical library when the intended consumer boundary is settled.

Reading order: basis completions, minimal obstructions, the independence complex,
then closure and representation questions. A Helly bound is a certificate-size
bound, not an algorithmic cost bound or a theorem about effect execution.
-/

namespace MinervaChallenge.NonLinearHellyMatroids

universe u v

variable {α : Type u} {S : Type v}

/-- One actual witness must satisfy every selected constraint. -/
def Joint (constraints : α → Set S) (requests : Finset α) : Prop :=
  ∃ state, ∀ request ∈ requests, state ∈ constraints request

/-- Includes empty and singleton subfamilies, including unsatisfiable singletons. -/
def HellyOn (ground : Set α) (constraints : α → Set S) (bound : ℕ) : Prop :=
  ∀ requests : Finset α, (requests : Set α) ⊆ ground →
    (∀ localRequests ⊆ requests, localRequests.card ≤ bound → Joint constraints localRequests) →
    Joint constraints requests

/-! ## 1. Bases as possible completions

The witness carries `IsBase`; it is not an arbitrary set with a caller-supplied
promise. Elements outside the matroid ground have empty constraints. `HellyOn`
restricts queries to the ground, so those elements cannot become spurious loops.
-/

abbrev Completion (M : Matroid α) := { basis : Set α // M.IsBase basis }

def basisConstraint (M : Matroid α) (element : α) : Set (Completion M) :=
  { basis | element ∈ basis.val }

theorem joint_basis_iff (M : Matroid α) (requests : Finset α) :
    Joint (basisConstraint M) requests ↔ M.Indep (requests : Set α) := by
  constructor
  · rintro ⟨basis, satisfies⟩
    exact basis.property.indep.subset (fun element present => satisfies element present)
  · intro independent
    obtain ⟨basis, isBase, contains⟩ := independent.exists_isBase_superset
    exact ⟨⟨basis, isBase⟩, fun element present => contains present⟩

/-! ## 2. Circuits as minimal empty intersections

For finite queries, only finite circuits are relevant, even if the ambient
matroid is infinite. A zero bound is permitted: it describes a family in which
every finite query is satisfiable. A loop requires a singleton obstruction.
-/

def FiniteCircuitBound (M : Matroid α) (bound : ℕ) : Prop :=
  ∀ circuit : Finset α, M.IsCircuit (circuit : Set α) → circuit.card ≤ bound

theorem basis_helly_iff_circuit_bound (M : Matroid α) (bound : ℕ) :
    HellyOn M.E (basisConstraint M) bound ↔ FiniteCircuitBound M bound := by
  classical
  constructor
  · intro helly circuit isCircuit
    by_contra tooLarge
    have whole := helly circuit isCircuit.subset_ground (fun part contained small => by
      apply (joint_basis_iff M part).mpr
      apply isCircuit.ssubset_indep
      have proper : part ⊂ circuit := Finset.ssubset_iff_subset_ne.mpr
        ⟨contained, by intro same; subst part; omega⟩
      exact_mod_cast proper)
    exact isCircuit.not_indep ((joint_basis_iff M circuit).mp whole)
  · intro bounded requests inGround localJoints
    apply (joint_basis_iff M requests).mpr
    by_contra dependent
    obtain ⟨circuit, contained, isCircuit⟩ :=
      (show M.Dep (requests : Set α) from ⟨dependent, inGround⟩).exists_isCircuit_subset
    have finite := requests.finite_toSet.subset contained
    have contained' : finite.toFinset ⊆ requests := by simpa using contained
    have small := bounded finite.toFinset (by simpa using isCircuit)
    have independent := (joint_basis_iff M finite.toFinset).mp
      (localJoints finite.toFinset contained' small)
    exact isCircuit.not_indep (by simpa using independent)

theorem basis_helly_of_rank_bound (M : Matroid α) (rank : ℕ)
    (bounded : M.eRank ≤ rank) : HellyOn M.E (basisConstraint M) (rank + 1) := by
  apply (basis_helly_iff_circuit_bound M (rank + 1)).mpr
  intro circuit isCircuit
  have bound := add_le_add ((M.eRk_le_eRank (circuit : Set α)).trans bounded)
    (show (1 : ℕ∞) ≤ 1 from le_rfl)
  rw [isCircuit.eRk_add_one_eq] at bound
  exact_mod_cast bound

theorem basis_helly_restrict (M : Matroid α) (region : Set α) (inGround : region ⊆ M.E)
    (bound : ℕ) (helly : HellyOn M.E (basisConstraint M) bound) :
    HellyOn (M.restrict region).E (basisConstraint (M.restrict region)) bound := by
  apply (basis_helly_iff_circuit_bound (M.restrict region) bound).mpr
  intro circuit isCircuit
  exact (basis_helly_iff_circuit_bound M bound).mp helly circuit
    ((Matroid.restrict_isCircuit_iff inGround).mp isCircuit).1

/-! ## 3. A simplicial presentation using Mathlib's actual complex

Mathlib's `PreAbstractSimplicialComplex` has nonempty faces and permits missing
singletons. That is the right carrier when a matroid has loops. Empty-query
satisfiability remains in `Joint`; it is not encoded as a face of this carrier.
An abstract complex is not a simplicial set, a Segal type, or an Rzk model.
-/

def intersectionComplex (constraints : α → Set S) : PreAbstractSimplicialComplex α where
  faces := { requests | requests.Nonempty ∧ Joint constraints requests }
  isRelLowerSet_faces := by
    rintro requests ⟨nonempty, state, satisfies⟩
    refine ⟨nonempty, ?_⟩
    intro part contained inhabited
    exact ⟨inhabited, state, fun element present => satisfies element (contained present)⟩

def independenceComplex (M : Matroid α) : PreAbstractSimplicialComplex α where
  faces := { requests | requests.Nonempty ∧ M.Indep (requests : Set α) }
  isRelLowerSet_faces := by
    rintro requests ⟨nonempty, independent⟩
    refine ⟨nonempty, ?_⟩
    intro part contained inhabited
    exact ⟨inhabited, independent.subset (by exact_mod_cast contained)⟩

theorem basis_complex_eq (M : Matroid α) :
    intersectionComplex (basisConstraint M) = independenceComplex M := by
  apply PreAbstractSimplicialComplex.ext
  ext requests
  exact and_congr_right (fun _ => joint_basis_iff M requests)

/-! ## 4. Closure, exchange, and dual obstructions

These are existing Mathlib theorems, not additional challenge axioms.
Closure detects whether inserting a fresh element creates dependence.
A fundamental circuit explains the obstruction relative to an independent set.
Its exchange alternatives are mathematical possibilities, not permission to
discard an already committed effect. Cocircuits describe the dual dependence
structure; their operational meaning needs a separate consumer interpretation.
-/

#check Matroid.Indep.insert_indep_iff
#check Matroid.Indep.fundCircuit_isCircuit
#check Matroid.Indep.mem_fundCircuit_iff
#check Matroid.IsCircuit.elimination
#check Matroid.subtypeClosure
#check Matroid.isFlat_iff_closure_eq
#check Matroid.IsCircuit.eRk_add_one_eq
#check Matroid.IsCocircuit
#check Matroid.restrict_indep_iff

/-! ## 5. Open decisions and experiments

* Sharpness. The rank-plus-one bound is proved above. Find examples where it
  is sharp and where it is loose; rank alone does not determine the largest
  circuit. The least bound must be distinguished from a convenient upper bound.
* Nonrepresentability. Choose a finite matroid with a checked construction and
  a faithful representation predicate before claiming a nonrepresentable example.
  A representation over one field, over some field, and over every field are
  different questions. None is a premise of the proved statements above.
* Restrictions. Ground restriction preserves the bound by the theorem above.
  Contraction conditions on selected elements and requires its own comparison;
  it is not arbitrary deletion of constraints or existential hiding of witnesses.
* General compatibility. Assignment conflicts need not satisfy circuit
  elimination. Keep their intersection complex distinct from a proposed matroid
  of resource selections. Prove an inclusion or correspondence, not an identity
  assumed from the word "independent".
* Topological Helly. Kalai--Meshulam's theorem uses an independence complex
  contained in a separate d-Leray complex. The Leray hypothesis concerns all
  induced subcomplexes. A Helly bound alone does not establish it. No homology,
  Leray predicate, or imported theorem is claimed by the declarations here.
* Execution. A basis witness is a possible completion, not an exact summary of
  all future choices. For a consumer, specify which observations a summary must
  preserve, produce bounded certificates, and prove the actual extracted Rust
  constructor and owner transitions realize them. Keep exhaustion, mathematical
  incompatibility, stale authority, and execution failure distinct.

The immediate experiment is a finite matroid with explicit circuits, a matching
Helly bound, and a counterexample to each smaller proposed bound. Follow with a
consumer interpretation of restriction and a separately specified representation question. No matroid
claim, effect confluence claim, or cache optimization follows for Alma yet.
-/

/-- info: 'MinervaChallenge.NonLinearHellyMatroids.joint_basis_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms joint_basis_iff

/-- info: 'MinervaChallenge.NonLinearHellyMatroids.basis_helly_iff_circuit_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms basis_helly_iff_circuit_bound

/-- info: 'MinervaChallenge.NonLinearHellyMatroids.basis_helly_of_rank_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms basis_helly_of_rank_bound

/-- info: 'MinervaChallenge.NonLinearHellyMatroids.basis_helly_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms basis_helly_restrict

/-- info: 'MinervaChallenge.NonLinearHellyMatroids.basis_complex_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms basis_complex_eq

end MinervaChallenge.NonLinearHellyMatroids

import Minerva.Experiments.FutureEvidence.FutureEvidenceSolvedProfile

/-!
# Candidate profiles generate one joint constraint system

Every class owns a canonical lower/upper slot pair. Normalization, observations,
and one negative clause per ordered distinct class pair are generated together.
Source bindings extend that same system.

Profile construction supplies admission metadata, not satisfiability. Native
realization still requires a solution; data bits and row masks remain explicit
candidate inputs. Bounds below count entries, not formula size or solver work.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile

open CallablePair

variable {static count inputs masks fresh : Nat}

def classRef (i : Fin count) : Ref (count + count) :=
  ⟨i.castAdd count, i.natAdd count⟩

def distinctPairs (count : Nat) : List (Fin count × Fin count) :=
  (List.finRange count).flatMap fun i =>
    ((List.finRange count).filter (fun j => decide (i < j))).map (fun j => (i, j))

theorem mem_distinctPairs (i j : Fin count) : (i, j) ∈ distinctPairs count ↔ i < j := by
  simp [distinctPairs]

theorem distinctPairs_complete (i j : Fin count) (before : i < j) :
    ∃ index : Fin (distinctPairs count).length, (distinctPairs count).get index = (i, j) := by
  exact List.mem_iff_get.mp ((mem_distinctPairs i j).mpr before)

theorem distinctPairs_ordered (index : Fin (distinctPairs count).length) :
    ((distinctPairs count).get index).1 < ((distinctPairs count).get index).2 := by
  apply (mem_distinctPairs _ _).mp
  exact List.get_mem _ _

theorem distinctPairs_length (count : Nat) : (distinctPairs count).length ≤ count * count := by
  unfold distinctPairs
  calc
    _ ≤ ((List.finRange count).map (fun _ => count)).sum := by
      rw [List.length_flatMap]
      apply List.sum_le_sum
      intro i member
      simp only [List.length_map]
      exact (List.length_filter_le _ _).trans_eq List.length_finRange
    _ = count * count := by simp

/-- Every declared class must be realized distinctly, including unused slots. -/
structure Candidate (count inputs masks : Nat) where
  tables : Fin count → Table
  data : Fin inputs → Bool
  rows : Fin masks → Finset (Fin count)

namespace Candidate

def system (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count))) :
    System static (count + count) (distinctPairs count).length where
  equations := (List.ofFn fun i : Fin count => (classRef i).normalization) ++ bindings
  negative index :=
    let pair := (distinctPairs count).get index
    (classRef pair.1).equalities (classRef pair.2)
  current := (List.finRange count).flatMap fun i => (classRef i).observations (candidate.tables i)

theorem normalization_mem (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count))) (i : Fin count) :
    (classRef i).normalization ∈ (candidate.system bindings).equations := by
  simp [system]

theorem binding_mem (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count))) (equation : Equation static (count + count))
    (member : equation ∈ bindings) : equation ∈ (candidate.system bindings).equations :=
  List.mem_append_right _ member

theorem observation_mem (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count))) (i : Fin count)
    (observation : Fin (count + count) × Bool)
    (member : observation ∈ (classRef i).observations (candidate.tables i)) :
    observation ∈ (candidate.system bindings).current := by
  simp only [system, List.mem_flatMap]
  exact ⟨i, List.mem_finRange i, member⟩

def profile (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count))) :
    Profile (candidate.system bindings) count inputs masks where
  callables i := ⟨classRef i, candidate.normalization_mem bindings i⟩
  tables := candidate.tables
  observations := candidate.observation_mem bindings
  separate i j before := by
    obtain ⟨index, pair⟩ := distinctPairs_complete i j before
    exact ⟨index, by simp only [system, pair]⟩
  data := candidate.data
  rows := candidate.rows

structure Realizes (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count)))
    (coefficients : Fin (count + count) → Formula static fresh) : Prop where
  normalized : ∀ i, (classRef i).normalization.Holds coefficients
  bindings : ∀ equation ∈ bindings, equation.Holds coefficients
  distinct : ∀ i j, i < j → ∃ equation ∈ (classRef i).equalities (classRef j), ¬ equation.Holds coefficients
  observed : ∀ i observation, observation ∈ (classRef i).observations (candidate.tables i) →
    (coefficients observation.1).eval (fun _ => false) (fun _ => false) = observation.2

theorem realizes_iff (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count)))
    (coefficients : Fin (count + count) → Formula static fresh) :
    (candidate.system bindings).Realizes coefficients ↔ candidate.Realizes bindings coefficients := by
  constructor
  · intro realized
    refine ⟨fun i => realized.equations _ (candidate.normalization_mem bindings i),
      fun equation member => realized.equations equation (candidate.binding_mem bindings equation member),
      ?_, fun i observation member => realized.current observation
        (candidate.observation_mem bindings i observation member)⟩
    intro i j before
    obtain ⟨index, pair⟩ := distinctPairs_complete i j before
    simpa only [system, pair] using realized.negative index
  · intro realized
    refine ⟨?_, ?_, ?_⟩
    · intro equation member
      rcases List.mem_append.mp member with normal | bound
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp normal
        exact realized.normalized i
      · exact realized.bindings equation bound
    · intro index
      exact realized.distinct _ _ (distinctPairs_ordered index)
    · intro observation member
      obtain ⟨i, _, observed⟩ := List.mem_flatMap.mp member
      exact realized.observed i observation observed

theorem equations_length (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count))) :
    (candidate.system bindings).equations.length = count + bindings.length := by
  simp [system]

theorem negative_length (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count))) (index : Fin (distinctPairs count).length) :
    ((candidate.system bindings).negative index).length = 2 := rfl

theorem current_length (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count))) :
    (candidate.system bindings).current.length ≤ count * 2 := by
  change ((List.finRange count).flatMap _).length ≤ _
  calc
    _ ≤ ((List.finRange count).map (fun _ => 2)).sum := by
      rw [List.length_flatMap]
      apply List.sum_le_sum
      intro i member
      cases candidate.tables i <;> simp [Ref.observations]
    _ = count * 2 := by simp

end Candidate
end MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.classRef' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.classRef

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.distinctPairs' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.distinctPairs

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.mem_distinctPairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.mem_distinctPairs

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.distinctPairs_complete' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.distinctPairs_complete

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.distinctPairs_ordered' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.distinctPairs_ordered

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.distinctPairs_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.distinctPairs_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.system' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.system

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.normalization_mem' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.normalization_mem

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.binding_mem' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.binding_mem

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.observation_mem' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.observation_mem

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.profile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.profile

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.realizes_iff' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.realizes_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.equations_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.equations_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.negative_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.negative_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.current_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.current_length

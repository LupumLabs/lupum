import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

/-!
The formal origins in a contraction fibre share one actual origin. A bound
obtained from separate maxima can lose the correlation between path counts.
-/

namespace Minerva.Experiments.FutureEvidence.ContractionGradePrecision

open scoped BigOperators

variable {Origin Path : Type*}

def jointBound (origins : Finset Origin) (paths : Finset Path) (count : Path → Origin → Nat) :
    Nat :=
  paths.sup fun path => ∑ origin ∈ origins, count path origin

def coordinateBound (origins : Finset Origin) (paths : Finset Path)
    (count : Path → Origin → Nat) : Nat :=
  ∑ origin ∈ origins, paths.sup fun path => count path origin

theorem jointBound_le_coordinateBound (origins : Finset Origin) (paths : Finset Path)
    (count : Path → Origin → Nat) :
    jointBound origins paths count ≤ coordinateBound origins paths count :=
  Finset.sup_le fun _path present =>
    Finset.sum_le_sum fun origin _ => Finset.le_sup (f := fun path => count path origin) present

/-- One feasible path must attain every maximum on the contracted fibre. -/
theorem jointBound_eq_coordinateBound_iff (origins : Finset Origin) (paths : Finset Path)
    (nonempty : paths.Nonempty) (count : Path → Origin → Nat) :
    jointBound origins paths count = coordinateBound origins paths count ↔
      ∃ path ∈ paths, ∀ origin ∈ origins,
        count path origin = paths.sup fun candidate => count candidate origin := by
  constructor
  · intro exactBound
    obtain ⟨path, present, maximal⟩ :=
      paths.exists_mem_eq_sup nonempty (fun path => ∑ origin ∈ origins, count path origin)
    refine ⟨path, present, fun origin inFibre => ?_⟩
    have bounded (candidate : Origin) :
        count path candidate ≤ paths.sup (fun branch => count branch candidate) :=
      Finset.le_sup (f := fun branch => count branch candidate) present
    apply (bounded origin).antisymm
    by_contra! below
    have strict := Finset.sum_lt_sum (fun candidate _ => bounded candidate)
      ⟨origin, inFibre, below⟩
    rw [jointBound, maximal] at exactBound
    exact (Nat.ne_of_lt strict) exactBound
  · rintro ⟨path, present, reaches⟩
    apply (jointBound_le_coordinateBound origins paths count).antisymm
    calc
      coordinateBound origins paths count = ∑ origin ∈ origins, count path origin :=
        Finset.sum_congr rfl fun origin inFibre => (reaches origin inFibre).symm
      _ ≤ jointBound origins paths count :=
        Finset.le_sup (f := fun branch => ∑ origin ∈ origins, count branch origin) present

private def exclusive (path origin : Bool) : Nat :=
  if path = origin then 1 else 0

private def coupled (path : Bool) (_origin : Bool) : Nat :=
  if path then 1 else 0

/-- Equal coordinate maxima permit different exact bounds after contraction. -/
theorem equal_marginals_different_contractions :
    (∀ origin : Bool,
      (Finset.univ : Finset Bool).sup (fun path => exclusive path origin) =
        (Finset.univ : Finset Bool).sup (fun path => coupled path origin)) ∧
      jointBound Finset.univ Finset.univ exclusive = 1 ∧
      jointBound Finset.univ Finset.univ coupled = 2 ∧
      coordinateBound Finset.univ Finset.univ exclusive = 2 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro origin
  cases origin <;> decide

end Minerva.Experiments.FutureEvidence.ContractionGradePrecision

/-- info: 'Minerva.Experiments.FutureEvidence.ContractionGradePrecision.jointBound_le_coordinateBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ContractionGradePrecision.jointBound_le_coordinateBound

/-- info: 'Minerva.Experiments.FutureEvidence.ContractionGradePrecision.jointBound_eq_coordinateBound_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ContractionGradePrecision.jointBound_eq_coordinateBound_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ContractionGradePrecision.equal_marginals_different_contractions' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ContractionGradePrecision.equal_marginals_different_contractions

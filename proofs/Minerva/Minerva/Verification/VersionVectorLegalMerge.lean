import Lupum.Order.LegalMerge
import Minerva.Verification.VersionVectorCapacity

/-!
# Reusable vote summaries over version vectors

The legality promise applies to raw panels. The observer sees only the
declared station reads. A successful fold alone cannot validate the promise.
-/

noncomputable section

namespace Minerva.Verification.VersionVectorLegalMerge

open Lupum.Order.LegalMerge Minerva.Verification.VersionVectorCapacity
open VersionVector
open scoped Classical

variable {V E C : Type} {X : V → Type} [Fintype V] [∀ v, Fintype (X v)]
variable (T : Table V E X) (label : Sigma X → Label) (keys : C → Key)
  (accepted : Finset (C → ℕ))

/-- The generated fold is constrained only on lists whose support is legal. -/
def Correct : Prop := ∀ events : List (Sigma X), T.Legal ↑events.toFinset →
  (Accepts label keys accepted events ↔ T.Accepts ↑events.toFinset)

private theorem summary_correct (h : Correct T label keys accepted)
    (P : Panel X) (legal : T.Legal P) :
    P.toFinset.sup (weights label keys) ∈ accepted ↔ T.Accepts P := by
  have result := h P.toFinset.toList (by simpa using legal)
  rw [accepts_iff] at result
  simpa using result

/-- Finite projections inherit the union law even for overlapping operands. -/
def merger (h : Correct T label keys accepted) : T.Merger where
  State := C → ℕ
  encode P := P.toFinset.sup (weights label keys)
  merge a b := a ⊔ b
  readout a := decide (a ∈ accepted)
  correct P legal := by
    simpa using summary_correct T label keys accepted h P legal
  combine P R _ := by simp [Set.toFinset_union, Finset.sup_union]

/-- Any legal decoder must pay for a whole revealing member on each test,
even if it can exploit arbitrary correlations among station values. -/
theorem ownership [∀ v, Nonempty (X v)] [Fintype E] [DecidableEq V]
    (h : Correct T label keys accepted) :
    ∃ a : E → V, (∀ e, a e ∈ T.roster e) ∧
      ∀ v, T.projectionSize v (Finset.univ.filter fun e => a e = v) ≤
        Nat.card (Set.range (fun x : X v => weights label keys ⟨v,x⟩)) := by
  apply (T.feasible_iff_assignment _).mp
  refine ⟨merger T label keys accepted h, fun v => ?_⟩
  have eq : (merger T label keys accepted h).singleton v =
      fun x => weights label keys ⟨v,x⟩ := by
    funext x
    simp [Table.Merger.singleton, merger]
  rw [eq]
  exact le_rfl

/-- A recovering decoder cannot undo absorption. A positive completion
must increase some station over every legal negative subpanel. -/
theorem completion_rises (h : Correct T label keys accepted)
    {P : Panel X} {r : Sigma X} (ok : T.Legal (insert r P))
    (lose : ¬ T.Accepts P) (win : T.Accepts (insert r P)) :
    ¬ weights label keys r ≤ P.toFinset.sup (weights label keys) := by
  intro absorbed
  have hit := (summary_correct T label keys accepted h _ ok).mpr win
  simp only [Set.toFinset_insert, Finset.sup_insert, sup_eq_right.mpr absorbed] at hit
  exact lose ((summary_correct T label keys accepted h P
    (ok.mono (Set.subset_insert r P))).mp hit)

end Minerva.Verification.VersionVectorLegalMerge

/-- info: 'Minerva.Verification.VersionVectorLegalMerge.Correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorLegalMerge.Correct

/-- info: 'Minerva.Verification.VersionVectorLegalMerge.merger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorLegalMerge.merger

/-- info: 'Minerva.Verification.VersionVectorLegalMerge.ownership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorLegalMerge.ownership

/-- info: 'Minerva.Verification.VersionVectorLegalMerge.completion_rises' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorLegalMerge.completion_rises

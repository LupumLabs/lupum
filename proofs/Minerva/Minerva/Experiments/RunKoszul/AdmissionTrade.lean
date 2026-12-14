import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Int.Basic

/-!
# Marginal trades in an additive admission table

A trade gives admitted and refused rows with matching coordinate
multiplicities. Any additive load has the same sum on the two lists,
even if individual rows have different loads.
-/

namespace Minerva.Experiments.RunKoszul.AdmissionTrade

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}

def Matches (admitted refused : List (X × Y × Z)) : Prop :=
  (admitted.map (·.1)).Perm (refused.map (·.1)) ∧
    (admitted.map (·.2.1)).Perm (refused.map (·.2.1)) ∧
    (admitted.map (·.2.2)).Perm (refused.map (·.2.2))

def ScalarAdmission (accepts : X × Y × Z → Prop) : Prop :=
  ∃ (x : X → Int) (y : Y → Int) (z : Z → Int) (cap : Int),
    ∀ p, accepts p ↔ x p.1 + y p.2.1 + z p.2.2 ≤ cap

private theorem sum_load (x : X → Int) (y : Y → Int) (z : Z → Int)
    (rows : List (X × Y × Z)) :
    (rows.map (fun p => x p.1 + y p.2.1 + z p.2.2)).sum =
      (rows.map (fun p => x p.1)).sum + (rows.map (fun p => y p.2.1)).sum +
        (rows.map (fun p => z p.2.2)).sum := by
  induction rows with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sums_separate (admitted refused : List Int) (cap : Int)
    (nonempty : admitted ≠ []) (sameLength : admitted.length = refused.length)
    (fits : ∀ a ∈ admitted, a ≤ cap) (exceeds : ∀ b ∈ refused, cap < b) :
    admitted.sum < refused.sum := by
  induction admitted generalizing refused with
  | nil => contradiction
  | cons a rest ih =>
    cases refused with
    | nil => simp at sameLength
    | cons b tail =>
      have aFits := fits a (by simp)
      have bExceeds := exceeds b (by simp)
      have heads : a < b := by omega
      simp only [List.sum_cons]
      by_cases last : rest = []
      · have tailEmpty : tail = [] := by simpa [last] using sameLength.symm
        simpa [last, tailEmpty] using heads
      · have later := ih tail last (by simpa using sameLength)
          (fun a member => fits a (List.mem_cons_of_mem _ member))
          (fun b member => exceeds b (List.mem_cons_of_mem _ member))
        omega

/-- A nonempty trade excludes every scalar additive admission model. -/
theorem excludes_scalar {accepts : X × Y × Z → Prop} {admitted refused : List (X × Y × Z)}
    (nonempty : admitted ≠ []) (matched : Matches admitted refused)
    (fits : ∀ p ∈ admitted, accepts p) (exceeds : ∀ p ∈ refused, ¬ accepts p) :
    ¬ ScalarAdmission accepts := by
  rintro ⟨x, y, z, cap, decides⟩
  let load := fun p : X × Y × Z => x p.1 + y p.2.1 + z p.2.2
  have sameLength : admitted.length = refused.length := by
    simpa using matched.1.length_eq
  have first := (matched.1.map x).sum_eq
  have second := (matched.2.1.map y).sum_eq
  have third := (matched.2.2.map z).sum_eq
  simp only [List.map_map, Function.comp_def] at first second third
  have equal : (admitted.map load).sum = (refused.map load).sum := by
    dsimp only [load]
    rw [sum_load, sum_load, first, second, third]
  have lt := sums_separate (admitted.map load) (refused.map load) cap
    (by simpa using nonempty) (by simpa using sameLength)
    (by
      intro l member
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp member
      exact (decides p).mp (fits p hp))
    (by
      intro l member
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp member
      have bound : ¬ load p ≤ cap := fun le => exceeds p hp ((decides p).mpr le)
      omega)
  omega

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

instance (admitted refused : List (X × Y × Z)) : Decidable (Matches admitted refused) := by
  unfold Matches
  infer_instance

def check (accepts : X × Y × Z → Prop) [DecidablePred accepts]
    (admitted refused : List (X × Y × Z)) : Bool :=
  decide (admitted ≠ [] ∧ Matches admitted refused) &&
    admitted.all (fun p => decide (accepts p)) && refused.all (fun p => decide (¬ accepts p))

theorem check_sound {accepts : X × Y × Z → Prop} [DecidablePred accepts]
    {admitted refused : List (X × Y × Z)} (checked : check accepts admitted refused = true) :
    ¬ ScalarAdmission accepts := by
  unfold check at checked
  obtain ⟨positive, refusedOk⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨shape, admittedOk⟩ := Bool.and_eq_true_iff.mp positive
  obtain ⟨nonempty, matched⟩ := of_decide_eq_true shape
  exact excludes_scalar nonempty matched
    (fun p member => of_decide_eq_true (List.all_eq_true.mp admittedOk p member))
    (fun p member => of_decide_eq_true (List.all_eq_true.mp refusedOk p member))

/--
info: 'Minerva.Experiments.RunKoszul.AdmissionTrade.excludes_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms excludes_scalar

/-- info: 'Minerva.Experiments.RunKoszul.AdmissionTrade.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_sound

end Minerva.Experiments.RunKoszul.AdmissionTrade

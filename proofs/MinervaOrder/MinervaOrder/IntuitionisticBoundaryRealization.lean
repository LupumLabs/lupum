import MinervaOrder.IntuitionisticElimination
import MinervaOrder.IntuitionisticBoundaryAssignments
import MinervaOrder.IntuitionisticInsertion

/-! Surviving pending profiles and persistent recorded edges suffice for insertion. -/

namespace MinervaOrder.Intuitionistic.Finite.BoundaryAssignment

variable {a n k s : ℕ} {F : Frame n}

theorem profile_matches (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (assignment : Assignment P code) (keys : Fin s → Signature.LocalType code) (w : Fin n) (t : Fin s)
    (same : profile P M code assignment w = (keys t).val) :
    Palette.Insertion.Matches (Palette.Insertion.known P M code (inputs P M code assignment))
      (Signature.palette code keys) w t := by
  constructor
  · intro atom
    exact congrFun (congrArg Prod.fst same) atom
  · intro node
    have values := congrFun (congrArg (Signature.values code) same) node
    rw [profile_values] at values
    exact values

theorem profile_persistent (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (assignment : Assignment P code) (w v : Fin n)
    (persistent : Signature.Includes code (profile P M code assignment w) (profile P M code assignment v)) :
    (Palette.Insertion.known P M code (inputs P M code assignment)).Includes w v := by
  obtain ⟨atoms, nodes⟩ := persistent
  refine ⟨atoms, ?_⟩
  intro node
  change rows P M code assignment node w = true → rows P M code assignment node v = true
  simpa only [profile_values] using nodes node

theorem compatible_palette (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (assignment : Assignment P code) (members : Set (Signature.LocalType code))
    (supported : Signature.Supported code members)
    (pending : ∀ w, (P.rows w).closed = false →
      ∃ localRules : Signature.Local code (profile P M code assignment w),
        (⟨profile P M code assignment w, localRules⟩ : Signature.LocalType code) ∈ members)
    (persistent : ∀ w v, P.system.step w () v →
      Signature.Includes code (profile P M code assignment w) (profile P M code assignment v)) :
    ∃ s ≤ 2 ^ (a + code.impCount), ∃ keys : Fin s → Signature.LocalType code,
      Function.Injective keys ∧ Set.range keys = members ∧ (Signature.palette code keys).Supported code ∧
      Palette.Insertion.Compatible P (Palette.Insertion.known P M code (inputs P M code assignment))
        (Signature.palette code keys) := by
  obtain ⟨s, bound, keys, distinct, covers, support⟩ := Signature.supported_finite_palette code members supported
  refine ⟨s, bound, keys, distinct, covers, support, ?_, ?_⟩
  · intro w openRow
    obtain ⟨localRules, member⟩ := pending w openRow
    rw [← covers] at member
    obtain ⟨t, same⟩ := member
    exact ⟨t, profile_matches P M code assignment keys w t (congrArg Subtype.val same).symm⟩
  · intro w v edge
    exact profile_persistent P M code assignment w v (persistent w v edge)

theorem supported_completion (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (assignment : Assignment P code) (members : Set (Signature.LocalType code))
    (supported : Signature.Supported code members)
    (pending : ∀ w, (P.rows w).closed = false →
      ∃ localRules : Signature.Local code (profile P M code assignment w),
        (⟨profile P M code assignment w, localRules⟩ : Signature.LocalType code) ∈ members)
    (persistent : ∀ w v, P.system.step w () v →
      Signature.Includes code (profile P M code assignment w) (profile P M code assignment v)) :
    ∃ C : Completion (P.exploration M), Finite C.World ∧
      ∀ i w, C.Forces w (code.formulas i) ↔ rows P M code assignment i w = true := by
  obtain ⟨s, _, keys, _, _, support, compatible⟩ :=
    compatible_palette P M code assignment members supported pending persistent
  exact Palette.Insertion.exists_completion P M code (inputs P M code assignment)
    (Signature.palette code keys) support compatible

theorem surviving_completion (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (assignment : Assignment P code)
    (pending : ∀ w, (P.rows w).closed = false →
      ∃ localRules : Signature.Local code (profile P M code assignment w),
        (⟨profile P M code assignment w, localRules⟩ : Signature.LocalType code) ∈
          Signature.Elimination.survivors code)
    (persistent : ∀ w v, P.system.step w () v →
      Signature.Includes code (profile P M code assignment w) (profile P M code assignment v)) :
    ∃ C : Completion (P.exploration M), Finite C.World ∧
      ∀ i w, C.Forces w (code.formulas i) ↔ rows P M code assignment i w = true :=
  supported_completion P M code assignment (Signature.Elimination.survivors code)
    (Signature.Elimination.survivors_supported code) pending persistent

end MinervaOrder.Intuitionistic.Finite.BoundaryAssignment

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.profile_matches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.profile_matches

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.profile_persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.profile_persistent

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.compatible_palette' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.compatible_palette

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.supported_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.supported_completion

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.surviving_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.surviving_completion

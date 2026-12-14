import Minerva.Verification.VavTelescopeSymbolicCost

/-! Controls for deleting operation boundaries, wrapping prefix sums, and selecting a route by cap. -/

namespace Minerva.Verification.VavTelescopeSymbolicCostExamples

open Minerva.Verification.VavTelescopeSymbolicCost

inductive Site where
  | introduce | duplicate | swap | direct | project | duplicateAgain
  deriving DecidableEq, Repr

inductive PayloadMap where
  | empty
  | one (entries : List Bool)
  | two (left right : List Bool)
  deriving DecidableEq, Repr

def pathA (v : List Bool) : List (Operation Site PayloadMap) :=
  [⟨.introduce, .one v, [0, v.length]⟩,
   ⟨.duplicate, .two v v, [0, v.length, v.length]⟩,
   ⟨.swap, .two v v, [0, v.length, v.length]⟩]

def pathB (v : List Bool) : List (Operation Site PayloadMap) :=
  [⟨.direct, .two v v, [0, v.length, v.length]⟩,
   ⟨.project, .one v, [0, v.length]⟩,
   ⟨.duplicateAgain, .two v v, [0, v.length, v.length]⟩]

/-- All positive-field boundaries and the anchor at zero, with operation metadata erased. -/
def numericalThresholds {Label Map : Type} (route : List (Operation Label Map)) : List Nat :=
  ((route.flatMap (·.charges)).filter (· != 0)).scanl (· + ·) 0

theorem same_numeric_thresholds_and_final_map (v : List Bool) :
    numericalThresholds (pathA v) = numericalThresholds (pathB v) ∧
    routeCost (pathA v) = 5 * v.length ∧ routeCost (pathB v) = 5 * v.length ∧
    finalMap (pathA v) .empty = .two v v ∧ finalMap (pathB v) .empty = .two v v := by
  constructor
  · by_cases empty : v.length = 0 <;> simp [pathA, pathB, numericalThresholds, empty]
  · simp [pathA, pathB, routeCost, finalMap]
    omega

/-- The entire second numerical cell has the same demand and forecast on both paths.
The paid operation, field ordinal, retained payload, and entry balance distinguish them. -/
theorem same_boundary_different_refusals (v : List Bool) (cap : Nat)
    (firstFits : v.length ≤ cap) (secondDoesNot : cap < 2 * v.length) :
    predict (pathA v) .empty cap =
      ⟨[⟨.introduce, .one v, v.length, cap - v.length⟩],
        .refused .duplicate 1 v.length (cap - v.length) (.one v) (cap - v.length)⟩ ∧
    predict (pathB v) .empty cap =
      ⟨[], .refused .direct 2 v.length (cap - v.length) .empty cap⟩ := by
  have fits : ¬cap < v.length := by omega
  have short : cap - v.length < v.length := by omega
  have debit : cap - (cap - v.length) = v.length := by omega
  simp [predict_eq_scan, scan, scanFields, pathA, pathB, fits, short, debit, Observation.prepend]

theorem zero_length_keeps_all_commits (cap : Nat) :
    predict (pathA []) .empty cap =
      ⟨[⟨.introduce, .one [], 0, cap⟩, ⟨.duplicate, .two [] [], 0, cap⟩,
        ⟨.swap, .two [] [], 0, cap⟩], .complete (.two [] []) cap⟩ ∧
    predict (pathB []) .empty cap =
      ⟨[⟨.direct, .two [] [], 0, cap⟩, ⟨.project, .one [], 0, cap⟩,
        ⟨.duplicateAgain, .two [] [], 0, cap⟩], .complete (.two [] []) cap⟩ := by
  simp [predict_eq_scan, scan, scanFields, pathA, pathB, Observation.prepend]

def freeThenCharge (n : Nat) : List (Operation Nat Nat) :=
  [⟨0, 1, []⟩, ⟨1, 2, [0, n]⟩]

def contracted (n : Nat) : List (Operation Nat Nat) := [⟨1, 2, [0, n]⟩]

/-- Even the full field-charge sequence and the refusing label and ordinal survive this
contraction. Deleting the empty operation loses its published map and commit. -/
theorem contracting_free_commit_changes_checkpoint (cap n : Nat) (short : cap < n) :
    (freeThenCharge n).flatMap (·.charges) = (contracted n).flatMap (·.charges) ∧
    predict (freeThenCharge n) 0 cap = ⟨[⟨0, 1, 0, cap⟩], .refused 1 1 n cap 1 cap⟩ ∧
    predict (contracted n) 0 cap = ⟨[], .refused 1 1 n cap 0 cap⟩ := by
  simp [predict_eq_scan, scan, scanFields, freeThenCharge, contracted, short, Observation.prepend]

/-- At the exact first two vector boundaries the second duplicate occurrence refuses.
Subtracting the prior debit again moves refusal to the first occurrence. -/
theorem double_debit_changes_field (v : List Bool) (positive : 0 < v.length) :
    let introduce : Operation Site PayloadMap := ⟨.introduce, .one v, [0, v.length]⟩
    let duplicate : Operation Site PayloadMap := ⟨.duplicate, .two v v, [0, v.length, v.length]⟩
    predict [introduce, duplicate] .empty (v.length + v.length) =
      ⟨[⟨.introduce, .one v, v.length, v.length⟩], .refused .duplicate 2 v.length 0 (.one v) v.length⟩ ∧
    predict [duplicate] (.one v) v.length = ⟨[], .refused .duplicate 2 v.length 0 (.one v) v.length⟩ ∧
    predict [duplicate] (.one v) (v.length - v.length) =
      ⟨[], .refused .duplicate 1 v.length 0 (.one v) 0⟩ := by
  have enough : ¬v.length + v.length < v.length := by omega
  simp [predict_eq_scan, scan, scanFields, Observation.prepend, positive, enough]

/-- For any positive word maximum, the last representable prefix fits. The next sum wraps
to zero in finite arithmetic while the unbounded predictor refuses its last unit field. -/
theorem wrapped_prefix_misses_refusal (maxValue : Nat) (positive : 0 < maxValue) :
    let full := Fin.last maxValue
    let unit : Fin (maxValue + 1) := ⟨1, by omega⟩
    (full + unit).val = 0 ∧ (full + unit).val ≤ full.val ∧
    predict ([⟨0, 1, [maxValue, 1]⟩] : List (Operation Nat Nat)) 0 maxValue =
      ⟨[], .refused 0 1 1 0 0 maxValue⟩ := by
  dsimp only
  have wraps : ((Fin.last maxValue) + (⟨1, by omega⟩ : Fin (maxValue + 1))).val = 0 := by
    change (maxValue + 1) % (maxValue + 1) = 0
    exact Nat.mod_self _
  simp [wraps, predict_eq_scan, scan, scanFields]

def balanceChoice (cap : Nat) : List (Operation Unit Nat) :=
  if cap = 0 then [] else [⟨(), 1, [2]⟩]

/-- Reading the cap to select the route gives completion at zero and two, with refusal at one.
No fixed-route completion threshold classifies even these three inputs. -/
theorem balance_choice_has_no_completion_ray :
    (predict (balanceChoice 0) 0 0).outcome = .complete 0 0 ∧
    (predict (balanceChoice 1) 0 1).outcome = .refused () 0 2 1 0 1 ∧
    (predict (balanceChoice 2) 0 2).outcome = .complete 1 0 ∧
    ¬∃ total : Nat, ∀ cap : Nat,
      (∃ m r, (predict (balanceChoice cap) 0 cap).outcome = .complete m r) ↔ total ≤ cap := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rintro ⟨total, classifies⟩
  have zero := (classifies 0).mp ⟨0, 0, rfl⟩
  obtain ⟨m, r, completes⟩ := (classifies 1).mpr (by omega)
  change (Outcome.refused () 0 2 1 0 1 : Outcome Unit Nat) = .complete m r at completes
  cases completes

end Minerva.Verification.VavTelescopeSymbolicCostExamples

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostExamples.same_numeric_thresholds_and_final_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostExamples.same_numeric_thresholds_and_final_map

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostExamples.same_boundary_different_refusals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostExamples.same_boundary_different_refusals

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostExamples.zero_length_keeps_all_commits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostExamples.zero_length_keeps_all_commits

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostExamples.contracting_free_commit_changes_checkpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostExamples.contracting_free_commit_changes_checkpoint

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostExamples.double_debit_changes_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostExamples.double_debit_changes_field

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostExamples.wrapped_prefix_misses_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostExamples.wrapped_prefix_misses_refusal

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostExamples.balance_choice_has_no_completion_ray' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostExamples.balance_choice_has_no_completion_ray

import Minerva.Experiments.RunKoszul.HelperCreditFront

/-! Joint prefix tests and fixed-slack interval controls. -/

namespace Minerva.Experiments.RunKoszul.HelperCreditFront.Examples

private def diagonal (xs : List Int) : List Charge := xs.map (fun x => (x, x))

private def reverseSigned (helper : List Charge) : List Charge :=
  helper.reverse.map fun (x, y) => (-x, -y)

private def fullPeakLow : List Charge := diagonal [-1, 1, -1, 1]
private def fullPeakHigh : List Charge := diagonal [-1, 3, -3, 1]

private def diagonalFront : List Point := [⟨(0, 0), (-1, -1)⟩]

/-- The same forward and reverse coverage can coexist with different admission peaks. -/
theorem full_peak_cannot_be_omitted :
    Coverage (profile fullPeakLow) diagonalFront ∧ Coverage (profile fullPeakHigh) diagonalFront ∧
      Coverage (profile (reverseSigned fullPeakLow)) diagonalFront ∧
      Coverage (profile (reverseSigned fullPeakHigh)) diagonalFront ∧
      (finish fullPeakLow).load = (finish fullPeakHigh).load ∧
      atMost (finish fullPeakLow).peak (1, 1) ∧ ¬ atMost (finish fullPeakHigh).peak (1, 1) := by
  refine ⟨(checkCoverage_iff _ _).mp (by decide), (checkCoverage_iff _ _).mp (by decide),
    (checkCoverage_iff _ _).mp (by decide), (checkCoverage_iff _ _).mp (by decide), rfl, by decide, by decide⟩

private def incomparableLoads : List Charge := [(-2, 0), (2, -2), (0, 2)]

/-- Separate prefix indices satisfy separate coordinates. The joint query fails. -/
theorem two_coordinates_need_same_index :
    checkIndex incomparableLoads 1 (0, 0) (-1, 0) = true ∧
      checkIndex incomparableLoads 2 (0, 0) (0, -1) = true ∧
      ¬ Witness incomparableLoads (0, 0) (-1, -1) := by
  refine ⟨rfl, rfl, fun witness => ?_⟩
  have checked := (checkWitness_iff _ _ _).mpr witness
  contradiction

private def suffixHelper : List Charge := [(1, 0), (-2, 0), (1, 0)]

/-- Raising only the activation threshold changes whether the useful load is accessible. -/
theorem suffix_activation_changes_credit :
    checkIndex suffixHelper 2 (1, 0) (-1, 0) = true ∧
      ¬ Witness suffixHelper (0, 0) (-1, 0) := by
  refine ⟨rfl, fun witness => ?_⟩
  have checked := (checkWitness_iff _ _ _).mpr witness
  contradiction

private def firstOrder : List Charge := [(-2, 0), (1, -1), (1, -1), (0, 2)]
private def secondOrder : List Charge := [(-2, 0), (2, -2), (-1, 1), (1, 1)]

private def cornerFront : List Point := [⟨(0, 0), (-2, 0)⟩, ⟨(0, 0), (-1, -1)⟩, ⟨(0, 0), (0, -2)⟩]

private def intervalFits (helper : List Charge) (first last : Nat) (slack : Charge) : Bool :=
  (((profile helper).drop first).take (last + 1 - first)).all fun point => decide (atMost point.load slack)

/-- Both fronts and end records agree. The named interior intervals have different peak tests. -/
theorem equal_fronts_do_not_decide_interior :
    Coverage (profile firstOrder) cornerFront ∧ Coverage (profile secondOrder) cornerFront ∧
      Coverage (profile (reverseSigned firstOrder)) cornerFront ∧
      Coverage (profile (reverseSigned secondOrder)) cornerFront ∧
      finish firstOrder = finish secondOrder ∧
      (profile firstOrder)[1]?.map Point.load = some (-2, 0) ∧
      (profile firstOrder)[2]?.map Point.load = some (-1, -1) ∧
      (profile secondOrder)[1]?.map Point.load = some (-2, 0) ∧
      (profile secondOrder)[3]?.map Point.load = some (-1, -1) ∧
      intervalFits firstOrder 1 2 (-1, 0) = true ∧ intervalFits secondOrder 1 3 (-1, 0) = false := by
  exact ⟨(checkCoverage_iff _ _).mp (by decide), (checkCoverage_iff _ _).mp (by decide),
    (checkCoverage_iff _ _).mp (by decide), (checkCoverage_iff _ _).mp (by decide),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
info: 'Minerva.Experiments.RunKoszul.HelperCreditFront.Examples.full_peak_cannot_be_omitted' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms full_peak_cannot_be_omitted

/--
info: 'Minerva.Experiments.RunKoszul.HelperCreditFront.Examples.two_coordinates_need_same_index' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_coordinates_need_same_index

/--
info: 'Minerva.Experiments.RunKoszul.HelperCreditFront.Examples.suffix_activation_changes_credit' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms suffix_activation_changes_credit

/--
info: 'Minerva.Experiments.RunKoszul.HelperCreditFront.Examples.equal_fronts_do_not_decide_interior' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms equal_fronts_do_not_decide_interior

end Minerva.Experiments.RunKoszul.HelperCreditFront.Examples

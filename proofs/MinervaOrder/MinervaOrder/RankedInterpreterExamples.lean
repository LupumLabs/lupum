import MinervaOrder.RankedInterpreter

/-! Executable regressions for the flat checker and its pre-state evaluator. -/

namespace MinervaOrder.RankedChecked.Examples

open MinervaOrder.RankedForest

private def limits : Limits := ⟨3, 20, 20, 4⟩

/-- The gate can close between the driver's initial and terminal values. -/
def repair (height : ℕ) : Syntax 2 where
  numeric := [.constant 1, .constant height, .coordinate 1, .constant 0,
    .coordinate 1, .constant height]
  guards := [.eq 2 3, .eq 4 5, .or 0 1, .constant false]
  rows := ![⟨1, 1, 0, 2, 0, 1⟩, ⟨height, 0, 1, 3, 1, 0⟩]
  blockers := [1]

/-- The frozen input changes the least endpoint without changing the gate. -/
def imported : Syntax 3 where
  numeric := [.coordinate 2, .constant 3, .constant 0, .coordinate 1,
    .constant 0, .coordinate 1, .constant 3]
  guards := [.eq 3 4, .eq 5 6, .or 0 1, .constant false, .constant false]
  rows := ![⟨2, 1, 0, 2, 0, 1⟩, ⟨3, 0, 1, 3, 1, 0⟩, ⟨2, 0, 2, 4, 1, 0⟩]
  blockers := [1]

def repairChecked : Checked (repair 3) := (check (repair 3) limits).get (by decide)
def importedChecked : Checked imported := (check imported limits).get (by decide)

private def execute {n : ℕ} (raw : Syntax n) : List (Fin n) → raw.State → Option raw.State
  | [], s => some s
  | i :: word, s => do execute raw word (← select raw i s)

private def repairSeed : (repair 3).State := ⟨![0, 0], by decide⟩
private def repairEndpoint : (repair 3).State := ⟨![1, 3], by decide⟩
private def importedSeed : imported.State := ⟨![0, 0, 2], by decide⟩
private def importedEndpoint : imported.State := ⟨![2, 3, 2], by decide⟩

theorem repaired_disabling :
    execute (repair 3) [1, 0] repairSeed = some ⟨![0, 1], by decide⟩ ∧
    execute (repair 3) [1, 0, 1, 1, 0] repairSeed = some repairEndpoint ∧
    completion (repair 3) repairEndpoint = some true := by decide

theorem nonconstant_endpoint :
    execute imported [1, 0, 1, 1, 0, 0] importedSeed = some importedEndpoint ∧
    completion imported importedEndpoint = some true ∧
    completion imported importedSeed = some false := by decide

private def cyclic : Syntax 2 where
  numeric := [.coordinate 1, .coordinate 0]
  guards := [.constant false, .constant false]
  rows := ![⟨2, 0, 0, 0, 0, 0⟩, ⟨2, 0, 1, 1, 0, 0⟩]
  blockers := []

/-- Expression edges are acyclic even when the two coordinate demands read each other. -/
theorem cyclic_coordinates_accepted : (check cyclic limits).isSome = true := by decide

/-- Every numeric and guard constructor is evaluated in its actual table order. -/
theorem all_operators :
    scan (Numeric.eval (fun _ : Fin 0 => 0))
      [.constant 7, .constant 4, .min 0 1, .constant 9, .max 2 3,
       .constant (2 ^ 64 - 1), .satAdd 4 5 (2 ^ 64 - 1)] [] =
      some [7, 4, 4, 9, 9, 2 ^ 64 - 1, 2 ^ 64 - 1] ∧
    scan (Boolean.eval [4, 9])
      [.le 0 1, .eq 0 1, .not 1, .and 0 2, .constant false, .or 3 4] [] =
      some [true, false, true, true, false, true] := by decide

private def badRank : Syntax 2 :=
  { repair 3 with rows := ![⟨1, 0, 0, 2, 0, 1⟩, ⟨3, 0, 1, 3, 1, 0⟩] }
private def badRange : Syntax 2 :=
  { repair 3 with rows := ![⟨1, 1, 0, 2, 0, 1⟩, ⟨3, 0, 1, 3, 0, 0⟩] }
private def shared : Syntax 1 :=
  { numeric := [.constant 1, .min 0 0], guards := [.constant false],
    rows := fun _ => ⟨1, 0, 1, 0, 0, 0⟩, blockers := [] }
private def unused : Syntax 1 :=
  { shared with numeric := [.constant 1, .constant 1] }

private def forwardNumeric : Syntax 1 where
  numeric := [.constant 1, .min 0 1, .constant 0]
  guards := [.constant false]
  rows := fun _ => ⟨1, 0, 2, 0, 0, 0⟩
  blockers := []
private def forwardGuard : Syntax 1 where
  numeric := [.constant 0]
  guards := [.not 0, .constant false]
  rows := fun _ => ⟨1, 0, 0, 1, 0, 0⟩
  blockers := []
private def missingDemand : Syntax 1 where
  numeric := []
  guards := [.constant false]
  rows := fun _ => ⟨1, 0, 0, 0, 0, 0⟩
  blockers := []
private def missingGuard : Syntax 1 :=
  { missingDemand with numeric := [.constant 0], guards := [] }
private def badComparison : Syntax 1 :=
  { missingGuard with guards := [.le 1 2] }

theorem structural_refusals :
    (check badRank limits).isNone ∧ (check badRange limits).isNone ∧
    (check shared limits).isNone ∧ (check unused limits).isNone ∧
    (check forwardNumeric limits).isNone ∧ (check forwardGuard limits).isNone ∧
    (check missingDemand limits).isNone ∧ (check missingGuard limits).isNone ∧
    (check badComparison limits).isNone ∧
    (check { repair 3 with blockers := [1, 1] } limits).isNone ∧
    (check { repair 3 with blockers := [2] } limits).isNone ∧
    (check (repair (2 ^ 64)) limits).isNone ∧
    (check (repair 3) { limits with numeric := 5 }).isNone ∧
    (scan (Numeric.decode 2) [.coordinate 2] []).isNone ∧
    (scan (Numeric.decode 2) [.min 0 1, .constant 0] []).isNone ∧
    (scan (Boolean.decode ([] : List (MinervaOrder.EnvelopeExpr.Expr (Fin 2))))
      [.eq 0 0] []).isNone ∧
    (scan (Boolean.decode ([] : List (MinervaOrder.EnvelopeExpr.Expr (Fin 2))))
      [.not 0] []).isNone := by decide

private def empty : Syntax 0 := ⟨[], [], Fin.elim0, []⟩
private def zeroHeight : Syntax 1 where
  numeric := [.constant (2 ^ 64 - 1)]
  guards := [.constant false]
  rows := fun _ => ⟨0, 0, 0, 0, 0, 0⟩
  blockers := []

theorem empty_and_zero_height :
    (check empty ⟨0, 0, 0, 0⟩).isSome ∧ (check zeroHeight limits).isSome ∧
    completion zeroHeight ⟨fun _ => 0, by decide⟩ = some true := by decide

end MinervaOrder.RankedChecked.Examples

/-- info: 'MinervaOrder.RankedChecked.Examples.repaired_disabling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedChecked.Examples.repaired_disabling

/-- info: 'MinervaOrder.RankedChecked.Examples.nonconstant_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedChecked.Examples.nonconstant_endpoint

/-- info: 'MinervaOrder.RankedChecked.Examples.cyclic_coordinates_accepted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.RankedChecked.Examples.cyclic_coordinates_accepted

/-- info: 'MinervaOrder.RankedChecked.Examples.all_operators' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.RankedChecked.Examples.all_operators

/-- info: 'MinervaOrder.RankedChecked.Examples.structural_refusals' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.RankedChecked.Examples.structural_refusals

/-- info: 'MinervaOrder.RankedChecked.Examples.empty_and_zero_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedChecked.Examples.empty_and_zero_height

import Minerva.Verification.Intuit.SymbolicForcing.Rows

/-! Actual-loop controls cover charging, empty atoms, stored rows and finite overflow. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.LoopExamples

open Aeneas Aeneas.Std Result intuit

private def weights : Slice Std.Usize := ⟨[1#usize, 3#usize, 7#usize], by simp; scalar_tac⟩

private theorem three_inside : 3 < Usize.numBits := by
  rw [Usize.numBits_eq]
  have width := System.Platform.numBits_eq
  omega

theorem charged_nonuniform_weight :
    ∃ value remaining, symbolic.arithmetic.weight weights 5#usize ⟨3#usize⟩ = ok (.Ok (value, remaining)) ∧
      value.val = 8 ∧ remaining.remaining.val = 0 := by
  have exactSum : Phase.weightPrefix weights 5#usize weights.val.length = 8 := by decide
  obtain ⟨result, run, outcome⟩ := Phase.weight weights 5#usize ⟨3#usize⟩
    (by simpa [weights] using three_inside) (by rw [exactSum]; scalar_tac)
  cases result with
  | Err refusal =>
    have short := outcome.2
    simp [weights] at short
  | Ok pair =>
    refine ⟨pair.1, pair.2, run, outcome.1.trans exactSum, ?_⟩
    have account := outcome.2
    simp [weights] at account
    omega

theorem charged_clear_mask_refuses_short_work :
    symbolic.arithmetic.weight weights 0#usize ⟨2#usize⟩ = ok (.Err Intuit.workRefusal) := by
  obtain ⟨result, run, outcome⟩ := Phase.weight weights 0#usize ⟨2#usize⟩
    (by simpa [weights] using three_inside)
    (le_trans (Phase.weightPrefix_le_sum _ _) (by simp [weights]; scalar_tac))
  cases result with
  | Err refusal => rw [outcome.1] at run; exact run
  | Ok pair =>
    have account := outcome.2
    simp [weights] at account

private def singletonNodes : Slice formula.Node := ⟨[.Top], by simp; scalar_tac⟩
private def emptyWeights : Slice Std.Usize := ⟨[], by simp⟩
private def unitDemands : Slice Std.Usize := ⟨[1#usize], by simp; scalar_tac⟩

private def unitLayout : symbolic.check.Layout where
  formula := ⟨0#usize, singletonNodes⟩
  weights := emptyWeights
  demands := unitDemands
  phase := ⟨0#usize, 1#usize⟩
  modulus := 1#usize
  delta := 1#usize
  masks := 1#usize
  cells := 1#usize

private theorem unitPrepared : Representation.Prepared unitLayout := by
  constructor
  · intro node
    simp [unitLayout, singletonNodes, Intuit.Formula.NodeValid]
  all_goals simp [unitLayout, singletonNodes, emptyWeights, unitDemands, Representation.demandValues]

private def unitCandidate : symbolic.SymbolicCandidate where
  phase := unitLayout.phase
  minima := ⟨[0#usize], by simp; scalar_tac⟩
  parents := ⟨[none], by simp; scalar_tac⟩
  cutoffs := ⟨[.Infinity], by simp; scalar_tac⟩

private theorem unitTables : Representation.Tables unitLayout unitCandidate := by
  constructor <;> rfl

theorem empty_atoms_phase_success :
    ∃ remaining, symbolic.check.phase unitLayout ⟨1#usize⟩ = ok (.Ok remaining) ∧ remaining.remaining.val = 0 := by
  obtain ⟨result, run, outcome⟩ := Phase.phase unitPrepared ⟨1#usize⟩
  cases result with
  | Ok remaining =>
    refine ⟨remaining, run, ?_⟩
    have account := outcome.2
    simp [unitLayout, emptyWeights] at account
    omega
  | Err failure =>
    exfalso
    rcases outcome with interval | ⟨_, _, maskFault⟩
    · simp [unitLayout] at interval
    · obtain ⟨mask, inside, _, _, fault⟩ := maskFault
      have zero : mask.val = 0 := by simp [unitLayout] at inside; omega
      rcases fault with work | ⟨lower, upper, _, lowerValue, upperValue, different, _⟩
      · simp [unitLayout, emptyWeights, zero] at work
      · simp [unitLayout, emptyWeights, Phase.weightPrefix, zero] at lowerValue upperValue
        exact different (UScalar.eq_of_val_eq (by omega))

theorem empty_atoms_rows_success :
    ∃ remaining, symbolic.rows.check unitLayout unitCandidate ⟨3#usize⟩ = ok (.Ok remaining) ∧
      remaining.remaining.val = 0 := by
  have good : ∀ node, node < unitLayout.formula.nodes.val.length → Rows.NodeGood unitLayout unitCandidate node := by
    intro node inside mask maskBound residue residueBound
    have nodeZero : node = 0 := by simp [unitLayout, singletonNodes] at inside; omega
    have maskZero : mask.val = 0 := by simp [unitLayout] at maskBound; omega
    have residueZero : residue = 0 := by simp [unitLayout] at residueBound; omega
    simp [Rows.CellGood, Rows.equationSafe, Rows.equationValue, unitLayout,
      singletonNodes, unitCandidate, Representation.cutoff, nodeZero, maskZero, residueZero, Arithmetic.decodeCutoff]
  have work : Rows.workPrefix (Rows.nodeWork unitLayout) unitLayout.formula.nodes.val.length = 3 := by
    decide
  obtain ⟨remaining, run⟩ := (Rows.check_success_iff unitPrepared unitTables ⟨3#usize⟩).mpr ⟨good, by rw [work]; decide⟩
  obtain ⟨result, checkRun, outcome⟩ := Rows.check unitPrepared unitTables ⟨3#usize⟩
  have same : result = .Ok remaining := Result.ok.inj (checkRun.symm.trans run)
  subst result
  refine ⟨remaining, run, ?_⟩
  have account := outcome.2
  rw [work] at account
  have three : (3#usize).val = 3 := by scalar_tac
  dsimp at account
  rw [three] at account
  omega

theorem empty_atoms_payload_success :
    ∃ remaining, symbolic.rows.payloads unitLayout unitCandidate.cutoffs ⟨1#usize⟩ = ok (.Ok remaining) := by
  apply (Rows.payloads_success_iff unitPrepared unitTables ⟨1#usize⟩).mpr
  constructor
  · intro position inside
    have zero : position = 0 := by simp [unitLayout] at inside; omega
    simp [Rows.PayloadValid, unitCandidate, zero]
  · decide

private def twoNodes : Slice formula.Node := ⟨[.Top, .Bottom], by simp; scalar_tac⟩
private def twoDemands : Slice Std.Usize := ⟨[2#usize, 3#usize], by simp; scalar_tac⟩

private def overflowLayout : symbolic.check.Layout :=
  { unitLayout with formula := ⟨0#usize, twoNodes⟩, demands := twoDemands, delta := 2#usize, cells := 4#usize }

private theorem overflowPrepared : Representation.Prepared overflowLayout := by
  constructor
  · intro node
    have bound : node.val < 2 := node.isLt
    have choices : node.val = 0 ∨ node.val = 1 := by omega
    rcases choices with zero | one <;>
      simp [overflowLayout, unitLayout, twoNodes, Intuit.Formula.NodeValid, *]
  all_goals simp [overflowLayout, unitLayout, twoNodes, emptyWeights, twoDemands, Representation.demandValues]
  all_goals decide

private def overflowCandidate : symbolic.SymbolicCandidate where
  phase := overflowLayout.phase
  minima := ⟨[0#usize, core.num.Usize.MAX], by simp; scalar_tac⟩
  parents := ⟨[none, none], by simp; scalar_tac⟩
  cutoffs := ⟨[.Infinity, .Infinity, .Finite 0#usize, .Finite 1#usize], by simp; scalar_tac⟩

private theorem overflowTables : Representation.Tables overflowLayout overflowCandidate := by
  constructor <;> rfl

theorem nonwinning_neutral_candidate_overflow :
    symbolic.rows.neutral_predecessor overflowLayout overflowCandidate (0#usize, 1#usize) 0#usize 0#usize
      ⟨2#usize⟩ = ok (.Err .Overflow) ∧
    Predecessors.neutralPrefix overflowLayout overflowCandidate 0 1 0 0 1 = 0 := by
  have firstMinimum : Predecessors.neutralPrefix overflowLayout overflowCandidate 0 1 0 0 1 = 0 := by
    simp [Predecessors.neutralPrefix, Predecessors.neutralCandidate, Predecessors.seedLift, Predecessors.shifted,
      overflowLayout, unitLayout, overflowCandidate, Representation.cutoff, Arithmetic.decodeCutoff, WithTop.recTopCoe]
  have laterOverflow : ¬ Predecessors.Fits (Predecessors.neutralCandidate overflowLayout overflowCandidate 0 1 0 0 1) := by
    have candidateValue : Predecessors.neutralCandidate overflowLayout overflowCandidate 0 1 0 0 1 =
        ((1 + core.num.Usize.MAX.val : Nat) : WithTop Nat) := by
      simp [Predecessors.neutralCandidate, overflowLayout, unitLayout, overflowCandidate,
        Representation.cutoff, Arithmetic.decodeCutoff, Predecessors.seedLift, Predecessors.shifted,
        WithTop.recTopCoe]
    rw [candidateValue]
    change ¬ 1 + core.num.Usize.MAX.val ≤ Usize.max
    scalar_tac
  constructor
  · obtain ⟨result, run, outcome⟩ := Predecessors.neutral overflowPrepared overflowTables 0#usize 1#usize 0#usize 0#usize
      ⟨2#usize⟩ (by decide) (by decide) (by decide) (by decide)
    cases result with
    | Ok pair =>
      have fits := outcome.2.1 1 (by decide)
      exact False.elim (laterOverflow fits)
    | Err refusal =>
      obtain ⟨seed, inside, _, fault⟩ := outcome
      rcases fault with work | ⟨overflow, _, _⟩
      · have count : overflowLayout.delta.val = 2 := rfl
        have two : (2#usize).val = 2 := by scalar_tac
        dsimp at work
        rw [two] at work
        omega
      · rw [overflow] at run
        exact run
  · exact firstMinimum

private def unusedNodes : Slice formula.Node := ⟨[.Top, .Bottom, .Top], by simp; scalar_tac⟩
private def unusedLayout : symbolic.check.Layout :=
  { unitLayout with formula := ⟨0#usize, unusedNodes⟩, cells := 3#usize }

private theorem unusedPrepared : Representation.Prepared unusedLayout := by
  constructor
  · intro node
    have bound : node.val < 3 := node.isLt
    have choices : node.val = 0 ∨ node.val = 1 ∨ node.val = 2 := by omega
    rcases choices with zero | one | two <;>
      simp [unusedLayout, unitLayout, unusedNodes, Intuit.Formula.NodeValid, *]
  all_goals simp [unusedLayout, unitLayout, unusedNodes, emptyWeights, unitDemands, Representation.demandValues]

private def unusedCandidate : symbolic.SymbolicCandidate :=
  { unitCandidate with cutoffs := ⟨[.Infinity, .Infinity, .Infinity], by simp; scalar_tac⟩ }

private theorem unusedTables : Representation.Tables unusedLayout unusedCandidate := by
  constructor <;> rfl

theorem unused_stored_node_prevents_success :
    Rows.NodeGood unusedLayout unusedCandidate 2 ∧
      ∃ failure, symbolic.rows.check unusedLayout unusedCandidate ⟨9#usize⟩ = ok (.Err failure) := by
  constructor
  · intro mask maskBound residue residueBound
    have maskZero : mask.val = 0 := by
      have bound : mask.val < 1 := maskBound
      omega
    have residueZero : residue = 0 := by
      have bound : residue < 1 := residueBound
      omega
    simp [Rows.CellGood, Rows.equationValue, Rows.equationSafe, unusedLayout, unitLayout, unusedNodes,
      unusedCandidate, unitCandidate, Representation.cutoff, maskZero, residueZero, Arithmetic.decodeCutoff]
  · obtain ⟨result, run, outcome⟩ := Rows.check unusedPrepared unusedTables ⟨9#usize⟩
    cases result with
    | Err failure => exact ⟨failure, run⟩
    | Ok remaining =>
      have checked := outcome.1 1 (by decide) 0#usize (by decide) 0 (by decide)
      simp [Rows.CellGood, Rows.equationValue, unusedLayout, unitLayout, unusedNodes,
        unusedCandidate, unitCandidate, Representation.cutoff, Arithmetic.decodeCutoff] at checked

private def sharedNodes : Slice formula.Node :=
  ⟨[.Bottom, .Top, .Imp 0#usize 1#usize, .And 1#usize 1#usize], by simp; scalar_tac⟩
private def singletonWeights : Slice Std.Usize := ⟨[1#usize], by simp; scalar_tac⟩
private def sharedLayout : symbolic.check.Layout :=
  { unitLayout with formula := ⟨1#usize, sharedNodes⟩, weights := singletonWeights, masks := 2#usize, cells := 8#usize }

private theorem sharedPrepared : Representation.Prepared sharedLayout := by
  constructor
  · intro node
    have bound : node.val < 4 := node.isLt
    have choices : node.val = 0 ∨ node.val = 1 ∨ node.val = 2 ∨ node.val = 3 := by omega
    rcases choices with zero | one | two | three <;>
      simp [sharedLayout, unitLayout, sharedNodes, Intuit.Formula.NodeValid, *]
  all_goals simp [sharedLayout, unitLayout, sharedNodes, singletonWeights, unitDemands, Representation.demandValues]
  all_goals scalar_tac

private def sharedCandidate : symbolic.SymbolicCandidate :=
  { unitCandidate with cutoffs :=
      ⟨[.Finite 0#usize, .Finite 0#usize, .Infinity, .Infinity, .Infinity, .Infinity, .Infinity, .Infinity],
        by simp; scalar_tac⟩ }

private theorem sharedTables : Representation.Tables sharedLayout sharedCandidate := by
  constructor <;> rfl

theorem shared_unused_implication_success :
    ∃ remaining, symbolic.rows.check sharedLayout sharedCandidate ⟨32#usize⟩ = ok (.Ok remaining) ∧
      remaining.remaining.val = 0 := by
  have good : ∀ node, node < sharedLayout.formula.nodes.val.length → Rows.NodeGood sharedLayout sharedCandidate node := by
    intro node inside mask maskBound residue residueBound
    have residueZero : residue = 0 := by
      have bound : residue < 1 := residueBound
      omega
    have maskChoices : mask.val = 0 ∨ mask.val = 1 := by
      have bound : mask.val < 2 := maskBound
      omega
    have nodeChoices : node = 0 ∨ node = 1 ∨ node = 2 ∨ node = 3 := by
      have bound : node < 4 := inside
      omega
    rcases nodeChoices with zero | one | two | three <;>
      rcases maskChoices with clear | full <;>
      simp [Rows.CellGood, Rows.equationValue, Rows.equationSafe, sharedLayout, unitLayout, sharedNodes,
        sharedCandidate, unitCandidate, singletonWeights, Representation.cutoff, Phase.weightPrefix,
        Predecessors.neutralPrefix, Predecessors.neutralCandidate, Predecessors.acquisitionPrefix,
        Predecessors.acquisitionCandidate, Predecessors.acquisitionCost, Predecessors.shifted,
        Predecessors.Fits, Arithmetic.decodeCutoff, WithTop.recTopCoe, *]
  have work : Rows.workPrefix (Rows.nodeWork sharedLayout) sharedLayout.formula.nodes.val.length = 32 := by decide
  obtain ⟨remaining, run⟩ := (Rows.check_success_iff sharedPrepared sharedTables ⟨32#usize⟩).mpr
    ⟨good, by rw [work]; decide⟩
  obtain ⟨result, checkRun, outcome⟩ := Rows.check sharedPrepared sharedTables ⟨32#usize⟩
  have same : result = .Ok remaining := Result.ok.inj (checkRun.symm.trans run)
  subst result
  refine ⟨remaining, run, ?_⟩
  have account := outcome.2
  rw [work] at account
  have initial : (32#usize).val = 32 := by scalar_tac
  dsimp at account
  rw [initial] at account
  omega

end Minerva.Verification.Intuit.SymbolicForcing.LoopExamples

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.charged_nonuniform_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.charged_nonuniform_weight

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.charged_clear_mask_refuses_short_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.charged_clear_mask_refuses_short_work

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.empty_atoms_phase_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.empty_atoms_phase_success

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.empty_atoms_rows_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.empty_atoms_rows_success

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.empty_atoms_payload_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.empty_atoms_payload_success

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.nonwinning_neutral_candidate_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.nonwinning_neutral_candidate_overflow

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.unused_stored_node_prevents_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.unused_stored_node_prevents_success

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.shared_unused_implication_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.LoopExamples.shared_unused_implication_success

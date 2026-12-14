import Intuit.Dense.ReconstructFuture

/-! Arbitrary assignment rows are the existing boundary reconstruction, without a locality premise. -/

namespace Intuit.Dense.Reconstruct

open Aeneas Aeneas.Std intuit
open MinervaOrder.Intuitionistic.Finite

theorem reconstruct_congr {n k : ℕ} {F : Frame n} {Atom : Type}
    (P : Presentation F) (M : Model F Atom) (code : Program Atom k)
    (first second : Fin k → Fin n → Bool)
    (same : ∀ i : code.Implications, first (code.implicationAt i).position = second (code.implicationAt i).position) :
    code.reconstruct P M first = code.reconstruct P M second := by
  induction code with
  | nil => rfl
  | snoc prior node ih =>
    have earlier := ih (fun i => first i.castSucc) (fun i => second i.castSucc)
      (fun i => same (.inl i))
    simp only [Program.reconstruct, earlier]
    funext i
    refine Fin.lastCases ?_ (fun _ => by simp only [Fin.lastCases_castSucc]) i
    simp only [Fin.lastCases_last]
    cases node with
    | imp left right =>
      have last := same (.inr ())
      change first (Fin.last _) = second (Fin.last _) at last
      rw [last]
    | _ => rfl

abbrev interpretation (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) :=
  Intuit.Model.semantic (Presentation.rawModel selected.layout.subject.observation) checked.observation.model

def input (selected : dense.access.DenseAssignment) (checked : Frontier.Query.Valid selected.layout.subject)
    (position : ℕ) (world : Fin (frame selected).worlds.val) : Bool :=
  if ((Intuit.Presentation.semantic checked.observation).rows world).closed then false
  else pendingBit selected
    ((selected.layout.subject.query.formula.nodes.val.take position).countP isImplication) world.val

noncomputable def programRows (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) (count : ℕ)
    (inside : count ≤ selected.layout.subject.query.formula.nodes.val.length) :=
  (Intuit.Formula.program selected.layout.subject.query.formula.nodes
    (Frontier.Check.subject selected.layout.subject checked).nodes count inside).reconstruct
      (Intuit.Presentation.semantic checked.observation) (interpretation selected checked)
      (fun i => input selected checked i.val)

noncomputable abbrev values (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) :=
  programRows selected checked selected.layout.subject.query.formula.nodes.val.length le_rfl

theorem reconstruct_prefix (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) (k l : ℕ)
    (hk : k ≤ selected.layout.subject.query.formula.nodes.val.length)
    (hl : l ≤ selected.layout.subject.query.formula.nodes.val.length) (hkl : k ≤ l) (i : Fin k) :
    programRows selected checked l hl ⟨i.val, lt_of_lt_of_le i.isLt hkl⟩ =
      programRows selected checked k hk i := by
  induction l generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact Fin.elim0 i
  | succ l ih =>
    by_cases same : k = l + 1
    · subst k; rfl
    · have earlier : k ≤ l := by omega
      let j : Fin l := ⟨i.val, lt_of_lt_of_le i.isLt earlier⟩
      change programRows selected checked (l + 1) hl j.castSucc = _
      simpa only [programRows, Intuit.Formula.program, Program.reconstruct,
        Fin.lastCases_castSucc, Fin.val_castSucc] using
        ih k hk (by omega) earlier i

noncomputable abbrev meaning (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) (position : ℕ) (node : formula.Node)
    (valid : Intuit.Formula.NodeValid selected.layout.subject.observation.atoms.val position node)
    (prior : Fin position → Fin (frame selected).worlds.val → Bool) :=
  (Intuit.Formula.instruction node valid).reconstruct
    (Intuit.Presentation.semantic checked.observation) (interpretation selected checked)
    prior (input selected checked position)

theorem meaning_node (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject)
    (i : Fin selected.layout.subject.query.formula.nodes.val.length) :
    meaning selected checked i.val selected.layout.subject.query.formula.nodes.val[i.val]
      ((Frontier.Check.subject selected.layout.subject checked).nodes i)
      (fun j => values selected checked ⟨j.val, lt_trans j.isLt i.isLt⟩) = values selected checked i := by
  have last := reconstruct_prefix selected checked (i.val + 1)
    selected.layout.subject.query.formula.nodes.val.length (by omega) le_rfl (by omega) (Fin.last i.val)
  change values selected checked i = _ at last
  rw [last]
  simp only [programRows, Intuit.Formula.program, Program.reconstruct, Fin.lastCases_last]
  apply congrArg (fun prior => (Intuit.Formula.instruction _ _).reconstruct _ _ prior _)
  funext j
  exact reconstruct_prefix selected checked i.val selected.layout.subject.query.formula.nodes.val.length
    (by omega) le_rfl (by omega) j

theorem semantic_values (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject) :
    values selected checked = BoundaryAssignment.rows
      (Intuit.Presentation.semantic checked.observation) (interpretation selected checked)
      (BoundaryCoverage.program selected.layout.subject checked)
      ((StorageNumbering.assignmentIndex (Intuit.Presentation.semantic checked.observation)
        (BoundaryCoverage.program selected.layout.subject checked)).symm
          (Access.assignmentIndex selected valid checked)) := by
  apply reconstruct_congr
  intro i
  funext w
  have decoded := congrFun ((BoundaryCoverage.program selected.layout.subject checked).encode_decode
    (fun atom => (interpretation selected checked).value atom w)
    (BoundaryAssignment.bits (Intuit.Presentation.semantic checked.observation)
      (BoundaryCoverage.program selected.layout.subject checked)
      ((StorageNumbering.assignmentIndex (Intuit.Presentation.semantic checked.observation)
        (BoundaryCoverage.program selected.layout.subject checked)).symm
          (Access.assignmentIndex selected valid checked)) w)) i
  change BoundaryAssignment.inputs _ _ _ _ _ w = _ at decoded
  rw [decoded]
  unfold input BoundaryAssignment.bits
  by_cases closed : ((Intuit.Presentation.semantic checked.observation).rows w).closed = false
  ·
    simp only [closed, _root_.dite_true, Bool.false_eq_true, ite_false]
    rw [Ordinal.assignment_scan_coordinate]
    simp only [pendingBit, pendingBefore, Access.assignmentIndex, valid.1.implications,
      implications, Nat.add_comm, Nat.mul_comm]
  · have exhausted : ((Intuit.Presentation.semantic checked.observation).rows w).closed = true :=
      Bool.eq_true_of_not_eq_false closed
    simp only [exhausted, Bool.true_eq_false, _root_.dite_false, ite_true]

theorem input_pending (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) (position : ℕ)
    (world : Fin (frame selected).worlds.val) :
    input selected checked position world =
      if ((headers selected).val.getD world.val ⟨0#usize, true⟩).exhausted then false
      else pendingBit selected
        ((selected.layout.subject.query.formula.nodes.val.take position).countP isImplication) world.val := by
  rw [input, semantic_closed selected checked world]

theorem future_meaning (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) (position : ℕ)
    (left right : Std.Usize) (valid : Intuit.Formula.NodeValid
      selected.layout.subject.observation.atoms.val position (.Imp left right))
    (prior : Fin position → Fin (frame selected).worlds.val → Bool)
    (table : Slice Bool) (hp : Row.Prior table (frame selected).worlds.val position prior)
    (world : Fin (frame selected).worlds.val)
    (closed : ((headers selected).val.getD world.val ⟨0#usize, true⟩).exhausted = true) :
    (∀ v, v < (frame selected).worlds.val → FutureLaw selected table
      ((selected.layout.subject.query.formula.nodes.val.take position).countP isImplication)
      world.val left.val right.val v) ↔
    meaning selected checked position (.Imp left right) valid prior world = true := by
  have closedSemantic : ((Intuit.Presentation.semantic checked.observation).rows world).closed = true := by
    rw [semantic_closed selected checked world]
    exact closed
  simp only [meaning, Intuit.Formula.instruction, Instruction.reconstruct,
    Presentation.boundaryImp, closedSemantic, ite_true, Bool.and_eq_true, futureImp_iff,
    List.all_eq_true, List.mem_finRange, forall_const]
  constructor
  · intro law
    constructor
    · intro v reachable antecedent
      have condition := law v.val v.isLt reachable
      exact (hp ⟨right.val, valid.2⟩ v).symm.trans
        (condition.1 ((hp ⟨left.val, valid.1⟩ v).trans antecedent))
    · intro v
      rw [input_pending, semantic_closed selected checked v]
      change (!(frame selected).access.val.getD (world.val * (frame selected).worlds.val + v.val) false ||
        ((headers selected).val.getD v.val ⟨0#usize, true⟩).exhausted || _) = true
      cases accessible : (frame selected).access.val.getD (world.val * (frame selected).worlds.val + v.val) false
      · simp
      · have condition := (law v.val v.isLt accessible).2
        cases exhausted : ((headers selected).val.getD v.val ⟨0#usize, true⟩).exhausted <;>
          simp_all only [Bool.not_true, Bool.false_or, Bool.true_or, ite_true, Bool.false_eq_true, ite_false]
  · rintro ⟨localRules, pendingRules⟩ v inside accessible
    let w : Fin (frame selected).worlds.val := ⟨v, inside⟩
    constructor
    · intro antecedent
      exact (hp ⟨right.val, valid.2⟩ w).trans
        (localRules w accessible ((hp ⟨left.val, valid.1⟩ w).symm.trans antecedent))
    · intro exhausted
      have condition := pendingRules w
      rw [input_pending, semantic_closed selected checked w] at condition
      dsimp only [w] at condition
      change (!(frame selected).access.val.getD (world.val * (frame selected).worlds.val + v) false ||
        ((headers selected).val.getD v ⟨0#usize, true⟩).exhausted || _) = true at condition
      simpa only [accessible, exhausted, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false] using condition

end Intuit.Dense.Reconstruct

/-- info: 'Intuit.Dense.Reconstruct.reconstruct_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.reconstruct_congr

/-- info: 'Intuit.Dense.Reconstruct.interpretation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.interpretation

/-- info: 'Intuit.Dense.Reconstruct.input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.input

/-- info: 'Intuit.Dense.Reconstruct.programRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.programRows

/-- info: 'Intuit.Dense.Reconstruct.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.values

/-- info: 'Intuit.Dense.Reconstruct.reconstruct_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.reconstruct_prefix

/-- info: 'Intuit.Dense.Reconstruct.meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.meaning

/-- info: 'Intuit.Dense.Reconstruct.meaning_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.meaning_node

/-- info: 'Intuit.Dense.Reconstruct.semantic_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.semantic_values

/-- info: 'Intuit.Dense.Reconstruct.input_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.input_pending

/-- info: 'Intuit.Dense.Reconstruct.future_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.future_meaning

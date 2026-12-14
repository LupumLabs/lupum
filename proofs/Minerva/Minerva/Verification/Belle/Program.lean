import Intuit.Formula

/-! Prefix semantics for caller-owned formula storage. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std
open MinervaOrder.Intuitionistic MinervaOrder.Intuitionistic.Finite

def nodePrefix (nodes : Slice intuit.formula.Node) (stop : Nat) : Slice intuit.formula.Node :=
  ⟨nodes.val.take stop, by
    simp only [List.length_take]
    exact le_trans (Nat.min_le_right _ _) nodes.property⟩

def PrefixValid (atoms : Nat) (nodes : Slice intuit.formula.Node) (stop : Nat) : Prop :=
  stop ≤ nodes.val.length ∧ Intuit.Formula.Valid atoms (nodePrefix nodes stop)

def Outside (before after : Slice intuit.formula.Node) (start stop : Nat) : Prop :=
  after.val.length = before.val.length ∧
    ∀ i, i < start ∨ stop ≤ i → after.val[i]? = before.val[i]?

theorem prefix_length (nodes : Slice intuit.formula.Node) (stop : Nat)
    (bound : stop ≤ nodes.val.length) : (nodePrefix nodes stop).val.length = stop := by
  simp [nodePrefix, List.length_take, Nat.min_eq_left bound]

theorem borrow_prefix_exact (nodes : Slice intuit.formula.Node) (stop : Usize)
    (capacity : stop.val ≤ nodes.val.length) :
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice intuit.formula.Node) nodes { «end» := stop } =
      .ok (nodePrefix nodes stop.val, fun output => nodes.setSlice! 0 output.val) := by
  have bound : stop ≤ nodes.length := by simpa using capacity
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, bound, ite_true,
    List.slice_zero_j, nodePrefix, Slice.setSlice!]

theorem node_prefix_self (nodes : Slice intuit.formula.Node) :
    nodePrefix nodes nodes.val.length = nodes := by
  apply Subtype.ext
  simp [nodePrefix]

theorem prefix_valid_zero (atoms : Nat) (nodes : Slice intuit.formula.Node) :
    PrefixValid atoms nodes 0 := by
  refine ⟨Nat.zero_le _, ?_⟩
  intro i
  simpa [nodePrefix] using i.isLt

theorem outside_refl (nodes : Slice intuit.formula.Node) (start stop : Nat) :
    Outside nodes nodes start stop := ⟨rfl, fun _ _ => rfl⟩

theorem outside_trans {before middle after : Slice intuit.formula.Node}
    {start split stop : Nat} (left : Outside before middle start split)
    (right : Outside middle after split stop) (ordered : start ≤ split ∧ split ≤ stop) :
    Outside before after start stop := by
  refine ⟨right.1.trans left.1, ?_⟩
  intro i hi
  rcases hi with hi | hi
  · exact (right.2 i (Or.inl (by omega))).trans (left.2 i (Or.inl hi))
  · exact (right.2 i (Or.inr hi)).trans (left.2 i (Or.inr (by omega)))

theorem outside_update (nodes : Slice intuit.formula.Node) (position : Nat)
    (node : intuit.formula.Node) :
    Outside nodes (nodes.setAtNat position node) position (position + 1) := by
  refine ⟨by simp [Slice.setAtNat], ?_⟩
  intro i hi
  have different : i ≠ position := by omega
  simp [Slice.setAtNat, different]

theorem writeback_outside (before output : Slice intuit.formula.Node) :
    Outside before (before.setSlice! 0 output.val) 0 output.val.length := by
  refine ⟨by simp [Slice.setSlice!], ?_⟩
  intro i hi
  exact List.setSlice!_getElem?_suffix before.val output.val 0 i (by omega)

theorem writeback_prefix (before output : Slice intuit.formula.Node)
    (capacity : output.val.length ≤ before.val.length) :
    nodePrefix (before.setSlice! 0 output.val) output.val.length = output := by
  apply Subtype.ext
  simp [nodePrefix, Slice.setSlice!, List.setSlice!, Nat.min_eq_left capacity]

theorem prefix_eq_of_outside {before after : Slice intuit.formula.Node}
    {start stop : Nat} (preserved : Outside before after start stop) :
    nodePrefix before start = nodePrefix after start := by
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases h : i < start
  · simp only [nodePrefix, List.getElem?_take, h, ite_true]
    exact (preserved.2 i (Or.inl h)).symm
  · simp [nodePrefix, h]

theorem prefix_valid_update {atoms position : Nat} (nodes : Slice intuit.formula.Node)
    (old : PrefixValid atoms nodes position) (node : intuit.formula.Node)
    (legal : Intuit.Formula.NodeValid atoms position node)
    (bound : position < nodes.val.length) :
    PrefixValid atoms (nodes.setAtNat position node) (position + 1) := by
  refine ⟨by simp only [Slice.setAtNat, List.length_set]; omega, ?_⟩
  intro i
  have hi : i.val < position + 1 := lt_of_lt_of_eq i.isLt
    (prefix_length _ _ (by simp only [Slice.setAtNat, List.length_set]; omega))
  by_cases equal : i.val = position
  · simpa [nodePrefix, Slice.setAtNat, List.getElem_take, List.getElem_set, equal] using legal
  · have earlier : i.val < position := by omega
    have prior := old.2 ⟨i.val, by rw [prefix_length nodes position old.1]; exact earlier⟩
    have different : position ≠ i.val := Ne.symm equal
    simpa [nodePrefix, Slice.setAtNat, List.getElem_take, List.getElem_set, different] using prior

theorem prefix_valid_mono {atoms : Nat} {nodes : Slice intuit.formula.Node}
    {start stop : Nat} (valid : PrefixValid atoms nodes stop) (order : start ≤ stop) :
    PrefixValid atoms nodes start := by
  refine ⟨le_trans order valid.1, ?_⟩
  intro i
  have hi : i.val < start := by simpa only [prefix_length nodes start (le_trans order valid.1)] using i.isLt
  have prior := valid.2 ⟨i.val, by rw [prefix_length nodes stop valid.1]; omega⟩
  simpa [nodePrefix, List.getElem_take] using prior

theorem program_congr {atoms : Nat} (before after : Slice intuit.formula.Node)
    (beforeValid : Intuit.Formula.Valid atoms before)
    (afterValid : Intuit.Formula.Valid atoms after) (stop : Nat)
    (beforeBound : stop ≤ before.val.length) (afterBound : stop ≤ after.val.length)
    (same : ∀ i, i < stop → before.val[i]? = after.val[i]?) :
    Intuit.Formula.program before beforeValid stop beforeBound =
      Intuit.Formula.program after afterValid stop afterBound := by
  induction stop with
  | zero => rfl
  | succ stop ih =>
    simp only [Intuit.Formula.program]
    congr 1
    · exact ih (by omega) (by omega) (fun i hi => same i (by omega))
    · have entry : before.val[stop] = after.val[stop] := by
        have h := same stop (by omega)
        rw [List.getElem?_eq_getElem (by omega : stop < before.val.length),
          List.getElem?_eq_getElem (by omega : stop < after.val.length)] at h
        exact Option.some.inj h
      simp only [entry]

theorem program_root_congr {atoms : Nat} (before after : Slice intuit.formula.Node)
    (beforeValid : Intuit.Formula.Valid atoms before)
    (afterValid : Intuit.Formula.Valid atoms after)
    (beforeNonempty : before.val.length ≠ 0) (afterNonempty : after.val.length ≠ 0)
    (same : before = after) :
    (Intuit.Formula.program before beforeValid before.val.length le_rfl).formulas
      ⟨before.val.length - 1, by omega⟩ =
    (Intuit.Formula.program after afterValid after.val.length le_rfl).formulas
      ⟨after.val.length - 1, by omega⟩ := by
  subst after
  rfl

def meaning {atoms stop : Nat} {nodes : Slice intuit.formula.Node}
    (valid : PrefixValid atoms nodes stop) (i : Fin stop) : Formula (Fin atoms) :=
  (Intuit.Formula.program (nodePrefix nodes stop) valid.2 stop
    (by rw [prefix_length nodes stop valid.1])).formulas i

theorem meaning_congr {atoms start stop : Nat} {nodes : Slice intuit.formula.Node}
    (before : PrefixValid atoms nodes start) (after : PrefixValid atoms nodes stop)
    (length : start = stop) (left : Fin start) (right : Fin stop)
    (index : left.val = right.val) : meaning before left = meaning after right := by
  subst stop
  have same : left = right := Fin.ext index
  subst right
  rfl

theorem meaning_complete {atoms : Nat} (nodes : Slice intuit.formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) (i : Fin nodes.val.length) :
    meaning (show PrefixValid atoms nodes nodes.val.length from
      ⟨le_rfl, by simpa only [node_prefix_self] using valid⟩) i =
      (Intuit.Formula.program nodes valid nodes.val.length le_rfl).formulas i := by
  simp only [meaning, node_prefix_self]

theorem meaning_prefix {atoms : Nat} {nodes : Slice intuit.formula.Node}
    {start stop : Nat} (before : PrefixValid atoms nodes start)
    (after : PrefixValid atoms nodes stop) (order : start ≤ stop) (i : Fin start) :
    meaning after ⟨i.val, lt_of_lt_of_le i.isLt order⟩ = meaning before i := by
  unfold meaning
  rw [Intuit.Formula.program_prefix (nodePrefix nodes stop) after.2 start stop
    (by rw [prefix_length nodes stop after.1]; exact order) _ order i]
  have hp := program_congr (nodePrefix nodes stop) (nodePrefix nodes start) after.2 before.2
    start (by rw [prefix_length nodes stop after.1]; exact order)
    (by rw [prefix_length nodes start before.1]) (by
      intro j hj
      simp [nodePrefix, hj, lt_of_lt_of_le hj order])
  rw [hp]

theorem meaning_outside {atoms stop : Nat} {before after : Slice intuit.formula.Node}
    (beforeValid : PrefixValid atoms before stop) (afterValid : PrefixValid atoms after stop)
    {endPosition : Nat} (same : Outside before after stop endPosition) (i : Fin stop) :
    meaning beforeValid i = meaning afterValid i := by
  unfold meaning
  have hp := program_congr (nodePrefix before stop) (nodePrefix after stop)
    beforeValid.2 afterValid.2 stop (by rw [prefix_length before stop beforeValid.1])
    (by rw [prefix_length after stop afterValid.1]) (by
      intro j hj
      simp only [nodePrefix, List.getElem?_take, hj, ite_true]
      exact (same.2 j (Or.inl hj)).symm)
  rw [hp]

theorem instruction_congr {atoms position : Nat} (left right : intuit.formula.Node)
    (leftValid : Intuit.Formula.NodeValid atoms position left)
    (rightValid : Intuit.Formula.NodeValid atoms position right) (same : left = right) :
    Intuit.Formula.instruction left leftValid = Intuit.Formula.instruction right rightValid := by
  subst right
  rfl

theorem meaning_update_last {atoms position : Nat} (nodes : Slice intuit.formula.Node)
    (old : PrefixValid atoms nodes position) (node : intuit.formula.Node)
    (legal : Intuit.Formula.NodeValid atoms position node)
    (bound : position < nodes.val.length) :
    meaning (prefix_valid_update nodes old node legal bound) (Fin.last position) =
      (Intuit.Formula.instruction node legal).formula (meaning old) := by
  unfold meaning
  simp only [Intuit.Formula.program, Program.formulas, Fin.lastCases_last]
  have lastBound : position < (nodePrefix (nodes.setAtNat position node) (position + 1)).val.length := by
    rw [prefix_length _ _ (by simp [Slice.setAtNat]; omega)]
    omega
  have entry : (nodePrefix (nodes.setAtNat position node) (position + 1)).val[position]'lastBound = node := by
    simp [nodePrefix, Slice.setAtNat, List.getElem_take]
  have hp := program_congr (nodePrefix (nodes.setAtNat position node) (position + 1))
    (nodePrefix nodes position) (prefix_valid_update nodes old node legal bound).2 old.2 position
    (by rw [prefix_length _ _ (by simp [Slice.setAtNat]; omega)]; omega)
    (by rw [prefix_length nodes position old.1]) (by
      intro j hj
      have different : position ≠ j := by omega
      simp [nodePrefix, Slice.setAtNat, hj, different, lt_trans hj (Nat.lt_succ_self _)])
  exact congrArg₂ (fun (prior : Fin position → Formula (Fin atoms))
    (instruction : Instruction (Fin atoms) position) => instruction.formula prior)
    (congrArg Program.formulas hp) (instruction_congr _ _ _ legal entry)

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.prefix_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.prefix_length

/-- info: 'Minerva.Verification.Belle.NamedFormula.outside_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.outside_refl

/-- info: 'Minerva.Verification.Belle.NamedFormula.outside_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.outside_trans

/-- info: 'Minerva.Verification.Belle.NamedFormula.outside_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.outside_update

/-- info: 'Minerva.Verification.Belle.NamedFormula.prefix_eq_of_outside' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.prefix_eq_of_outside

/-- info: 'Minerva.Verification.Belle.NamedFormula.prefix_valid_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.prefix_valid_update

/-- info: 'Minerva.Verification.Belle.NamedFormula.prefix_valid_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.prefix_valid_mono

/-- info: 'Minerva.Verification.Belle.NamedFormula.program_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.program_congr

/-- info: 'Minerva.Verification.Belle.NamedFormula.meaning_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.meaning_prefix

/-- info: 'Minerva.Verification.Belle.NamedFormula.meaning_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.meaning_outside

/-- info: 'Minerva.Verification.Belle.NamedFormula.instruction_congr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.instruction_congr

/-- info: 'Minerva.Verification.Belle.NamedFormula.meaning_update_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.meaning_update_last

/-- info: 'Minerva.Verification.Belle.NamedFormula.node_prefix_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.node_prefix_self

/-- info: 'Minerva.Verification.Belle.NamedFormula.prefix_valid_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.prefix_valid_zero

/-- info: 'Minerva.Verification.Belle.NamedFormula.writeback_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.writeback_outside

/-- info: 'Minerva.Verification.Belle.NamedFormula.writeback_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.writeback_prefix

/-- info: 'Minerva.Verification.Belle.NamedFormula.meaning_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.meaning_complete

/-- info: 'Minerva.Verification.Belle.NamedFormula.meaning_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.meaning_congr

/-- info: 'Minerva.Verification.Belle.NamedFormula.borrow_prefix_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.borrow_prefix_exact

/-- info: 'Minerva.Verification.Belle.NamedFormula.program_root_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.program_root_congr

import ScopedProbe.Variables
import ScopedProbe.Instantiation
import Minerva.Issy.Interpretation

/-! Named witness and substitution regressions use the recursive constructor relation. -/

namespace ScopedProbe

open Aeneas Aeneas.Std Result issy_scoped_probe

theorem select_variable_root (context : Slice formula.Formula) (slot : Usize) :
    select_variable context slot = scoped.Term.variable context slot := rfl

theorem introduce_root (body : scoped.Term) :
    introduce body = scoped.Term.introduce body := rfl

theorem eliminate_root (function argument : scoped.Term) :
    eliminate function argument = scoped.Term.eliminate function argument := rfl

theorem instantiate_root (body argument : scoped.Term) :
    instantiate body argument = scoped.Term.instantiate body argument := rfl

theorem conclusion_root (term : scoped.Term) :
    read_conclusion term = ok term.tree.conclusion := rfl

theorem scope_root (term : scoped.Term) :
    read_scope term = ok (alloc.vec.Vec.deref term.scope) := rfl

def atom : formula.Formula := .mk (.Atom "p") 1#usize 1#usize

def variableTree (slot : Usize) : scoped.Tree := .mk (.Variable slot) atom 1#usize 1#usize

def one : alloc.vec.Vec formula.Formula := ⟨[atom], by simp; scalar_tac⟩
def two : alloc.vec.Vec formula.Formula := ⟨[atom, atom], by simp; scalar_tac⟩

def first : scoped.Term := ⟨two, variableTree 0#usize⟩
def second : scoped.Term := ⟨two, variableTree 1#usize⟩
def argument : scoped.Term := ⟨one, variableTree 0#usize⟩

theorem copy_atom : formula.Formula.copy_tree atom = ok atom := by
  rw [formula.Formula.copy_tree]
  rfl

theorem replace_outer_position :
    scoped.Tree.replace second.tree 0#usize argument.tree = ok (.Ok argument.tree) := by
  rw [scoped.Tree.replace]
  simp [second, argument, variableTree, scoped.Tree.node, scoped.Tree.conclusion,
    formula.Formula.Insts.CoreCloneClone.clone, copy_atom, scoped.Tree.variable]
  rfl

private theorem add_exact (left right result : Usize)
    (sum : left.val + right.val = result.val) : left + right = ok result := by
  obtain ⟨value, returned, exactValue⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := left) (y := right) (by scalar_tac))
  have same : value = result := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [same] using returned

private theorem add01 : 0#usize + 1#usize = ok 1#usize := add_exact _ _ _ (by decide)
private theorem add11 : 1#usize + 1#usize = ok 2#usize := add_exact _ _ _ (by decide)
private theorem add21 : 2#usize + 1#usize = ok 3#usize := add_exact _ _ _ (by decide)

def arrow : formula.Formula := .mk (.Implication atom atom) 3#usize 2#usize

def abstraction (slot : Usize) : scoped.Tree :=
  .mk (.Introduce atom (variableTree slot)) arrow 2#usize 2#usize

theorem introduce_outer_position :
    scoped.Tree.introduce atom second.tree = ok (.Ok (abstraction 1#usize)) := by
  simp [scoped.Tree.introduce, scoped.check_size, scoped.MAX_NODES, scoped.MAX_DEPTH,
    add11, add21, second, variableTree, abstraction, arrow, scoped.Tree.nodes, scoped.Tree.depth,
    scoped.Tree.conclusion, formula.Formula.implies,
    formula.MAX_NODES, formula.MAX_DEPTH, formula.Formula.nodes, formula.Formula.depth,
    formula.Formula.Insts.CoreCloneClone.clone, atom, formula.Formula.copy_tree,
    alloc.string.String.Insts.CoreCloneClone.clone]
  rfl

theorem shift_under_binder :
    scoped.Tree.shift (variableTree 1#usize) 0#usize 1#usize =
      ok (.Ok (variableTree 2#usize)) := by
  rw [scoped.Tree.shift]
  simp [variableTree, scoped.Tree.node, scoped.Tree.conclusion,
    formula.Formula.Insts.CoreCloneClone.clone, copy_atom, scoped.Tree.variable, add11]

theorem substitute_under_binder :
    scoped.Tree.replace (abstraction 1#usize) 0#usize (variableTree 1#usize) =
      ok (.Ok (abstraction 2#usize)) := by
  rw [scoped.Tree.replace]
  simp only [abstraction, scoped.Tree.node]
  simp only [add01, bind_tc_ok]
  rw [scoped.Tree.replace]
  simp only [variableTree, scoped.Tree.node, ↓reduceIte]
  erw [shift_under_binder]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  simp [scoped.Tree.introduce, scoped.check_size, scoped.MAX_NODES, scoped.MAX_DEPTH,
    add11, add21, variableTree, arrow, scoped.Tree.nodes, scoped.Tree.depth,
    scoped.Tree.conclusion, formula.Formula.implies,
    formula.MAX_NODES, formula.MAX_DEPTH, formula.Formula.nodes, formula.Formula.depth,
    formula.Formula.Insts.CoreCloneClone.clone, atom, formula.Formula.copy_tree,
    alloc.string.String.Insts.CoreCloneClone.clone]
  rfl

theorem reject_unbound :
    select_variable ⟨[], by simp⟩ 0#usize = ok (.Err .Unbound) := by
  simp [select_variable, scoped.Term.variable, scoped.MAX_SCOPE, Slice.len]

theorem node_refusal_precedes_depth :
    scoped.check_size 256#usize 33#usize = ok (.Err .Nodes) := by
  simp [scoped.check_size, scoped.MAX_NODES]

open Minerva.Issy

private abbrev p : Formula String := .atom "p"
private abbrev atoms (_ : String) := Nat
private def firstProof : Derivation [p, p] p := .hypothesis .here
private def secondProof : Derivation [p, p] p := .hypothesis (.there .here)
private def outer : Environment atoms [p] := Environment.extend (p := p) (Environment.empty atoms) (9 : Nat)
private def environment : Environment atoms [p, p] := Environment.extend (p := p) outer (7 : Nat)

private theorem atom_valid : ResourceValid atom := Issy.ResourceValid.atom "p"

private theorem variableTree_rep {Γ : List (Minerva.Issy.Formula String)}
    (slot : Variable Γ p) (index : Usize) (offset : index.val = position slot) :
    TreeRep (variableTree index) (.hypothesis slot) :=
  .hypothesis atom_valid rfl offset

private theorem abstraction_rep {Γ : List (Minerva.Issy.Formula String)}
    (slot : Variable (p :: Γ) p) (index : Usize) (offset : index.val = position slot) :
    TreeRep (abstraction index) (.introduce (.hypothesis slot)) :=
  .introduce (variableTree_rep slot index offset) atom_valid rfl
    (Issy.ResourceValid.implication atom_valid atom_valid (by decide) (by decide) (by decide) (by decide))
    rfl rfl rfl (by decide) (by decide)

/-- The two extracted variable trees correspond to different intrinsic occurrences. -/
theorem distinct_witnesses :
    TreeRep first.tree firstProof ∧ TreeRep second.tree secondProof ∧
    firstProof.interpret atoms environment = (7 : Nat) ∧ secondProof.interpret atoms environment = (9 : Nat) :=
  ⟨variableTree_rep .here _ rfl, variableTree_rep (.there .here) _ rfl, rfl, rfl⟩

/-- This named model call produces the tree for the actual substituted witness. -/
theorem replacement_retains_witness :
    scoped.Tree.replace second.tree 0#usize argument.tree = ok (.Ok argument.tree) ∧
    TreeRep argument.tree (secondProof.instantiate (.hypothesis .here)) ∧
    (secondProof.instantiate (.hypothesis .here)).interpret atoms outer = (9 : Nat) :=
  ⟨replace_outer_position, variableTree_rep .here _ rfl, rfl⟩

/-- Introduction retains the outer occurrence even when its type matches the binder. -/
theorem introduction_retains_witness :
    scoped.Tree.introduce atom second.tree = ok (.Ok (abstraction 1#usize)) ∧
    TreeRep (abstraction 1#usize) (.introduce secondProof) ∧
    (Derivation.introduce secondProof).interpret atoms outer (7 : Nat) = (9 : Nat) :=
  ⟨introduce_outer_position, abstraction_rep (.there .here) _ rfl, rfl⟩

private def underBinder : Derivation [p, p, p] (.imp p p) :=
  .introduce (.hypothesis (.there .here))

/-- Lifting the replacement prevents the newly introduced binder from capturing it. -/
theorem nested_replacement_retains_witness :
    scoped.Tree.replace (abstraction 1#usize) 0#usize (variableTree 1#usize) =
      ok (.Ok (abstraction 2#usize)) ∧
    TreeRep (abstraction 2#usize) (underBinder.instantiate secondProof) ∧
    (underBinder.instantiate secondProof).interpret atoms environment (42 : Nat) = (9 : Nat) :=
  ⟨substitute_under_binder, abstraction_rep (.there (.there .here)) _ rfl, rfl⟩

theorem instantiation_retains_nested_witness :
    ∃ output, instantiate ⟨⟨[atom, atom, atom], by simp; scalar_tac⟩, abstraction 1#usize⟩ second =
        ok (.Ok output) ∧ ScopedRep output (underBinder.instantiate secondProof) ∧
      (underBinder.instantiate secondProof).interpret atoms environment (42 : Nat) = (9 : Nat) := by
  let body : scoped.Term := ⟨⟨[atom, atom, atom], by simp; scalar_tac⟩, abstraction 1#usize⟩
  have bodyRep : ScopedRep body underBinder := {
    scope := rfl
    formulas := by
      intro proposition member
      simp only [body, List.mem_cons, List.not_mem_nil, or_false, or_self] at member
      subst proposition
      exact atom_valid
    bounded := by decide
    tree := abstraction_rep (.there .here) _ rfl
  }
  have argumentRep : ScopedRep second secondProof := {
    scope := rfl
    formulas := by
      intro proposition member
      simp only [second, two, List.mem_cons, List.not_mem_nil, or_false, or_self] at member
      subst proposition
      exact atom_valid
    bounded := by decide
    tree := variableTree_rep (.there .here) _ rfl
  }
  obtain ⟨outcome, run, contract⟩ := instantiate_rep body second underBinder secondProof bodyRep argumentRep
  have noError : replacementError underBinder (instantiation secondProof) = none := by decide
  cases outcome with
  | Err error => rw [noError] at contract; cases contract
  | Ok output => exact ⟨output, run, contract.1, rfl⟩

end ScopedProbe

/-- info: 'ScopedProbe.copy_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.copy_atom
/-- info: 'ScopedProbe.replace_outer_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.replace_outer_position
/-- info: 'ScopedProbe.introduce_outer_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.introduce_outer_position
/-- info: 'ScopedProbe.shift_under_binder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.shift_under_binder
/-- info: 'ScopedProbe.substitute_under_binder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.substitute_under_binder
/-- info: 'ScopedProbe.reject_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.reject_unbound
/-- info: 'ScopedProbe.node_refusal_precedes_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.node_refusal_precedes_depth
/-- info: 'ScopedProbe.distinct_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.distinct_witnesses
/-- info: 'ScopedProbe.replacement_retains_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.replacement_retains_witness
/-- info: 'ScopedProbe.introduction_retains_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.introduction_retains_witness
/-- info: 'ScopedProbe.nested_replacement_retains_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.nested_replacement_retains_witness

/-- info: 'ScopedProbe.select_variable_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.select_variable_root
/-- info: 'ScopedProbe.introduce_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.introduce_root
/-- info: 'ScopedProbe.eliminate_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.eliminate_root
/-- info: 'ScopedProbe.instantiate_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.instantiate_root
/-- info: 'ScopedProbe.conclusion_root' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ScopedProbe.conclusion_root
/-- info: 'ScopedProbe.scope_root' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ScopedProbe.scope_root

/-- info: 'ScopedProbe.instantiation_retains_nested_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.instantiation_retains_nested_witness

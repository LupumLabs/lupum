import Minerva.Verification.Belle.TermInstantiation
import Minerva.Verification.Belle.KernelExamples

/-! Actual scoped construction and substitution produce the implication-chain
term; its successful erasure supplies the existing interpretation and forcing
contract. The raw refusal control has no public constructor-origin claim. -/

namespace Minerva.Verification.Belle.NamedFormula.TermErasureExamples

open Aeneas Aeneas.Std Result ControlFlow
open belle_named_formula
open _root_.Belle.NamedFormula.Source
open KernelExamples
open TheoremExamples (add_run sub_run slice_index_run)
open TermErasure TermConstruction TermInstantiation

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

universe u

noncomputable section

local instance : DecidableEq belle.formula.Formula := Classical.decEq _

local instance chainPrimitives : _root_.Belle.NamedFormula.Primitives where
  deref text :=
    if text = "P" then ok pText else if text = "Q" then ok qText
    else if text = "R" then ok rText else fail .panic
  fromStr text := if text = pText then ok "P" else if text = qText then ok "Q" else ok "R"


def argumentScope : Slice belle.formula.Formula := ⟨[p, qToR, pToQ], by scalar_tac⟩
def bodyScope : Slice belle.formula.Formula := ⟨[q, p, qToR, pToQ], by scalar_tac⟩

def variableTree (slot : Usize) (proposition : belle.formula.Formula) : belle.term.Tree :=
  .mk (.Variable slot) proposition 1#usize 1#usize

def argumentP : belle.term.Term := ⟨argumentScope, variableTree 0#usize p⟩
def argumentFunction : belle.term.Term := ⟨argumentScope, variableTree 2#usize pToQ⟩
def argument : belle.term.Term :=
  ⟨argumentScope, .mk (.Eliminate argumentFunction.tree argumentP.tree) q 3#usize 2#usize⟩
def bodyQ : belle.term.Term := ⟨bodyScope, variableTree 0#usize q⟩
def bodyFunction : belle.term.Term := ⟨bodyScope, variableTree 2#usize qToR⟩
def body : belle.term.Term :=
  ⟨bodyScope, .mk (.Eliminate bodyFunction.tree bodyQ.tree) r 3#usize 2#usize⟩
def substituted : belle.term.Term :=
  ⟨argumentScope, .mk (.Eliminate (variableTree 1#usize qToR) argument.tree) r 5#usize 3#usize⟩
def source : belle.term.Term :=
  ⟨⟨[qToR, pToQ], by scalar_tac⟩, .mk (.Introduce p substituted.tree) pToR 6#usize 4#usize⟩

private theorem variable_run (scope : Slice belle.formula.Formula) (slot : Usize)
    (proposition : belle.formula.Formula) (bounded : scope.val.length ≤ 32)
    (within : slot.val < scope.val.length) (selected : scope.val[slot.val] = proposition) :
    belle.term.Term.variable scope slot = ok (.Ok ⟨scope, variableTree slot proposition⟩) := by
  obtain ⟨copied, copyRun, copiedValue⟩ := copy_scope_exact scope
  have copiedSame : copied = scope := Subtype.ext copiedValue
  have large : ¬Slice.len scope > belle.term.MAX_SCOPE := by
    simpa [Slice.len, belle.term.MAX_SCOPE] using Nat.not_lt.mpr bounded
  have outside : ¬slot ≥ Slice.len scope := by
    simpa [Slice.len] using Nat.not_le.mpr within
  simp only [belle.term.Term.variable, large, outside, ite_false, copyRun,
    slice_index_run scope slot proposition within selected,
    KernelTransport.formula_clone_exact, bind_tc_ok, belle.term.Tree.variable, copiedSame]
  rfl

private theorem eliminate_run (function value : belle.term.Term) (output : belle.term.Tree)
    (same : function.scope.val = value.scope.val)
    (treeRun : belle.term.Tree.eliminate function.tree value.tree = ok (.Ok output)) :
    belle.term.Term.eliminate function value = ok (.Ok ⟨function.scope, output⟩) := by
  obtain ⟨copied, copyRun, copiedValue⟩ := copy_scope_exact (alloc.vec.Vec.deref function.scope)
  have copiedSame : copied = function.scope := Subtype.ext copiedValue
  have scopes : belle.term.same_scope (alloc.vec.Vec.deref function.scope)
      (alloc.vec.Vec.deref value.scope) = ok true := by
    rw [same_scope_exact]
    simp only [alloc.vec.Vec.deref, same, decide_true]
  simp only [belle.term.Term.eliminate, scopes, bind_tc_ok, ite_true, copy_exact,
    treeRun, core.result.Result.Insts.CoreOpsTry.branch, copyRun, copiedSame]

private theorem applications : pToQ.apply p = ok (.Ok q) ∧ qToR.apply q = ok (.Ok r) := by
  constructor
  all_goals
    rw [belle.formula.Formula.apply]
    simp only [pToQ, qToR, belle.formula.Formula.node, same_tree_exact, decide_true,
      bind_tc_ok, ite_true, KernelTransport.copy_tree_exact]

private theorem implication : p.implies r = ok (.Ok pToR) := by
  rw [belle.formula.Formula.implies]
  simp only [p, r, belle.formula.Formula.nodes, belle.formula.Formula.depth,
    add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac),
    add_run 2#usize 1#usize 3#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
    show (1#usize : Usize) ≥ 1#usize from by decide, ite_true,
    belle.formula.MAX_NODES, belle.formula.MAX_DEPTH,
    show ¬(3#usize : Usize) > 255#usize from by decide,
    show ¬(2#usize : Usize) > 32#usize from by decide, ite_false,
    KernelTransport.formula_clone_exact]
  rfl

private theorem argument_tree_run : belle.term.Tree.eliminate argumentFunction.tree argumentP.tree =
    ok (.Ok argument.tree) := by
  rw [belle.term.Tree.eliminate]
  simp only [argumentFunction, argumentP, variableTree, belle.term.Tree.conclusion,
    belle.term.Tree.nodes, belle.term.Tree.depth, applications.1, bind_tc_ok,
    add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac),
    add_run 2#usize 1#usize 3#usize (by scalar_tac) (by scalar_tac),
    show (1#usize : Usize) ≥ 1#usize from by decide, ite_true,
    belle.term.check_size, belle.term.MAX_NODES, belle.term.MAX_DEPTH,
    show ¬(3#usize : Usize) > 255#usize from by decide,
    show ¬(2#usize : Usize) > 32#usize from by decide, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

private theorem body_tree_run : belle.term.Tree.eliminate bodyFunction.tree bodyQ.tree =
    ok (.Ok body.tree) := by
  rw [belle.term.Tree.eliminate]
  simp only [bodyFunction, bodyQ, variableTree, belle.term.Tree.conclusion,
    belle.term.Tree.nodes, belle.term.Tree.depth, applications.2, bind_tc_ok,
    add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac),
    add_run 2#usize 1#usize 3#usize (by scalar_tac) (by scalar_tac),
    show (1#usize : Usize) ≥ 1#usize from by decide, ite_true,
    belle.term.check_size, belle.term.MAX_NODES, belle.term.MAX_DEPTH,
    show ¬(3#usize : Usize) > 255#usize from by decide,
    show ¬(2#usize : Usize) > 32#usize from by decide, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

private theorem substituted_tree_run :
    belle.term.Tree.eliminate (variableTree 1#usize qToR) argument.tree = ok (.Ok substituted.tree) := by
  rw [belle.term.Tree.eliminate]
  simp only [argument, variableTree, belle.term.Tree.conclusion,
    belle.term.Tree.nodes, belle.term.Tree.depth, applications.2, bind_tc_ok,
    add_run 1#usize 3#usize 4#usize (by scalar_tac) (by scalar_tac),
    add_run 4#usize 1#usize 5#usize (by scalar_tac) (by scalar_tac),
    add_run 1#usize 2#usize 3#usize (by scalar_tac) (by scalar_tac),
    show ¬(1#usize : Usize) ≥ 2#usize from by decide, ite_false,
    belle.term.check_size, belle.term.MAX_NODES, belle.term.MAX_DEPTH,
    show ¬(5#usize : Usize) > 255#usize from by decide,
    show ¬(3#usize : Usize) > 32#usize from by decide,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

private theorem shift_variable_zero (slot : Usize) (proposition : belle.formula.Formula) :
    belle.term.Tree.shift (variableTree slot proposition) 0#usize 0#usize =
      ok (.Ok (variableTree slot proposition)) := by
  rw [belle.term.Tree.shift]
  have below : ¬slot < 0#usize := by scalar_tac
  simp only [variableTree, belle.term.Tree.node, belle.term.Tree.conclusion, below, ite_false,
    add_run slot 0#usize slot (by scalar_tac) (by scalar_tac),
    KernelTransport.formula_clone_exact, belle.term.Tree.variable, bind_tc_ok]

private theorem shift_argument_zero : belle.term.Tree.shift argument.tree 0#usize 0#usize =
    ok (.Ok argument.tree) := by
  rw [belle.term.Tree.shift]
  simp only [argument, belle.term.Tree.node]
  rw [show argumentFunction.tree = variableTree 2#usize pToQ from rfl,
    show argumentP.tree = variableTree 0#usize p from rfl]
  simp only [shift_variable_zero, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  exact argument_tree_run

private theorem replace_function_run :
    belle.term.Tree.replace bodyFunction.tree 0#usize argument.tree =
      ok (.Ok (variableTree 1#usize qToR)) := by
  rw [belle.term.Tree.replace]
  simp only [bodyFunction, variableTree, belle.term.Tree.node, belle.term.Tree.conclusion,
    show (2#usize : Usize) ≠ 0#usize from by decide,
    show ¬(2#usize : Usize) < 0#usize from by decide, ite_false,
    sub_run 2#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac),
    KernelTransport.formula_clone_exact, belle.term.Tree.variable, bind_tc_ok]

private theorem replace_value_run : belle.term.Tree.replace bodyQ.tree 0#usize argument.tree =
    ok (.Ok argument.tree) := by
  rw [belle.term.Tree.replace]
  simp only [bodyQ, variableTree, belle.term.Tree.node, ite_true, shift_argument_zero]

private theorem replace_body_run : belle.term.Tree.replace body.tree 0#usize argument.tree =
    ok (.Ok substituted.tree) := by
  rw [belle.term.Tree.replace]
  simp only [body, belle.term.Tree.node, replace_function_run, replace_value_run,
    bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  exact substituted_tree_run

private theorem introduced_tree_run : belle.term.Tree.introduce p substituted.tree =
    ok (.Ok source.tree) := by
  rw [belle.term.Tree.introduce]
  simp only [substituted, belle.term.Tree.nodes, belle.term.Tree.depth, belle.term.Tree.conclusion,
    add_run 5#usize 1#usize 6#usize (by scalar_tac) (by scalar_tac),
    add_run 3#usize 1#usize 4#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
    belle.term.check_size, belle.term.MAX_NODES, belle.term.MAX_DEPTH,
    show ¬(6#usize : Usize) > 255#usize from by decide,
    show ¬(4#usize : Usize) > 32#usize from by decide, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch, implication, KernelTransport.formula_clone_exact]
  rfl

private theorem instantiate_run : belle.term.Term.instantiate body argument = ok (.Ok substituted) := by
  have tail := range_tail_run body.scope argumentScope (by decide) rfl
  have selected : alloc.vec.Vec.index_usize body.scope 0#usize = ok q :=
    slice_index_run body.scope 0#usize q (by decide) rfl
  obtain ⟨copied, copyRun, copiedValue⟩ := copy_scope_exact (alloc.vec.Vec.deref argument.scope)
  have copiedSame : copied = argumentScope := Subtype.ext copiedValue
  have scopes : belle.term.same_scope argumentScope (alloc.vec.Vec.deref argument.scope) = ok true := by
    rw [same_scope_exact]
    simp only [argument, alloc.vec.Vec.deref, decide_true]
  have nonempty : core.slice.Slice.is_empty (alloc.vec.Vec.deref body.scope) = ok false := rfl
  have eta : belle.term.Tree.mk argument.tree.node argument.tree.conclusion
      argument.tree.nodes argument.tree.depth = argument.tree := by cases argument.tree; rfl
  simp only [belle.term.Term.instantiate, nonempty, Bool.false_eq_true, ite_false,
    tail, bind_tc_ok, scopes, ite_true, alloc.vec.Vec.index_slice_index, selected,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    belle.formula.Formula.Insts.CoreCmpPartialEqFormula.eq, same_tree_exact,
    show q = argument.tree.conclusion from rfl, decide_true,
    eta, replace_body_run, core.result.Result.Insts.CoreOpsTry.branch,
    copyRun, copiedSame]
  rfl

private theorem introduce_run : belle.term.Term.introduce substituted = ok (.Ok source) := by
  have tail := range_tail_run substituted.scope source.scope (by decide) rfl
  have selected : alloc.vec.Vec.index_usize substituted.scope 0#usize = ok p :=
    slice_index_run substituted.scope 0#usize p (by decide) rfl
  obtain ⟨copied, copyRun, copiedValue⟩ := copy_scope_exact source.scope
  have copiedSame : copied = source.scope := Subtype.ext copiedValue
  have nonempty : core.slice.Slice.is_empty (alloc.vec.Vec.deref substituted.scope) = ok false := rfl
  simp only [belle.term.Term.introduce, nonempty, Bool.false_eq_true, ite_false,
    alloc.vec.Vec.index_slice_index, selected, copy_exact, introduced_tree_run,
    bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, tail, copyRun, copiedSame]

/-- Four actual variable returns, two applications, the captured substitution
and the introduction fix the source carrier used by the erasure example. -/
theorem chain_constructor_returns :
    belle.term.Term.variable argumentScope 0#usize = ok (.Ok argumentP) ∧
    belle.term.Term.variable argumentScope 2#usize = ok (.Ok argumentFunction) ∧
    belle.term.Term.eliminate argumentFunction argumentP = ok (.Ok argument) ∧
    belle.term.Term.variable bodyScope 0#usize = ok (.Ok bodyQ) ∧
    belle.term.Term.variable bodyScope 2#usize = ok (.Ok bodyFunction) ∧
    belle.term.Term.eliminate bodyFunction bodyQ = ok (.Ok body) ∧
    belle.term.Term.instantiate body argument = ok (.Ok substituted) ∧
    belle.term.Term.introduce substituted = ok (.Ok source) :=
  ⟨variable_run _ _ _ (by decide) (by decide) rfl,
   variable_run _ _ _ (by decide) (by decide) rfl,
   eliminate_run _ _ _ rfl argument_tree_run,
   variable_run _ _ _ (by decide) (by decide) rfl,
   variable_run _ _ _ (by decide) (by decide) rfl,
   eliminate_run _ _ _ rfl body_tree_run,
   instantiate_run, introduce_run⟩

private theorem erase_variable_run (slot : Usize) (proposition : belle.formula.Formula)
    (output : belle.kernel.Theorem) (assumed : belle.kernel.Theorem.assume proposition = ok output) :
    belle.term.Tree.erase (variableTree slot proposition) = ok (.Ok output) := by
  rw [belle.term.Tree.erase]
  simp only [variableTree, belle.term.Tree.node, belle.term.Tree.conclusion,
    KernelTransport.formula_clone_exact, assumed, bind_tc_ok]

private theorem erase_argument_run : belle.term.Tree.erase argument.tree = ok (.Ok provedQ) := by
  change belle.term.Tree.erase (.mk (.Eliminate argumentFunction.tree argumentP.tree) q 3#usize 2#usize) = _
  rw [eliminate_result]
  rw [show argumentFunction.tree = variableTree 2#usize pToQ from rfl,
    show argumentP.tree = variableTree 0#usize p from rfl,
    erase_variable_run _ _ _ chain_rule_returns.2.1,
    erase_variable_run _ _ _ chain_rule_returns.2.2.1]
  simp only [bind_tc_ok, chain_rule_returns.2.2.2.1]

private theorem erase_substituted_run : belle.term.Tree.erase substituted.tree = ok (.Ok provedR) := by
  change belle.term.Tree.erase (.mk (.Eliminate (variableTree 1#usize qToR) argument.tree) r 5#usize 3#usize) = _
  rw [eliminate_result, erase_variable_run _ _ _ chain_rule_returns.1, erase_argument_run]
  simp only [bind_tc_ok, chain_rule_returns.2.2.2.2.1]

/-- Erasure replays the actual reached kernel calls and returns their complete
ordered theorem record. -/
theorem chain_erase_returned : belle.term.Term.erase source = ok chain := by
  rw [term_result]
  change (do
    let result ← belle.term.Tree.erase (.mk (.Introduce p substituted.tree) pToR 6#usize 4#usize)
    match result with | .Ok output => ok output | .Err _ => fail .panic) = _
  rw [introduce_result, erase_substituted_run]
  simp only [bind_tc_ok, chain_rule_returns.2.2.2.2.2]

private theorem p_admitted : Admitted p := by
  simp only [Admitted, p, toCanonicalFormula]
  exact .atom "P"

private theorem pToQ_admitted : Admitted pToQ := by
  simp only [Admitted, pToQ, p, q, toCanonicalFormula]
  exact .implication (.atom "P") (.atom "Q") (by decide) (by decide) (by decide) (by decide)

private theorem qToR_admitted : Admitted qToR := by
  simp only [Admitted, qToR, q, r, toCanonicalFormula]
  exact .implication (.atom "Q") (.atom "R") (by decide) (by decide) (by decide) (by decide)

private theorem q_admitted : Admitted q := by
  simp only [Admitted, q, toCanonicalFormula]
  exact .atom "Q"

/-- Typing follows the eight captured calls, including the actual instantiation. -/
theorem chain_constructor_typed : Typed source := by
  obtain ⟨pRun, pqRun, argumentRun, qRun, qrRun, bodyRun, replacementRun, introductionRun⟩ :=
    chain_constructor_returns
  have argumentAdmission : ScopeAdmitted argumentScope.val := by
    simpa [ScopeAdmitted, argumentScope] using ⟨p_admitted, qToR_admitted, pToQ_admitted⟩
  have bodyAdmission : ScopeAdmitted bodyScope.val := by
    simpa [ScopeAdmitted, bodyScope] using ⟨q_admitted, p_admitted, qToR_admitted, pToQ_admitted⟩
  have argumentTyped := eliminate_typed argumentFunction argumentP argument
    (variable_typed _ _ _ argumentAdmission pqRun) (variable_typed _ _ _ argumentAdmission pRun) argumentRun
  have bodyTyped := eliminate_typed bodyFunction bodyQ body
    (variable_typed _ _ _ bodyAdmission qrRun) (variable_typed _ _ _ bodyAdmission qRun) bodyRun
  have substitutedTyped := (instantiate_typed body argument substituted bodyTyped argumentTyped replacementRun).1
  exact introduce_typed substituted source substitutedTyped introductionRun

private theorem source_typed : TreeTyping source.scope.val source.tree :=
  chain_constructor_typed.tree

private def small (value : Nat) : Usize :=
  UScalar.ofNat (min value 255) (by scalar_tac)

private theorem small_value (value : Nat) (bounded : value ≤ 255) :
    (small value).val = value := by
  simp [small, Nat.min_eq_left bounded]

private theorem small_add (left right : Nat) (bounded : left + right ≤ 255) :
    small left + small right = ok (small (left + right)) :=
  add_run _ _ _ (by
    rw [small_value left (by omega), small_value right (by omega)]
    scalar_tac) (by
    rw [small_value (left + right) bounded, small_value left (by omega), small_value right (by omega)])

private theorem small_zero : small 0 = 0#usize := by apply UScalar.eq_of_val_eq; rfl
private theorem small_one : small 1 = 1#usize := by apply UScalar.eq_of_val_eq; rfl

private def chainFormula : Nat → belle.formula.Formula
  | 0 => p
  | count + 1 => .mk (.Implication p (chainFormula count))
      (small (2 * (count + 1) + 1)) (small (count + 2))

private theorem chain_formula_nodes (count : Nat) :
    (chainFormula count).nodes = small (2 * count + 1) := by
  cases count <;> rfl

private theorem chain_formula_depth (count : Nat) :
    (chainFormula count).depth = small (count + 1) := by
  cases count <;> rfl

private theorem chain_formula_implies (count : Nat) (bounded : count ≤ 29) :
    p.implies (chainFormula count) = ok (.Ok (chainFormula (count + 1))) := by
  rw [belle.formula.Formula.implies]
  have sums := small_add 2 (2 * count + 1) (by omega)
  have deepest : ¬(1#usize : Usize) ≥ small (count + 1) ∨ count = 0 := by
    change ¬(small (count + 1)).val ≤ 1 ∨ count = 0
    rw [small_value _ (by omega)]
    omega
  have maxRun : (if (1#usize : Usize) ≥ small (count + 1)
      then ok 1#usize else ok (small (count + 1))) = ok (small (count + 1)) := by
    by_cases zero : count = 0
    · subst count; rfl
    · simp only [deepest.resolve_right zero, ite_false]
  simp only [chain_formula_nodes, chain_formula_depth]
  simp only [p, belle.formula.Formula.nodes, belle.formula.Formula.depth,
    add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac), bind_tc_ok]
  rw [show (2#usize : Usize) = small 2 from rfl, sums, bind_tc_ok, maxRun, bind_tc_ok]
  rw [← small_one, small_add 1 (count + 1) (by omega), bind_tc_ok]
  have nodes : ¬small (2 + (2 * count + 1)) > belle.formula.MAX_NODES := by
    simp only [belle.formula.MAX_NODES, UScalar.lt_equiv]
    rw [small_value _ (by omega)]; scalar_tac
  have depth : ¬small (1 + (count + 1)) > belle.formula.MAX_DEPTH := by
    simp only [belle.formula.MAX_DEPTH, UScalar.lt_equiv]
    rw [small_value _ (by omega)]; scalar_tac
  simp only [nodes, depth, ite_false, KernelTransport.formula_clone_exact, bind_tc_ok]
  simp only [chainFormula, show 2 + (2 * count + 1) = 2 * (count + 1) + 1 from by omega,
    show 1 + (count + 1) = count + 2 from by omega]
  simp only [small_one, p]

private def chainTree : Nat → Nat → Usize → belle.term.Tree
  | 0, base, slot => variableTree slot (chainFormula base)
  | count + 1, base, slot => .mk (.Introduce p (chainTree count base slot))
      (chainFormula (base + (count + 1))) (small (count + 2)) (small (count + 2))

private theorem chain_tree_fields (count base : Nat) (slot : Usize) :
    (chainTree count base slot).nodes = small (count + 1) ∧
    (chainTree count base slot).depth = small (count + 1) ∧
    (chainTree count base slot).conclusion = chainFormula (base + count) := by
  cases count with
  | zero => exact ⟨small_one.symm, small_one.symm, rfl⟩
  | succ count => exact ⟨rfl, rfl, rfl⟩

private theorem chain_tree_introduce (count base : Nat) (slot : Usize)
    (bounded : base + count ≤ 29) :
    belle.term.Tree.introduce p (chainTree count base slot) =
      ok (.Ok (chainTree (count + 1) base slot)) := by
  rw [belle.term.Tree.introduce]
  simp only [(chain_tree_fields count base slot).1, (chain_tree_fields count base slot).2.1,
    (chain_tree_fields count base slot).2.2]
  rw [← small_one, small_add (count + 1) 1 (by omega), bind_tc_ok]
  rw [bind_tc_ok]
  have nodes : ¬small (count + 1 + 1) > belle.term.MAX_NODES := by
    simp only [belle.term.MAX_NODES, UScalar.lt_equiv]
    rw [small_value _ (by omega)]; scalar_tac
  have depth : ¬small (count + 1 + 1) > belle.term.MAX_DEPTH := by
    simp only [belle.term.MAX_DEPTH, UScalar.lt_equiv]
    rw [small_value _ (by omega)]; scalar_tac
  simp only [belle.term.check_size, nodes, depth, ite_false, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, chain_formula_implies _ bounded,
    KernelTransport.formula_clone_exact]
  simp only [chainTree, show base + count + 1 = base + (count + 1) from by omega,
    show count + 1 + 1 = count + 2 from by omega]

private theorem introduce_term_run (input : belle.term.Term)
    (tail : Slice belle.formula.Formula) (domain : belle.formula.Formula) (output : belle.term.Tree)
    (scope : input.scope.val = domain :: tail.val)
    (treeRun : belle.term.Tree.introduce domain input.tree = ok (.Ok output)) :
    belle.term.Term.introduce input = ok (.Ok ⟨tail, output⟩) := by
  have nonempty : core.slice.Slice.is_empty (alloc.vec.Vec.deref input.scope) = ok false := by
    simp [core.slice.Slice.is_empty, alloc.vec.Vec.deref, Slice.length, scope]
  have selected : alloc.vec.Vec.index_usize input.scope 0#usize = ok domain :=
    slice_index_run input.scope 0#usize domain (by simp [scope]) (by simp [scope])
  have tailRun := range_tail_run input.scope tail (by simp [scope]) (by simp [scope])
  simp only [belle.term.Term.introduce, nonempty, Bool.false_eq_true, ite_false,
    alloc.vec.Vec.index_slice_index, selected, copy_exact, treeRun,
    bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, tailRun, copy_scope_run]
  rfl

private theorem instantiate_term_run (input argument : belle.term.Term) (output : belle.term.Tree)
    (scope : input.scope.val = argument.tree.conclusion :: argument.scope.val)
    (treeRun : belle.term.Tree.replace input.tree 0#usize argument.tree = ok (.Ok output)) :
    belle.term.Term.instantiate input argument = ok (.Ok ⟨argument.scope, output⟩) := by
  have nonempty : core.slice.Slice.is_empty (alloc.vec.Vec.deref input.scope) = ok false := by
    simp [core.slice.Slice.is_empty, alloc.vec.Vec.deref, Slice.length, scope]
  have selected : alloc.vec.Vec.index_usize input.scope 0#usize = ok argument.tree.conclusion :=
    slice_index_run input.scope 0#usize argument.tree.conclusion (by simp [scope]) (by simp [scope])
  have tailRun := range_tail_run input.scope (alloc.vec.Vec.deref argument.scope)
    (by simp [scope]) (by simp [scope, alloc.vec.Vec.deref])
  have eta : belle.term.Tree.mk argument.tree.node argument.tree.conclusion
      argument.tree.nodes argument.tree.depth = argument.tree := by cases argument.tree; rfl
  simp only [belle.term.Term.instantiate, nonempty, Bool.false_eq_true, ite_false,
    tailRun, bind_tc_ok, same_scope_exact, decide_true, ite_true,
    alloc.vec.Vec.index_slice_index, selected,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    belle.formula.Formula.Insts.CoreCmpPartialEqFormula.eq, same_tree_exact,
    eta, treeRun, core.result.Result.Insts.CoreOpsTry.branch, copy_scope_run]
  rfl

private def introduceMany : Nat → belle.term.Term →
    Result (core.result.Result belle.term.Term belle.term.Error)
  | 0, input => ok (.Ok input)
  | count + 1, input => do
      let result ← introduceMany count input
      match result with
      | .Ok current => belle.term.Term.introduce current
      | .Err error => ok (.Err error)

private theorem introduce_many_typed (count : Nat) (input output : belle.term.Term)
    (typed : Typed input) (returned : introduceMany count input = ok (.Ok output)) :
    Typed output := by
  induction count generalizing output with
  | zero => cases returned; exact typed
  | succ count ih =>
    simp only [introduceMany] at returned
    cases previous : introduceMany count input with
    | fail error => simp [previous] at returned
    | div => simp [previous] at returned
    | ok result => cases result with
      | Err error => simp [previous] at returned
      | Ok current =>
        simp only [previous, bind_tc_ok] at returned
        exact introduce_typed current output (ih current previous) returned

private def chainTerm (remaining built base : Nat) (slot : Usize)
    (suffix : List belle.formula.Formula)
    (room : remaining + suffix.length ≤ 32) : belle.term.Term :=
  ⟨⟨List.replicate remaining p ++ suffix, by simp only [List.length_append, List.length_replicate]; scalar_tac⟩,
    chainTree built base slot⟩

private theorem construct_chain (binders count base : Nat) (slot : Usize)
    (suffix : List belle.formula.Formula) (room : binders + suffix.length ≤ 32)
    (within : count ≤ binders) (typeRoom : base + binders ≤ 30) :
    introduceMany count (chainTerm binders 0 base slot suffix room) =
      ok (.Ok (chainTerm (binders - count) count base slot suffix (by omega))) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [introduceMany, ih (by omega), bind_tc_ok]
    have scope : (chainTerm (binders - count) count base slot suffix (by omega)).scope.val =
        p :: (chainTerm (binders - (count + 1)) (count + 1) base slot suffix (by omega)).scope.val := by
      simp only [chainTerm]
      rw [show binders - count = (binders - (count + 1)) + 1 from by omega,
        List.replicate_succ, List.cons_append]
    exact introduce_term_run _ _ p _ scope (chain_tree_introduce count base slot (by omega))

private theorem chain_formula_admitted (count : Nat) (bounded : count ≤ 30) :
    Admitted (chainFormula count) := by
  induction count with
  | zero => exact p_admitted
  | succ count ih =>
    simp only [Admitted, chainFormula, toCanonicalFormula]
    apply Issy.ResourceValid.implication
    · exact p_admitted
    · exact ih (by omega)
    · simp only [nodesTransport, chain_formula_nodes]
      simp only [p, belle.formula.Formula.nodes]
      rw [small_value _ (by omega)]
      rw [small_value _ (by omega)]
      scalar_tac
    · simp only [depthTransport, chain_formula_depth]
      simp only [p, belle.formula.Formula.depth]
      rw [small_value _ (by omega)]
      rw [small_value _ (by omega)]
      scalar_tac
    all_goals
      rw [small_value _ (by omega)]
      scalar_tac

private theorem shift_chain (count base cutoff : Nat) (slot amount outputSlot : Usize)
    (typeRoom : base + count ≤ 30) (scalarRoom : cutoff + count ≤ 254)
    (leaf : belle.term.Tree.shift (variableTree slot (chainFormula base))
      (small (cutoff + count)) amount = ok (.Ok (variableTree outputSlot (chainFormula base)))) :
    belle.term.Tree.shift (chainTree count base slot) (small cutoff) amount =
      ok (.Ok (chainTree count base outputSlot)) := by
  induction count generalizing cutoff with
  | zero => simpa only [chainTree, Nat.add_zero] using leaf
  | succ count ih =>
    rw [belle.term.Tree.shift]
    simp only [chainTree, belle.term.Tree.node]
    have advanced : small cutoff + 1#usize = ok (small (cutoff + 1)) := by
      simpa only [small_one] using small_add cutoff 1 (by omega)
    have child := ih (cutoff + 1) (by omega) (by omega)
      (by simpa only [Nat.add_assoc, Nat.add_comm 1 count] using leaf)
    simp only [advanced, child, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    exact chain_tree_introduce count base outputSlot (by omega)

private def outerScope : List belle.formula.Formula := List.replicate 16 p
private def largeArgumentStart : belle.term.Term :=
  chainTerm 15 0 0 (small 15) outerScope (by decide)
private def largeArgument : belle.term.Term :=
  chainTerm 0 15 0 (small 15) outerScope (by decide)
private def largeBodyStart : belle.term.Term :=
  chainTerm 15 0 15 (small 15) (chainFormula 15 :: outerScope) (by decide)
private def largeBody : belle.term.Term :=
  chainTerm 0 15 15 (small 15) (chainFormula 15 :: outerScope) (by decide)
private def largeResult : belle.term.Term := ⟨largeArgument.scope, chainTree 30 0 (small 30)⟩

private theorem shift_large_argument : belle.term.Tree.shift largeArgument.tree 0#usize (small 15) =
    ok (.Ok (chainTree 15 0 (small 30))) := by
  rw [← small_zero]
  apply shift_chain 15 0 0 (small 15) (small 15) (small 30) (by decide) (by decide)
  rw [belle.term.Tree.shift]
  simp only [variableTree, belle.term.Tree.node, belle.term.Tree.conclusion,
    show ¬small 15 < small 15 from lt_irrefl _, ite_false,
    small_add 15 15 (by decide), KernelTransport.formula_clone_exact,
    belle.term.Tree.variable, bind_tc_ok]

private theorem replace_large_body (count binder : Nat) (positions : binder + count = 15) :
    belle.term.Tree.replace (chainTree count 15 (small 15)) (small binder) largeArgument.tree =
      ok (.Ok (chainTree (count + 15) 0 (small 30))) := by
  induction count generalizing binder with
  | zero =>
    have same : binder = 15 := by omega
    subst binder
    rw [belle.term.Tree.replace]
    simp only [chainTree, variableTree, belle.term.Tree.node, ite_true]
    exact shift_large_argument
  | succ count ih =>
    rw [show chainTree (count + 1) 15 (small 15) =
      .mk (.Introduce p (chainTree count 15 (small 15)))
        (chainFormula (15 + (count + 1))) (small (count + 2)) (small (count + 2)) from rfl]
    rw [belle.term.Tree.replace]
    simp only [belle.term.Tree.node]
    have advanced : small binder + 1#usize = ok (small (binder + 1)) := by
      simpa only [small_one] using small_add binder 1 (by omega)
    simp only [advanced, ih (binder + 1) (by omega), bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    have introduced := chain_tree_introduce (count + 15) 0 (small 30) (by omega)
    simpa only [show count + 15 + 1 = count + 1 + 15 from by omega] using introduced

private theorem chain_leaf_typed {scope : List belle.formula.Formula} (count base : Nat) (slot : Usize)
    (typed : TreeTyping scope (chainTree count base slot)) :
    TreeTyping (List.replicate count p ++ scope) (variableTree slot (chainFormula base)) := by
  induction count generalizing scope with
  | zero => exact typed
  | succ count ih =>
    cases typed with
    | introduce child admitted cached =>
      have leaf := ih child
      simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using leaf

/-- The result scope has sixteen slots while two fifteen-binder layers give the
actually substituted leaf a forty-six-slot context. No internal scope cap is used. -/
theorem instantiate_internal_context_46 :
    belle.term.Term.variable largeArgumentStart.scope (small 15) = ok (.Ok largeArgumentStart) ∧
    introduceMany 15 largeArgumentStart = ok (.Ok largeArgument) ∧
    belle.term.Term.variable largeBodyStart.scope (small 15) = ok (.Ok largeBodyStart) ∧
    introduceMany 15 largeBodyStart = ok (.Ok largeBody) ∧
    belle.term.Term.instantiate largeBody largeArgument = ok (.Ok largeResult) ∧
    Typed largeResult ∧ largeResult.scope.val.length = 16 ∧
    TreeTyping (List.replicate 46 p) (variableTree (small 30) p) ∧ 32 < 46 := by
  have argumentVariable : belle.term.Term.variable largeArgumentStart.scope (small 15) =
      ok (.Ok largeArgumentStart) := by
    have within : (small 15).val < largeArgumentStart.scope.val.length := by
      rw [small_value 15 (by decide)]; decide
    exact variable_run _ _ p (by decide) within
      (by simp [largeArgumentStart, chainTerm, outerScope, small_value 15 (by decide)])
  have bodyVariable : belle.term.Term.variable largeBodyStart.scope (small 15) =
      ok (.Ok largeBodyStart) := by
    have within : (small 15).val < largeBodyStart.scope.val.length := by
      rw [small_value 15 (by decide)]; decide
    exact variable_run _ _ (chainFormula 15) (by decide) within
      (by simp [largeBodyStart, chainTerm, outerScope, small_value 15 (by decide)])
  have argumentCalls : introduceMany 15 largeArgumentStart = ok (.Ok largeArgument) :=
    construct_chain 15 15 0 (small 15) outerScope (by decide) (by decide) (by decide)
  have bodyCalls : introduceMany 15 largeBodyStart = ok (.Ok largeBody) :=
    construct_chain 15 15 15 (small 15) (chainFormula 15 :: outerScope)
      (by decide) (by decide) (by decide)
  have instantiated : belle.term.Term.instantiate largeBody largeArgument = ok (.Ok largeResult) := by
    apply instantiate_term_run _ _ _
    · simp [largeBody, largeArgument, chainTerm, (chain_tree_fields 15 0 (small 15)).2.2]
    · simpa only [largeBody, chainTerm, small_zero] using replace_large_body 15 0 rfl
  have argumentAdmission : ScopeAdmitted largeArgumentStart.scope.val := by
    intro proposition member
    have same : proposition = p := by
      simpa [largeArgumentStart, chainTerm, outerScope, List.mem_replicate] using member
    subst proposition
    exact p_admitted
  have bodyAdmission : ScopeAdmitted largeBodyStart.scope.val := by
    intro proposition member
    have alternatives : proposition = p ∨ proposition = chainFormula 15 := by
      simpa [largeBodyStart, chainTerm, outerScope, List.mem_replicate, or_comm, or_left_comm,
        or_assoc] using member
    rcases alternatives with same | same
    · subst proposition; exact p_admitted
    · subst proposition; exact chain_formula_admitted 15 (by decide)
  have argumentTyped := introduce_many_typed 15 largeArgumentStart largeArgument
    (variable_typed _ _ _ argumentAdmission argumentVariable) argumentCalls
  have bodyTyped := introduce_many_typed 15 largeBodyStart largeBody
    (variable_typed _ _ _ bodyAdmission bodyVariable) bodyCalls
  have resultTyped := (instantiate_typed largeBody largeArgument largeResult bodyTyped argumentTyped instantiated).1
  refine ⟨argumentVariable, argumentCalls, bodyVariable, bodyCalls, instantiated, resultTyped, rfl, ?_, by decide⟩
  have leaf := chain_leaf_typed 30 0 (small 30) resultTyped.tree
  simpa only [largeResult, largeArgument, chainTerm, chainFormula, outerScope,
    List.replicate_zero, List.nil_append, ← List.replicate_add] using leaf

private def equalScope : Slice belle.formula.Formula := ⟨[p, p], by scalar_tac⟩
private def singleScope : Slice belle.formula.Formula := ⟨[p], by scalar_tac⟩
private def identityStart : belle.term.Term := ⟨equalScope, variableTree 0#usize p⟩
private def identityTerm : belle.term.Term := ⟨singleScope, chainTree 1 0 0#usize⟩
private def freeP : belle.term.Term := ⟨singleScope, variableTree 0#usize p⟩
private def redexTree (freeSlot : Usize) : belle.term.Tree :=
  .mk (.Eliminate identityTerm.tree (variableTree freeSlot p)) p 4#usize 3#usize
private def redexTerm : belle.term.Term := ⟨singleScope, redexTree 0#usize⟩
private def equalFirst : belle.term.Term := ⟨equalScope, variableTree 0#usize p⟩
private def equalSecond : belle.term.Term := ⟨equalScope, variableTree 1#usize p⟩

private theorem redex_tree_run (freeSlot : Usize) :
    belle.term.Tree.eliminate identityTerm.tree (variableTree freeSlot p) =
      ok (.Ok (redexTree freeSlot)) := by
  have implication : (chainTree 1 0 0#usize).conclusion =
      .mk (.Implication p p) 3#usize 2#usize := rfl
  have applied : belle.formula.Formula.apply (chainTree 1 0 0#usize).conclusion p = ok (.Ok p) := by
    rw [implication, belle.formula.Formula.apply]
    simp only [belle.formula.Formula.node, same_tree_exact, decide_true, bind_tc_ok,
      ite_true, KernelTransport.copy_tree_exact]
  rw [belle.term.Tree.eliminate]
  simp only [identityTerm]
  rw [(chain_tree_fields 1 0 0#usize).1, (chain_tree_fields 1 0 0#usize).2.1,
    show (variableTree freeSlot p).conclusion = p from rfl, applied,
    show (variableTree freeSlot p).nodes = 1#usize from rfl,
    show (variableTree freeSlot p).depth = 1#usize from rfl]
  have two : small 2 = 2#usize := rfl
  simp only [two,
    add_run 2#usize 1#usize 3#usize (by scalar_tac) (by scalar_tac),
    add_run 3#usize 1#usize 4#usize (by scalar_tac) (by scalar_tac),
    add_run 1#usize 2#usize 3#usize (by scalar_tac) (by scalar_tac),
    show (2#usize : Usize) ≥ 1#usize from by decide, ite_true, bind_tc_ok,
    belle.term.check_size, belle.term.MAX_NODES, belle.term.MAX_DEPTH,
    show ¬(4#usize : Usize) > 255#usize from by decide,
    show ¬(3#usize : Usize) > 32#usize from by decide, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

private theorem redex_constructed :
    belle.term.Term.variable equalScope 0#usize = ok (.Ok identityStart) ∧
    belle.term.Term.introduce identityStart = ok (.Ok identityTerm) ∧
    belle.term.Term.variable singleScope 0#usize = ok (.Ok freeP) ∧
    belle.term.Term.eliminate identityTerm freeP = ok (.Ok redexTerm) ∧ Typed redexTerm := by
  have first := variable_run equalScope 0#usize p (by decide) (by decide) rfl
  have introduction : belle.term.Term.introduce identityStart = ok (.Ok identityTerm) :=
    introduce_term_run identityStart singleScope p identityTerm.tree rfl
      (by simpa only [identityStart, identityTerm, chainTree, chainFormula] using
        chain_tree_introduce 0 0 0#usize (by decide))
  have free := variable_run singleScope 0#usize p (by decide) (by decide) rfl
  have application : belle.term.Term.eliminate identityTerm freeP = ok (.Ok redexTerm) :=
    eliminate_run _ _ _ rfl (redex_tree_run 0#usize)
  have equalAdmission : ScopeAdmitted equalScope.val := by simpa [ScopeAdmitted, equalScope] using p_admitted
  have singleAdmission : ScopeAdmitted singleScope.val := by simpa [ScopeAdmitted, singleScope] using p_admitted
  exact ⟨first, introduction, free, application, eliminate_typed _ _ _
    (introduce_typed _ _ (variable_typed _ _ _ equalAdmission first) introduction)
    (variable_typed _ _ _ singleAdmission free) application⟩

/-- Two equal formulas still occupy distinct slots: replacement uses the first
position and lowers the surviving second position without replacing it. -/
theorem instantiate_equal_formula_positions :
    belle.term.Term.variable equalScope 0#usize = ok (.Ok equalFirst) ∧
    belle.term.Term.variable equalScope 1#usize = ok (.Ok equalSecond) ∧
    belle.term.Term.instantiate equalFirst redexTerm = ok (.Ok redexTerm) ∧
    belle.term.Term.instantiate equalSecond redexTerm = ok (.Ok freeP) ∧
    Typed redexTerm ∧ Typed freeP ∧ redexTerm.tree ≠ freeP.tree ∧
    redexTerm.tree.conclusion = freeP.tree.conclusion := by
  have first := variable_run equalScope 0#usize p (by decide) (by decide) rfl
  have second := variable_run equalScope 1#usize p (by decide) (by decide) rfl
  have shifted : belle.term.Tree.shift redexTerm.tree 0#usize 0#usize = ok (.Ok redexTerm.tree) := by
    rw [belle.term.Tree.shift]
    simp only [redexTerm, redexTree, belle.term.Tree.node]
    have boundShift : belle.term.Tree.shift (variableTree 0#usize p) 1#usize 0#usize =
        ok (.Ok (variableTree 0#usize p)) := by
      rw [belle.term.Tree.shift]
      simp only [variableTree, belle.term.Tree.node, belle.term.Tree.conclusion,
        show (0#usize : Usize) < 1#usize from by decide, ite_true,
        KernelTransport.formula_clone_exact, bind_tc_ok, belle.term.Tree.variable]
    have identityShift := shift_chain 1 0 0 0#usize 0#usize 0#usize (by decide) (by decide)
      (by simpa only [Nat.zero_add, small_one, chainFormula] using boundShift)
    simp only [small_zero] at identityShift
    simp only [identityTerm, identityShift, shift_variable_zero,
      bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    exact redex_tree_run 0#usize
  have replaceFirst : belle.term.Tree.replace equalFirst.tree 0#usize redexTerm.tree =
      ok (.Ok redexTerm.tree) := by
    rw [belle.term.Tree.replace]
    simp only [equalFirst, variableTree, belle.term.Tree.node, ite_true, shifted]
  have replaceSecond : belle.term.Tree.replace equalSecond.tree 0#usize redexTerm.tree =
      ok (.Ok freeP.tree) := by
    rw [belle.term.Tree.replace]
    simp only [equalSecond, variableTree, belle.term.Tree.node, belle.term.Tree.conclusion,
      show (1#usize : Usize) ≠ 0#usize from by decide,
      show ¬(1#usize : Usize) < 0#usize from by decide, ite_false,
      sub_run 1#usize 1#usize 0#usize (by scalar_tac) (by scalar_tac),
      KernelTransport.formula_clone_exact, bind_tc_ok, belle.term.Tree.variable]
    rfl
  have replacedFirst : belle.term.Term.instantiate equalFirst redexTerm = ok (.Ok redexTerm) :=
    instantiate_term_run _ _ _ rfl replaceFirst
  have replacedSecond : belle.term.Term.instantiate equalSecond redexTerm = ok (.Ok freeP) :=
    instantiate_term_run _ _ _ rfl replaceSecond
  have admission : ScopeAdmitted equalScope.val := by simpa [ScopeAdmitted, equalScope] using p_admitted
  have redexTyped := redex_constructed.2.2.2.2
  refine ⟨first, second, replacedFirst, replacedSecond, redexTyped,
    (instantiate_typed _ _ _ (variable_typed _ _ _ admission second) redexTyped replacedSecond).1, ?_, rfl⟩
  intro same
  have nodes := congrArg belle.term.Tree.node same
  cases nodes

private def qToP : belle.formula.Formula := .mk (.Implication q p) 3#usize 2#usize
private def nestedStart : belle.term.Term :=
  ⟨⟨[q, p, p], by scalar_tac⟩, variableTree 1#usize p⟩
private def nestedBody : belle.term.Term :=
  ⟨equalScope, .mk (.Introduce q nestedStart.tree) qToP 2#usize 2#usize⟩
private def nestedResult : belle.term.Term :=
  ⟨singleScope, .mk (.Introduce q (redexTree 1#usize)) qToP 5#usize 4#usize⟩

private theorem q_implies_p : q.implies p = ok (.Ok qToP) := by
  rw [belle.formula.Formula.implies]
  simp only [q, p, belle.formula.Formula.nodes, belle.formula.Formula.depth,
    add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac),
    add_run 2#usize 1#usize 3#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
    show (1#usize : Usize) ≥ 1#usize from by decide, ite_true,
    belle.formula.MAX_NODES, belle.formula.MAX_DEPTH,
    show ¬(3#usize : Usize) > 255#usize from by decide,
    show ¬(2#usize : Usize) > 32#usize from by decide, ite_false,
    KernelTransport.formula_clone_exact]
  rfl

private theorem introduce_q_p (body : belle.term.Tree) (nodes depth : Usize)
    (conclusion : body.conclusion = p)
    (nodeRun : body.nodes + 1#usize = ok nodes) (depthRun : body.depth + 1#usize = ok depth)
    (nodeBound : ¬nodes > belle.term.MAX_NODES) (depthBound : ¬depth > belle.term.MAX_DEPTH) :
    belle.term.Tree.introduce q body = ok (.Ok (.mk (.Introduce q body) qToP nodes depth)) := by
  rw [belle.term.Tree.introduce]
  simp only [nodeRun, depthRun, bind_tc_ok, belle.term.check_size, nodeBound, depthBound,
    ite_false, core.result.Result.Insts.CoreOpsTry.branch, conclusion, q_implies_p,
    KernelTransport.formula_clone_exact]

/-- Substitution crosses the body's binder and the argument's own binder. Its
bound zero stays zero while its free zero becomes one beneath the body binder. -/
theorem instantiate_nested_binders :
    belle.term.Term.variable nestedStart.scope 1#usize = ok (.Ok nestedStart) ∧
    belle.term.Term.introduce nestedStart = ok (.Ok nestedBody) ∧
    belle.term.Term.instantiate nestedBody redexTerm = ok (.Ok nestedResult) ∧
    Typed nestedBody ∧ Typed nestedResult ∧ nestedResult.tree.conclusion = nestedBody.tree.conclusion ∧
    nestedResult.tree.node = .Introduce q (redexTree 1#usize) ∧
    (redexTree 1#usize).node = .Eliminate identityTerm.tree (variableTree 1#usize p) ∧
    identityTerm.tree.node = .Introduce p (variableTree 0#usize p) := by
  have leafRun := variable_run nestedStart.scope 1#usize p (by decide) (by decide) rfl
  have introduced : belle.term.Term.introduce nestedStart = ok (.Ok nestedBody) := by
    apply introduce_term_run _ _ q _ rfl
    exact introduce_q_p _ 2#usize 2#usize rfl
      (add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac))
      (add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac)) (by rw [belle.term.MAX_NODES]; decide) (by rw [belle.term.MAX_DEPTH]; decide)
  have boundShift : belle.term.Tree.shift (variableTree 0#usize p) 1#usize 1#usize =
      ok (.Ok (variableTree 0#usize p)) := by
    rw [belle.term.Tree.shift]
    simp only [variableTree, belle.term.Tree.node, belle.term.Tree.conclusion,
      show (0#usize : Usize) < 1#usize from by decide, ite_true,
      KernelTransport.formula_clone_exact, bind_tc_ok, belle.term.Tree.variable]
  have identityShift := shift_chain 1 0 0 0#usize 1#usize 0#usize (by decide) (by decide)
    (by simpa only [Nat.zero_add, small_one, chainFormula] using boundShift)
  simp only [small_zero] at identityShift
  have freeShift : belle.term.Tree.shift (variableTree 0#usize p) 0#usize 1#usize =
      ok (.Ok (variableTree 1#usize p)) := by
    rw [belle.term.Tree.shift]
    simp only [variableTree, belle.term.Tree.node, belle.term.Tree.conclusion,
      show ¬(0#usize : Usize) < 0#usize from by decide, ite_false,
      add_run 0#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac),
      KernelTransport.formula_clone_exact, bind_tc_ok, belle.term.Tree.variable]
  have shifted : belle.term.Tree.shift redexTerm.tree 0#usize 1#usize = ok (.Ok (redexTree 1#usize)) := by
    rw [belle.term.Tree.shift]
    simp only [redexTerm, redexTree, belle.term.Tree.node, identityTerm, identityShift,
      freeShift, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    exact redex_tree_run 1#usize
  have child : belle.term.Tree.replace nestedStart.tree 1#usize redexTerm.tree =
      ok (.Ok (redexTree 1#usize)) := by
    rw [belle.term.Tree.replace]
    simp only [nestedStart, variableTree, belle.term.Tree.node, ite_true, shifted]
  have replaced : belle.term.Tree.replace nestedBody.tree 0#usize redexTerm.tree =
      ok (.Ok nestedResult.tree) := by
    rw [belle.term.Tree.replace]
    simp only [nestedBody, belle.term.Tree.node,
      add_run 0#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac), child,
      bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    exact introduce_q_p _ 5#usize 4#usize rfl
      (add_run 4#usize 1#usize 5#usize (by scalar_tac) (by scalar_tac))
      (add_run 3#usize 1#usize 4#usize (by scalar_tac) (by scalar_tac)) (by rw [belle.term.MAX_NODES]; decide) (by rw [belle.term.MAX_DEPTH]; decide)
  have instantiated : belle.term.Term.instantiate nestedBody redexTerm = ok (.Ok nestedResult) :=
    instantiate_term_run _ _ _ rfl replaced
  have admission : ScopeAdmitted nestedStart.scope.val := by
    simpa [ScopeAdmitted, nestedStart] using ⟨q_admitted, p_admitted⟩
  have bodyTyped := introduce_typed _ _ (variable_typed _ _ _ admission leafRun) introduced
  have resultTyped := (instantiate_typed _ _ _ bodyTyped redex_constructed.2.2.2.2 instantiated).1
  exact ⟨leafRun, introduced, instantiated, bodyTyped, resultTyped, rfl, rfl, rfl, rfl⟩

private def unadmittedHead : belle.formula.Formula := .mk (.Atom "P") 0#usize 1#usize
private def unusedHeadSource : belle.term.Term :=
  ⟨⟨[unadmittedHead, p], by scalar_tac⟩, variableTree 1#usize p⟩
private def unusedHeadResult : belle.term.Term :=
  ⟨singleScope, .mk (.Introduce unadmittedHead unusedHeadSource.tree)
    (.mk (.Implication unadmittedHead p) 2#usize 2#usize) 2#usize 2#usize⟩

/-- A raw unadmitted unused head is accepted by the captured calls but becomes
an unadmitted introduction domain. TreeTyping alone is insufficient at this boundary. -/
theorem unused_unadmitted_head_necessity :
    belle.term.Term.variable unusedHeadSource.scope 1#usize = ok (.Ok unusedHeadSource) ∧
    TreeTyping unusedHeadSource.scope.val unusedHeadSource.tree ∧
    ¬ScopeAdmitted unusedHeadSource.scope.val ∧
    belle.term.Term.introduce unusedHeadSource = ok (.Ok unusedHeadResult) ∧
    ¬TreeTyping unusedHeadResult.scope.val unusedHeadResult.tree := by
  have rejected : ¬Admitted unadmittedHead := by
    intro admitted
    have same := admitted_atom_nodes "P" 0#usize 1#usize admitted
    exact (show (0#usize : Usize) ≠ 1#usize from by decide) same
  have implies : unadmittedHead.implies p =
      ok (.Ok (.mk (.Implication unadmittedHead p) 2#usize 2#usize)) := by
    rw [belle.formula.Formula.implies]
    simp only [unadmittedHead, p, belle.formula.Formula.nodes, belle.formula.Formula.depth,
      add_run 1#usize 0#usize 1#usize (by scalar_tac) (by scalar_tac),
      add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
      show (1#usize : Usize) ≥ 1#usize from by decide, ite_true,
      belle.formula.MAX_NODES, belle.formula.MAX_DEPTH,
      show ¬(2#usize : Usize) > 255#usize from by decide,
      show ¬(2#usize : Usize) > 32#usize from by decide, ite_false,
      KernelTransport.formula_clone_exact]
  have treeRun : belle.term.Tree.introduce unadmittedHead unusedHeadSource.tree =
      ok (.Ok unusedHeadResult.tree) := by
    rw [belle.term.Tree.introduce]
    simp only [unusedHeadSource, variableTree, belle.term.Tree.nodes, belle.term.Tree.depth,
      belle.term.Tree.conclusion,
      add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
      belle.term.check_size, belle.term.MAX_NODES, belle.term.MAX_DEPTH,
      show ¬(2#usize : Usize) > 255#usize from by decide,
      show ¬(2#usize : Usize) > 32#usize from by decide, ite_false,
      core.result.Result.Insts.CoreOpsTry.branch, implies, KernelTransport.formula_clone_exact]
    rfl
  refine ⟨variable_run _ _ p (by decide) (by decide) rfl, .hypothesis rfl p_admitted,
    ?_, introduce_term_run _ _ unadmittedHead _ rfl treeRun, ?_⟩
  · intro admission
    exact rejected (admission unadmittedHead (by simp [unusedHeadSource]))
  · intro typed
    cases typed with
    | introduce child admitted cached => exact rejected admitted

/-- The concrete source carrier has captured constructor returns and discharged
typing. Kernel provenance includes canonical inference/validity; scope containment does not
assert a general used-slot or erasure-totality invariant. -/
theorem chain_erasure_packet :
    Erased source.scope.val source.tree chain ∧
    substituted.scope.val = [p, qToR, pToQ] ∧ substituted.tree.conclusion = r ∧
    source.scope.val = [qToR, pToQ] ∧ source.tree.conclusion = pToR ∧
    chain.hypotheses.val = source.scope.val ∧ chain.conclusion = source.tree.conclusion :=
  ⟨term_returned source chain source_typed chain_erase_returned, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem p_resolved : Resolved _root_.Belle.NamedFormula.Primitives.deref names
    (decoded p) (.atom (0 : Fin 3)) 2 := by
  simp only [p, decoded_atom]
  exact Resolved.atom (names := names) "P" (0 : Fin 3) rfl

private theorem q_resolved : Resolved _root_.Belle.NamedFormula.Primitives.deref names
    (decoded q) (.atom (1 : Fin 3)) 3 := by
  simp only [q, decoded_atom]
  exact Resolved.atom (names := names) "Q" (1 : Fin 3) rfl

private theorem r_resolved : Resolved _root_.Belle.NamedFormula.Primitives.deref names
    (decoded r) (.atom (2 : Fin 3)) 4 := by
  simp only [r, decoded_atom]
  exact Resolved.atom (names := names) "R" (2 : Fin 3) rfl

private theorem chain_inputs : ResolvedFormulas _root_.Belle.NamedFormula.Primitives.deref
    vocabulary.names chain.hypotheses.val targets := by
  refine .cons ⟨qToR_admitted, 8, ?_⟩ (.cons ⟨pToQ_admitted, 6, ?_⟩ .nil)
  · simp only [vocabulary, qToR, decoded_implication]
    exact Resolved.implication q_resolved r_resolved
  · simp only [vocabulary, pToQ, decoded_implication]
    exact Resolved.implication p_resolved q_resolved

private theorem chain_conclusion_resolved : Resolved _root_.Belle.NamedFormula.Primitives.deref
    vocabulary.names (decoded chain.conclusion) conclusion 7 := by
  simp only [vocabulary, chain, pToR, conclusion, decoded_implication]
  exact Resolved.implication p_resolved r_resolved

/-- The history of the actually erased theorem supplies forcing of the exact
emitted conclusion, conditional on its actual emitted hypothesis roots. -/
theorem chain_erased_forcing {W : Type u} [Preorder W] :
    ∃ association : Erased source.scope.val source.tree chain,
      ∃ verified : TheoremInterpretation chain vocabulary storage after limits targets conclusion owner,
        ∀ (model : MinervaOrder.Intuitionistic.Model W (Fin 3)) (world : W),
          (∀ root ∈ owner.roots.val, ∀ bound : root.val < owner.formula.nodes.val.length,
            model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
              le_rfl).formulas ⟨root.val, bound⟩)) →
          model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
            le_rfl).formulas ⟨owner.formula.nodes.val.length - 1, by have := verified.nonempty; omega⟩) :=
  interpret_erased_forcing source chain source_typed chain_erase_returned vocabulary storage after limits
    targets conclusion 7 owner (by decide) chain_inputs chain_conclusion_resolved chain_interpret_actual

/-- The actual erasure return enters the same returned-buffer refusal/retry
sequence; the excess two-node tail survives both results. -/
theorem chain_refusal_retry :
    (do
      let erased ← belle.term.Term.erase source
      let (refused, returned) ← belle.interpretation.Subject.interpret (.Theorem erased)
        vocabulary storage { limits with work := 29#usize }
      let (success, final) ← belle.interpretation.Subject.interpret (.Theorem erased) vocabulary returned limits
      ok (refused, returned, success, final)) =
        ok (.Err (.Refused (.Budget .Work)), after, .Ok owner, after) ∧
    after.val.drop 9 = storage.val.drop 9 := by
  constructor
  · rw [chain_erase_returned]
    simp only [bind_tc_ok]
    exact chain_refusal_retry_actual
  · exact chain_excess_tail_preserved

def refusedRaw : belle.term.Term :=
  ⟨⟨[p, q], by scalar_tac⟩,
    .mk (.Eliminate (variableTree 0#usize p) (variableTree 1#usize q)) r 3#usize 2#usize⟩

/-- This raw generated record applies an atom as a function. Its complete inner
refusal becomes public-erasure panic; no native constructor reachability is claimed. -/
theorem raw_tree_refusal :
    belle.term.Tree.erase refusedRaw.tree = ok (.Err .NotImplication) ∧
    belle.term.Term.erase refusedRaw = fail .panic := by
  have refused : belle.term.Tree.erase refusedRaw.tree = ok (.Err .NotImplication) := by
    change belle.term.Tree.erase (.mk (.Eliminate (variableTree 0#usize p) (variableTree 1#usize q)) r 3#usize 2#usize) = _
    rw [eliminate_result]
    have assumeQ : belle.kernel.Theorem.assume q = ok ⟨⟨[q], by scalar_tac⟩, q⟩ := by
      simp only [belle.kernel.Theorem.assume, KernelTransport.formula_clone_exact, bind_tc_ok]
      rfl
    rw [erase_variable_run _ _ _ chain_rule_returns.2.2.1,
      erase_variable_run _ _ _ assumeQ]
    simp only [bind_tc_ok, belle.kernel.Theorem.eliminate, assumedP, p,
      belle.formula.Formula.apply, belle.formula.Formula.node]
  refine ⟨refused, ?_⟩
  rw [term_result, refused]
  rfl

end
end Minerva.Verification.Belle.NamedFormula.TermErasureExamples

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasureExamples.chain_constructor_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasureExamples.chain_constructor_returns

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasureExamples.chain_erase_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasureExamples.chain_erase_returned

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasureExamples.chain_erasure_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasureExamples.chain_erasure_packet

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasureExamples.chain_erased_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasureExamples.chain_erased_forcing

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasureExamples.chain_refusal_retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasureExamples.chain_refusal_retry

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasureExamples.raw_tree_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasureExamples.raw_tree_refusal

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasureExamples.chain_constructor_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasureExamples.chain_constructor_typed

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasureExamples.instantiate_internal_context_46' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasureExamples.instantiate_internal_context_46

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasureExamples.instantiate_equal_formula_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasureExamples.instantiate_equal_formula_positions

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasureExamples.instantiate_nested_binders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasureExamples.instantiate_nested_binders

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasureExamples.unused_unadmitted_head_necessity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasureExamples.unused_unadmitted_head_necessity

import Vav.IndexedGrowth
import Vav.Contract

/-! Exact growth and fresh-source provenance at the extracted Boolean representation. -/

namespace Vav

open Aeneas Aeneas.Std Result vav_core

def targetDepth : core.Term → Nat
  | .Literal _ | .Parameter _ => 1
  | .Choose condition yes no =>
      1 + max (targetDepth condition) (max (targetDepth yes) (targetDepth no))

def sourceDepth : core.Expression → Nat
  | .Literal _ | .Parameter _ => 1
  | .Not value => 1 + sourceDepth value
  | .And left right | .Or left right => 1 + max (sourceDepth left) (sourceDepth right)
  | .If condition yes no =>
      1 + max (sourceDepth condition) (max (sourceDepth yes) (sourceDepth no))

theorem Indexed.Encodes.depth_eq {arity : Nat} {term : core.Term}
    {indexed : Indexed.Term arity} (encoding : Indexed.Encodes term indexed) :
    indexed.measure.depth = targetDepth term := by
  induction encoding with
  | literal | parameter => rfl
  | conditional _ _ _ ihc ihy ihn =>
      simp only [Indexed.Term.measure, Indexed.Term.measureWith, Indexed.Size.branch,
        targetDepth] at *
      rw [ihc, ihy, ihn]

/-- Quotation creates a source subject; it does not recover original syntax. -/
def quoteTarget : core.Term → core.Expression
  | .Literal value => .Literal value
  | .Parameter index => .Parameter index
  | .Choose condition yes no =>
      .If (quoteTarget condition) (quoteTarget yes) (quoteTarget no)

theorem lower_quoteTarget (term : core.Term) : core.lower (quoteTarget term) = ok term := by
  induction term with
  | Literal | Parameter => simp only [quoteTarget, core.lower]
  | Choose condition yes no ihc ihy ihn =>
      simp only [quoteTarget, core.lower, ihc, ihy, ihn, bind_tc_ok]

theorem quoteTarget_scoped (arity : Nat) (term : core.Term) :
    sourceScoped arity (quoteTarget term) ↔ targetScoped arity term := by
  induction term with
  | Literal | Parameter => rfl
  | Choose condition yes no ihc ihy ihn =>
      simp only [quoteTarget, sourceScoped, targetScoped, ihc, ihy, ihn]

theorem quoteTarget_nodes (term : core.Term) :
    sourceNodes (quoteTarget term) = targetNodes term := by
  induction term with
  | Literal | Parameter => rfl
  | Choose condition yes no ihc ihy ihn =>
      simp only [quoteTarget, sourceNodes, targetNodes, ihc, ihy, ihn]

theorem quoteTarget_depth (term : core.Term) :
    sourceDepth (quoteTarget term) = targetDepth term := by
  induction term with
  | Literal | Parameter => rfl
  | Choose condition yes no ihc ihy ihn =>
      simp only [quoteTarget, sourceDepth, targetDepth, ihc, ihy, ihn]

theorem quoteTarget_meaning (term : core.Term) (inputs : Nat → Bool) :
    sourceMeaning (quoteTarget term) inputs = targetMeaning term inputs := by
  induction term with
  | Literal | Parameter => rfl
  | Choose condition yes no ihc ihy ihn =>
      simp only [quoteTarget, sourceMeaning, targetMeaning, ihc, ihy, ihn]

/-- The checker must accept the actual output bytes, independently of quotation. -/
def CheckedLowering.ofQuotedTarget (scope : Fin 9) (term : core.Term)
    (arity : Usize) (bytes : Slice U8) (inScope : targetScoped scope.val term)
    (accepted : check.validate term
      (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) arity bytes = ok (.Ok ())) :
    CheckedLowering (quoteTarget term) scope term arity bytes :=
  .ofResults _ _ _ _ _ ((quoteTarget_scoped scope.val term).mpr inScope)
    (lower_quoteTarget term) accepted

theorem CheckedLowering.ofQuotedTarget_indexed (scope : Fin 9) (term : core.Term)
    (arity : Usize) (bytes : Slice U8) (inScope : targetScoped scope.val term)
    (accepted : check.validate term
      (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) arity bytes = ok (.Ok ()))
    (indexed : Indexed.Term arity.val) (encoding : Indexed.Encodes term indexed) :
    (ofQuotedTarget scope term arity bytes inScope accepted).indexed = indexed :=
  (ofQuotedTarget scope term arity bytes inScope accepted).encodes.unique encoding

namespace Indexed

/-- Slot zero costs one node; replacement measurements account for every occurrence. -/
theorem lifted_output_bounds_iff {source target : Nat} (σ : Substitution source target)
    (condition : Term (source + 1)) (output : core.Term)
    (encoding : Encodes output (condition.substitute σ.lift)) (nodesBound depthBound : Nat) :
    (targetNodes output ≤ nodesBound ∧ targetDepth output ≤ depthBound) ↔
      ((condition.measureWith (Fin.cases Size.leaf (fun slot => (σ slot).measure))).nodes ≤
        nodesBound ∧
       (condition.measureWith (Fin.cases Size.leaf (fun slot => (σ slot).measure))).depth ≤
        depthBound) := by
  rw [← encoding.nodes_eq, ← encoding.depth_eq, ← measure_nodes, measure_lifted_substitute]

theorem lifted_output_nodes_le {source target : Nat} (σ : Substitution source target)
    (condition : Term (source + 1)) (original output : core.Term)
    (inputEncoding : Encodes original condition)
    (outputEncoding : Encodes output (condition.substitute σ.lift))
    (bound : Nat) (positive : 0 < bound) (bounded : ∀ slot, nodes (σ slot) ≤ bound) :
    targetNodes output ≤ targetNodes original * bound := by
  rw [← outputEncoding.nodes_eq, ← inputEncoding.nodes_eq]
  exact lifted_nodes_le σ condition bound positive bounded

theorem lifted_output_depth_le {source target : Nat} (σ : Substitution source target)
    (condition : Term (source + 1)) (original output : core.Term)
    (inputEncoding : Encodes original condition)
    (outputEncoding : Encodes output (condition.substitute σ.lift))
    (bound : Nat) (positive : 0 < bound)
    (bounded : ∀ slot, (σ slot).measure.depth ≤ bound) :
    targetDepth output + 1 ≤ targetDepth original + bound := by
  rw [← outputEncoding.depth_eq, ← inputEncoding.depth_eq]
  exact lifted_depth_le σ condition bound positive bounded

theorem quoted_lifted_meaning {source target : Nat} (σ : Substitution source target)
    (condition : Term (source + 1)) (output : core.Term)
    (encoding : Encodes output (condition.substitute σ.lift))
    (values : Env target) (witness : Bool) :
    sourceMeaning (quoteTarget output) (Env.numbered (arity := target + 1) (witness, values)) =
      eval condition (witness, σ.inputs values) := by
  rw [quoteTarget_meaning,
    meaning_corresponds encoding (Env.numbered_agree (arity := target + 1) (witness, values)),
    eval_substitute, inputs_lift]

end Indexed
end Vav

/-- info: 'Vav.targetDepth' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.targetDepth

/-- info: 'Vav.sourceDepth' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.sourceDepth

/-- info: 'Vav.Indexed.Encodes.depth_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.Encodes.depth_eq

/-- info: 'Vav.quoteTarget' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.quoteTarget

/-- info: 'Vav.lower_quoteTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.lower_quoteTarget

/-- info: 'Vav.quoteTarget_scoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.quoteTarget_scoped

/-- info: 'Vav.quoteTarget_nodes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.quoteTarget_nodes

/-- info: 'Vav.quoteTarget_depth' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.quoteTarget_depth

/-- info: 'Vav.quoteTarget_meaning' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.quoteTarget_meaning

/-- info: 'Vav.CheckedLowering.ofQuotedTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.ofQuotedTarget

/-- info: 'Vav.CheckedLowering.ofQuotedTarget_indexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.ofQuotedTarget_indexed

/-- info: 'Vav.Indexed.lifted_output_bounds_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.lifted_output_bounds_iff

/-- info: 'Vav.Indexed.lifted_output_nodes_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.lifted_output_nodes_le

/-- info: 'Vav.Indexed.lifted_output_depth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.lifted_output_depth_le

/-- info: 'Vav.Indexed.quoted_lifted_meaning' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.quoted_lifted_meaning

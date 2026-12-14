import Belle.NamedFormula.Representation
import Issy.Formula

/-! Structural transport retains caches, ordered contexts, failure and divergence. -/

namespace Minerva.Verification.Belle.NamedFormula.KernelTransport

open Aeneas Aeneas.Std Result ControlFlow
open _root_.Belle.NamedFormula.Source
open belle_named_formula
open scoped Lean.Order

theorem formula_eq_iff (left right : belle_named_formula.belle.formula.Formula) :
    toCanonicalFormula left = toCanonicalFormula right ↔ left = right := by
  constructor
  · intro same
    have transported := congrArg fromCanonicalFormula same
    simpa only [actualFormulaRoundtrip] using transported
  · exact congrArg toCanonicalFormula

theorem theorem_eq_iff (left right : belle_named_formula.belle.kernel.Theorem) :
    toCanonicalTheorem left = toCanonicalTheorem right ↔ left = right := by
  constructor
  · intro same
    have transported := congrArg fromCanonicalTheorem same
    simpa only [actualTheoremRoundtrip] using transported
  · exact congrArg toCanonicalTheorem

def toCanonicalAssumeResult : Result belle_named_formula.belle.kernel.Theorem → Result issy_core.kernel.Theorem
  | .ok value => .ok (toCanonicalTheorem value)
  | .fail error => .fail error
  | .div => .div

def fromCanonicalAssumeResult : Result issy_core.kernel.Theorem → Result belle_named_formula.belle.kernel.Theorem
  | .ok value => .ok (fromCanonicalTheorem value)
  | .fail error => .fail error
  | .div => .div

theorem assume_result_roundtrip (result : Result belle_named_formula.belle.kernel.Theorem) :
    fromCanonicalAssumeResult (toCanonicalAssumeResult result) = result := by
  cases result <;> simp only [toCanonicalAssumeResult, fromCanonicalAssumeResult, actualTheoremRoundtrip]

theorem canonical_assume_result_roundtrip (result : Result issy_core.kernel.Theorem) :
    toCanonicalAssumeResult (fromCanonicalAssumeResult result) = result := by
  cases result <;> simp only [toCanonicalAssumeResult, fromCanonicalAssumeResult, canonicalTheoremRoundtrip]

private def mapResult {α β : Type} (convert : α → β) : Result α → Result β
  | .ok value => .ok (convert value)
  | .fail error => .fail error
  | .div => .div

private theorem mapResult_ok {α β : Type} (convert : α → β) (value : α) :
    mapResult convert (ok value) = ok (convert value) := rfl

private theorem mapResult_fail {α β : Type} (convert : α → β) (error : Error) :
    mapResult convert (fail error) = fail error := rfl

private theorem mapResult_div {α β : Type} (convert : α → β) :
    mapResult convert div = div := rfl

private def mapFlow {α β γ δ : Type} (state : α → γ) (value : β → δ) :
    ControlFlow α β → ControlFlow γ δ
  | .cont next => .cont (state next)
  | .done result => .done (value result)

private theorem mapResult_bind {α β γ δ : Type} (first : Result α)
    (next : α → Result β) (input : α → γ) (output : β → δ)
    (translated : γ → Result δ) (same : ∀ value, mapResult output (next value) = translated (input value)) :
    mapResult output (first >>= next) = mapResult input first >>= translated := by
  cases first with
  | ok value => exact same value
  | fail error => rfl
  | div => rfl

private theorem mapResult_bind_same {α β γ : Type} (first : Result α)
    (next : α → Result β) (convert : β → γ) :
    mapResult convert (first >>= next) = first >>= (fun value => mapResult convert (next value)) := by
  cases first <;> rfl

private def mapOutcome {α β γ δ : Type} (value : α → γ) (error : β → δ) :
    core.result.Result α β → core.result.Result γ δ
  | .Ok result => .Ok (value result)
  | .Err reason => .Err (error reason)

private theorem mapOutcome_roundtrip {α β γ δ : Type}
    (value : α → γ) (valueBack : γ → α) (error : β → δ) (errorBack : δ → β)
    (valueSame : ∀ result, valueBack (value result) = result)
    (errorSame : ∀ reason, errorBack (error reason) = reason) (result : core.result.Result α β) :
    mapOutcome valueBack errorBack (mapOutcome value error result) = result := by
  cases result <;> simp only [mapOutcome, valueSame, errorSame]

private theorem mapResult_roundtrip {α β : Type} (forward : α → β) (backward : β → α)
    (same : ∀ value, backward (forward value) = value) (result : Result α) :
    mapResult backward (mapResult forward result) = result := by
  cases result <;> simp only [mapResult, same]

private theorem mapResult_injective {α β : Type} (forward : α → β) (backward : β → α)
    (same : ∀ value, backward (forward value) = value) : Function.Injective (mapResult forward) := by
  intro left right equal
  have transported := congrArg (mapResult backward) equal
  simpa only [mapResult_roundtrip forward backward same] using transported

private theorem mapFlow_roundtrip {α β γ δ : Type}
    (state : α → γ) (stateBack : γ → α) (value : β → δ) (valueBack : δ → β)
    (stateSame : ∀ next, stateBack (state next) = next)
    (valueSame : ∀ result, valueBack (value result) = result) (flow : ControlFlow α β) :
    mapFlow stateBack valueBack (mapFlow state value flow) = flow := by
  cases flow <;> simp only [mapFlow, stateSame, valueSame]

private theorem mapResult_mono {α β : Type} (convert : α → β) {left right : Result α}
    (below : left ⊑ right) : mapResult convert left ⊑ mapResult convert right := by
  cases below
  · exact Lean.Order.FlatOrder.rel.bot
  · exact Lean.Order.FlatOrder.rel.refl

private theorem loop_refines {α β γ δ : Type}
    (actual : α → Result (ControlFlow α β)) (canonical : γ → Result (ControlFlow γ δ))
    (state : α → γ) (value : β → δ)
    (step : ∀ next, mapResult (mapFlow state value) (actual next) = canonical (state next)) :
    ∀ next, mapResult value (loop actual next) ⊑ loop canonical (state next) := by
  apply loop.fixpoint_induct actual
    (motive := fun run => ∀ next, mapResult value (run next) ⊑ loop canonical (state next))
  · apply Lean.Order.admissible_pi_apply
      (fun next result => mapResult value result ⊑ loop canonical (state next))
    intro next
    apply Lean.Order.admissible_flatOrder
    exact Lean.Order.FlatOrder.rel.bot
  · intro run ih next
    rw [loop, ← step next]
    cases executed : actual next with
    | fail error =>
      simp only [executed, mapResult]
      exact Lean.Order.FlatOrder.rel.refl
    | div =>
      simp only [executed, mapResult]
      exact Lean.Order.FlatOrder.rel.refl
    | ok flow =>
      cases flow with
      | cont next =>
        simp only [executed, mapResult, mapFlow]
        exact ih next
      | done result =>
        simp only [executed, mapResult, mapFlow]
        exact Lean.Order.FlatOrder.rel.refl

private theorem loop_transport {α β γ δ : Type}
    (actual : α → Result (ControlFlow α β)) (canonical : γ → Result (ControlFlow γ δ))
    (state : α → γ) (stateBack : γ → α) (value : β → δ) (valueBack : δ → β)
    (stateSame : ∀ next, stateBack (state next) = next)
    (stateOther : ∀ next, state (stateBack next) = next)
    (valueSame : ∀ result, valueBack (value result) = result)
    (valueOther : ∀ result, value (valueBack result) = result)
    (step : ∀ next, mapResult (mapFlow state value) (actual next) = canonical (state next))
    (next : α) : mapResult value (loop actual next) = loop canonical (state next) := by
  have reverseStep : ∀ next,
      mapResult (mapFlow stateBack valueBack) (canonical next) = actual (stateBack next) := by
    intro next
    calc
      mapResult (mapFlow stateBack valueBack) (canonical next) =
          mapResult (mapFlow stateBack valueBack) (canonical (state (stateBack next))) := by
        rw [stateOther]
      _ = mapResult (mapFlow stateBack valueBack)
          (mapResult (mapFlow state value) (actual (stateBack next))) := by rw [step]
      _ = actual (stateBack next) := mapResult_roundtrip _ _
        (mapFlow_roundtrip state stateBack value valueBack stateSame valueSame) _
  apply Lean.Order.PartialOrder.rel_antisymm
  · exact loop_refines actual canonical state value step next
  · have reverse := loop_refines canonical actual stateBack valueBack reverseStep (state next)
    rw [stateSame] at reverse
    have transported := mapResult_mono value reverse
    rw [mapResult_roundtrip valueBack value valueOther] at transported
    exact transported

private def mapVector {α β : Type} (convert : α → β) (vector : alloc.vec.Vec α) : alloc.vec.Vec β :=
  ⟨vector.val.map convert, by simpa only [List.length_map] using vector.property⟩

private theorem vector_roundtrip {α β : Type} (forward : α → β) (backward : β → α)
    (same : ∀ entry, backward (forward entry) = entry) (vector : alloc.vec.Vec α) :
    mapVector backward (mapVector forward vector) = vector := by
  apply Subtype.ext
  simp only [mapVector, List.map_map, Function.comp_def, same, List.map_id']

private theorem vector_length {α β : Type} (convert : α → β) (vector : alloc.vec.Vec α) :
    alloc.vec.Vec.len (mapVector convert vector) = alloc.vec.Vec.len vector := by
  apply UScalar.eq_of_val_eq
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, mapVector, List.length_map]

private theorem vector_index {α β : Type} (convert : α → β) (vector : alloc.vec.Vec α) (index : Usize) :
    mapResult convert (Slice.index_usize vector index) =
      Slice.index_usize (mapVector convert vector) index := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, mapVector, List.getElem?_map]
  cases vector.val[index.val]? <;> rfl

private theorem vector_push {α β : Type} (convert : α → β) (vector : alloc.vec.Vec α) (entry : α) :
    mapResult (mapVector convert) (alloc.vec.Vec.push vector entry) =
      alloc.vec.Vec.push (mapVector convert vector) (convert entry) := by
  unfold alloc.vec.Vec.push
  simp only [mapVector, List.length_map]
  split
  · simp only [mapResult, mapVector, List.map_concat]
  · rfl

def toCanonicalRuleOutcome : core.result.Result belle.kernel.Theorem belle.kernel.RuleError →
    core.result.Result issy_core.kernel.Theorem issy_core.kernel.RuleError
  | .Ok value => .Ok (toCanonicalTheorem value)
  | .Err error => .Err (toCanonicalRuleError error)

def fromCanonicalRuleOutcome : core.result.Result issy_core.kernel.Theorem issy_core.kernel.RuleError →
    core.result.Result belle.kernel.Theorem belle.kernel.RuleError
  | .Ok value => .Ok (fromCanonicalTheorem value)
  | .Err error => .Err (fromCanonicalRuleError error)

def toCanonicalRuleResult : Result (core.result.Result belle.kernel.Theorem belle.kernel.RuleError) →
    Result (core.result.Result issy_core.kernel.Theorem issy_core.kernel.RuleError)
  | .ok value => .ok (toCanonicalRuleOutcome value)
  | .fail error => .fail error
  | .div => .div

def fromCanonicalRuleResult : Result (core.result.Result issy_core.kernel.Theorem issy_core.kernel.RuleError) →
    Result (core.result.Result belle.kernel.Theorem belle.kernel.RuleError)
  | .ok value => .ok (fromCanonicalRuleOutcome value)
  | .fail error => .fail error
  | .div => .div

theorem rule_outcome_roundtrip (outcome : core.result.Result belle.kernel.Theorem belle.kernel.RuleError) :
    fromCanonicalRuleOutcome (toCanonicalRuleOutcome outcome) = outcome := by
  cases outcome <;> simp only [toCanonicalRuleOutcome, fromCanonicalRuleOutcome,
    actualTheoremRoundtrip, actualRuleErrorRoundtrip]

theorem canonical_rule_outcome_roundtrip
    (outcome : core.result.Result issy_core.kernel.Theorem issy_core.kernel.RuleError) :
    toCanonicalRuleOutcome (fromCanonicalRuleOutcome outcome) = outcome := by
  cases outcome <;> simp only [toCanonicalRuleOutcome, fromCanonicalRuleOutcome,
    canonicalTheoremRoundtrip, canonicalRuleErrorRoundtrip]

theorem rule_result_roundtrip (result : Result (core.result.Result belle.kernel.Theorem belle.kernel.RuleError)) :
    fromCanonicalRuleResult (toCanonicalRuleResult result) = result := by
  cases result <;> simp only [toCanonicalRuleResult, fromCanonicalRuleResult, rule_outcome_roundtrip]

theorem canonical_rule_result_roundtrip
    (result : Result (core.result.Result issy_core.kernel.Theorem issy_core.kernel.RuleError)) :
    toCanonicalRuleResult (fromCanonicalRuleResult result) = result := by
  cases result <;> simp only [toCanonicalRuleResult, fromCanonicalRuleResult, canonical_rule_outcome_roundtrip]

/-- Formula cloning retains every cache field, without an admission premise. -/
theorem copy_tree_exact (proposition : belle.formula.Formula) :
    belle.formula.Formula.copy_tree proposition = ok proposition := by
  match proposition with
  | .mk (.Atom atom) nodes depth =>
    rw [belle.formula.Formula.copy_tree]
    rfl
  | .mk (.Implication premise consequent) nodes depth =>
    rw [belle.formula.Formula.copy_tree]
    simp only [belle.formula.Formula.node, belle.formula.Formula.nodes, belle.formula.Formula.depth,
      copy_tree_exact premise, copy_tree_exact consequent, bind_tc_ok]
termination_by sizeOf proposition

theorem formula_clone_exact (proposition : belle.formula.Formula) :
    belle.formula.Formula.Insts.CoreCloneClone.clone proposition = ok proposition := by
  exact copy_tree_exact proposition

theorem formula_clone_result (proposition : belle.formula.Formula) :
    Aeneas.Std.bind (belle.formula.Formula.Insts.CoreCloneClone.clone proposition)
      (fun output => ok (toCanonicalFormula output)) =
    issy_core.formula.Formula.Insts.CoreCloneClone.clone (toCanonicalFormula proposition) := by
  simp only [formula_clone_exact, bind_ok, issy_core.formula.Formula.Insts.CoreCloneClone.clone,
    Issy.copy_tree_exact]

/-- Both syntax and cache fields participate in the actual tree comparison. -/
theorem same_tree_result (left right : belle.formula.Formula) :
    belle.formula.Formula.same_tree left right =
      issy_core.formula.Formula.same_tree (toCanonicalFormula left) (toCanonicalFormula right) := by
  match left, right with
  | .mk (.Atom _) _ _, .mk (.Atom _) _ _ =>
    rw [belle.formula.Formula.same_tree, issy_core.formula.Formula.same_tree]
    simp only [toCanonicalFormula, belle.formula.Formula.node, belle.formula.Formula.nodes,
      belle.formula.Formula.depth, issy_core.formula.Formula.node, issy_core.formula.Formula.nodes,
      issy_core.formula.Formula.depth]
    rfl
  | .mk (.Atom _) _ _, .mk (.Implication _ _) _ _ =>
    rw [belle.formula.Formula.same_tree, issy_core.formula.Formula.same_tree]
    simp only [toCanonicalFormula, belle.formula.Formula.node, issy_core.formula.Formula.node, bind_tc_ok]
    rfl
  | .mk (.Implication _ _) _ _, .mk (.Atom _) _ _ =>
    rw [belle.formula.Formula.same_tree, issy_core.formula.Formula.same_tree]
    simp only [toCanonicalFormula, belle.formula.Formula.node, issy_core.formula.Formula.node, bind_tc_ok]
    rfl
  | .mk (.Implication lp lq) n d, .mk (.Implication rp rq) m e =>
    rw [belle.formula.Formula.same_tree, issy_core.formula.Formula.same_tree]
    simp only [toCanonicalFormula, belle.formula.Formula.node, belle.formula.Formula.nodes,
      belle.formula.Formula.depth, issy_core.formula.Formula.node, issy_core.formula.Formula.nodes,
      issy_core.formula.Formula.depth, same_tree_result lp rp, same_tree_result lq rq]
    rfl
termination_by sizeOf left

private theorem formula_eq_result (left right : belle.formula.Formula) :
    belle.formula.Formula.Insts.CoreCmpPartialEqFormula.eq left right =
      issy_core.formula.Formula.Insts.CoreCmpPartialEqFormula.eq (toCanonicalFormula left)
        (toCanonicalFormula right) := same_tree_result left right

private theorem formula_ne_result (left right : belle.formula.Formula) :
    core.cmp.impls.PartialEqShared.ne belle.formula.Formula.Insts.CoreCmpPartialEqFormula left right =
      core.cmp.impls.PartialEqShared.ne issy_core.formula.Formula.Insts.CoreCmpPartialEqFormula
        (toCanonicalFormula left) (toCanonicalFormula right) := by
  change core.cmp.PartialEq.ne.default belle.formula.Formula.Insts.CoreCmpPartialEqFormula.eq left right =
    core.cmp.PartialEq.ne.default issy_core.formula.Formula.Insts.CoreCmpPartialEqFormula.eq
      (toCanonicalFormula left) (toCanonicalFormula right)
  simp only [core.cmp.PartialEq.ne.default, formula_eq_result]

private theorem clone_vector_exact {α : Type} (clone : core.clone.Clone α) (vector : alloc.vec.Vec α)
    (same : ∀ entry ∈ vector.val, clone.clone entry = ok entry) :
    alloc.vec.CloneVec.clone clone vector = ok vector := by
  obtain ⟨output, cloned, equal⟩ := WP.spec_imp_exists (Slice.clone_spec same)
  cases equal
  exact cloned

theorem vector_clone_exact (hypotheses : alloc.vec.Vec belle.formula.Formula) :
    alloc.vec.CloneVec.clone belle.formula.Formula.Insts.CoreCloneClone hypotheses = ok hypotheses := by
  exact clone_vector_exact _ hypotheses (by intro proposition _; exact formula_clone_exact proposition)

private theorem canonical_vector_clone_exact (hypotheses : alloc.vec.Vec issy_core.formula.Formula) :
    alloc.vec.CloneVec.clone issy_core.formula.Formula.Insts.CoreCloneClone hypotheses = ok hypotheses := by
  exact clone_vector_exact _ hypotheses (by intro proposition _; exact Issy.copy_tree_exact proposition)

theorem vector_clone_result (hypotheses : alloc.vec.Vec belle.formula.Formula) :
    Aeneas.Std.bind (alloc.vec.CloneVec.clone belle.formula.Formula.Insts.CoreCloneClone hypotheses)
      (fun output => ok (toCanonicalFormulaVec output)) =
    alloc.vec.CloneVec.clone issy_core.formula.Formula.Insts.CoreCloneClone (toCanonicalFormulaVec hypotheses) := by
  simp only [vector_clone_exact, bind_ok, canonical_vector_clone_exact]

def toCanonicalFormulaLimitOutcome : core.result.Result belle.formula.Formula belle.formula.FormulaLimit →
    core.result.Result issy_core.formula.Formula issy_core.formula.FormulaLimit
  | .Ok value => .Ok (toCanonicalFormula value)
  | .Err error => .Err (toCanonicalFormulaLimit error)

def toCanonicalFormulaLimitResult : Result (core.result.Result belle.formula.Formula belle.formula.FormulaLimit) →
    Result (core.result.Result issy_core.formula.Formula issy_core.formula.FormulaLimit)
  | .ok value => .ok (toCanonicalFormulaLimitOutcome value)
  | .fail error => .fail error
  | .div => .div

def toCanonicalApplicationOutcome : core.result.Result belle.formula.Formula belle.formula.ApplicationError →
    core.result.Result issy_core.formula.Formula issy_core.formula.ApplicationError
  | .Ok value => .Ok (toCanonicalFormula value)
  | .Err error => .Err (toCanonicalApplicationError error)

def toCanonicalApplicationResult : Result (core.result.Result belle.formula.Formula belle.formula.ApplicationError) →
    Result (core.result.Result issy_core.formula.Formula issy_core.formula.ApplicationError)
  | .ok value => .ok (toCanonicalApplicationOutcome value)
  | .fail error => .fail error
  | .div => .div

private theorem formulaLimit_as_map (result : Result (core.result.Result belle.formula.Formula belle.formula.FormulaLimit)) :
    toCanonicalFormulaLimitResult result = mapResult (mapOutcome toCanonicalFormula toCanonicalFormulaLimit) result := by
  cases result with
  | ok outcome => cases outcome <;> rfl
  | fail error => rfl
  | div => rfl

private theorem application_as_map (result : Result (core.result.Result belle.formula.Formula belle.formula.ApplicationError)) :
    toCanonicalApplicationResult result = mapResult (mapOutcome toCanonicalFormula toCanonicalApplicationError) result := by
  cases result with
  | ok outcome => cases outcome <;> rfl
  | fail error => rfl
  | div => rfl

/-- Cache arithmetic and formula refusal retain their distinct Result layers. -/
theorem implies_result (premise consequent : belle.formula.Formula) :
    toCanonicalFormulaLimitResult (belle.formula.Formula.implies premise consequent) =
      issy_core.formula.Formula.implies (toCanonicalFormula premise) (toCanonicalFormula consequent) := by
  rw [formulaLimit_as_map]
  simp only [belle.formula.Formula.implies, issy_core.formula.Formula.implies,
    formula_clone_exact, issy_core.formula.Formula.Insts.CoreCloneClone.clone, Issy.copy_tree_exact,
    bind_tc_ok, nodesTransport, depthTransport, belle.formula.MAX_NODES, belle.formula.MAX_DEPTH,
    issy_core.formula.MAX_NODES, issy_core.formula.MAX_DEPTH, mapResult_bind_same]
  congr 1
  funext initial
  congr 1
  funext nodes
  congr 1
  funext childDepth
  congr 1
  funext depth
  split <;> (try split) <;>
    simp only [mapResult, mapOutcome, toCanonicalFormulaLimit, toCanonicalFormula]

theorem apply_result (function argument : belle.formula.Formula) :
    toCanonicalApplicationResult (belle.formula.Formula.apply function argument) =
      issy_core.formula.Formula.apply (toCanonicalFormula function) (toCanonicalFormula argument) := by
  rw [application_as_map]
  match function with
  | .mk (.Atom _) _ _ =>
    rw [belle.formula.Formula.apply, issy_core.formula.Formula.apply]
    simp only [toCanonicalFormula, belle.formula.Formula.node, issy_core.formula.Formula.node,
      mapResult, mapOutcome, toCanonicalApplicationError]
  | .mk (.Implication premise consequent) _ _ =>
    rw [belle.formula.Formula.apply, issy_core.formula.Formula.apply]
    simp only [toCanonicalFormula, belle.formula.Formula.node, issy_core.formula.Formula.node,
      copy_tree_exact, Issy.copy_tree_exact, bind_tc_ok, same_tree_result]
    rw [mapResult_bind_same]
    congr 1
    funext same
    cases same <;> rfl

private theorem formulaLimit_result_injective : Function.Injective toCanonicalFormulaLimitResult := by
  have injective := mapResult_injective (mapOutcome toCanonicalFormula toCanonicalFormulaLimit)
    (mapOutcome fromCanonicalFormula fromCanonicalFormulaLimit)
    (mapOutcome_roundtrip toCanonicalFormula fromCanonicalFormula toCanonicalFormulaLimit fromCanonicalFormulaLimit
      actualFormulaRoundtrip actualFormulaLimitRoundtrip)
  intro left right same
  exact injective ((formulaLimit_as_map left).symm.trans (same.trans (formulaLimit_as_map right)))

private theorem application_result_injective : Function.Injective toCanonicalApplicationResult := by
  have injective := mapResult_injective (mapOutcome toCanonicalFormula toCanonicalApplicationError)
    (mapOutcome fromCanonicalFormula fromCanonicalApplicationError)
    (mapOutcome_roundtrip toCanonicalFormula fromCanonicalFormula toCanonicalApplicationError fromCanonicalApplicationError
      actualFormulaRoundtrip actualApplicationErrorRoundtrip)
  intro left right same
  exact injective ((application_as_map left).symm.trans (same.trans (application_as_map right)))

theorem implies_result_iff (premise consequent : belle.formula.Formula)
    (result : Result (core.result.Result belle.formula.Formula belle.formula.FormulaLimit)) :
    belle.formula.Formula.implies premise consequent = result ↔
      issy_core.formula.Formula.implies (toCanonicalFormula premise) (toCanonicalFormula consequent) =
        toCanonicalFormulaLimitResult result := by
  constructor
  · intro returned
    rw [← implies_result, returned]
  · intro returned
    exact formulaLimit_result_injective ((implies_result premise consequent).trans returned)

theorem apply_result_iff (function argument : belle.formula.Formula)
    (result : Result (core.result.Result belle.formula.Formula belle.formula.ApplicationError)) :
    belle.formula.Formula.apply function argument = result ↔
      issy_core.formula.Formula.apply (toCanonicalFormula function) (toCanonicalFormula argument) =
        toCanonicalApplicationResult result := by
  constructor
  · intro returned
    rw [← apply_result, returned]
  · intro returned
    exact application_result_injective ((apply_result function argument).trans returned)

private theorem context_len (hypotheses : alloc.vec.Vec belle.formula.Formula) :
    alloc.vec.Vec.len (toCanonicalFormulaVec hypotheses) = alloc.vec.Vec.len hypotheses :=
  vector_length toCanonicalFormula hypotheses

private theorem slice_len (hypotheses : Slice belle.formula.Formula) :
    Slice.len (toCanonicalFormulaSlice hypotheses) = Slice.len hypotheses :=
  vector_length toCanonicalFormula hypotheses

private theorem context_index (hypotheses : alloc.vec.Vec belle.formula.Formula) (index : Usize) :
    mapResult toCanonicalFormula (alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice belle.formula.Formula) hypotheses index) =
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice issy_core.formula.Formula)
      (toCanonicalFormulaVec hypotheses) index := by
  simp only [alloc.vec.Vec.index_slice_index]
  exact vector_index toCanonicalFormula hypotheses index

private theorem slice_index (hypotheses : Slice belle.formula.Formula) (index : Usize) :
    mapResult toCanonicalFormula (Slice.index_usize hypotheses index) =
      Slice.index_usize (toCanonicalFormulaSlice hypotheses) index :=
  vector_index toCanonicalFormula hypotheses index

private theorem context_push (hypotheses : alloc.vec.Vec belle.formula.Formula) (entry : belle.formula.Formula) :
    mapResult toCanonicalFormulaVec (alloc.vec.Vec.push hypotheses entry) =
      alloc.vec.Vec.push (toCanonicalFormulaVec hypotheses) (toCanonicalFormula entry) :=
  vector_push toCanonicalFormula hypotheses entry

private theorem contains_body_result (hypotheses : Slice belle.formula.Formula) (proposition : belle.formula.Formula)
    (index : Usize) :
    belle.kernel.contains_loop.body hypotheses proposition index =
      issy_core.kernel.contains_loop.body (toCanonicalFormulaSlice hypotheses) (toCanonicalFormula proposition) index := by
  simp only [belle.kernel.contains_loop.body, issy_core.kernel.contains_loop.body, slice_len]
  split
  · rw [← slice_index]
    cases selected : Slice.index_usize hypotheses index with
    | fail error => simp only [mapResult, bind_tc_fail]
    | div => simp only [mapResult, bind_tc_div]
    | ok entry =>
      simp only [mapResult, bind_tc_ok, formula_eq_result]
  · rfl

theorem contains_result (hypotheses : Slice belle.formula.Formula) (proposition : belle.formula.Formula) :
    belle.kernel.contains hypotheses proposition =
      issy_core.kernel.contains (toCanonicalFormulaSlice hypotheses) (toCanonicalFormula proposition) := by
  unfold belle.kernel.contains issy_core.kernel.contains belle.kernel.contains_loop issy_core.kernel.contains_loop
  have same : (fun index => belle.kernel.contains_loop.body hypotheses proposition index) =
      (fun index => issy_core.kernel.contains_loop.body (toCanonicalFormulaSlice hypotheses)
        (toCanonicalFormula proposition) index) := by
    funext index
    exact contains_body_result hypotheses proposition index
  rw [same]

private def toContextState (state : alloc.vec.Vec belle.formula.Formula × Usize) :
    alloc.vec.Vec issy_core.formula.Formula × Usize := (toCanonicalFormulaVec state.1, state.2)

private def fromContextState (state : alloc.vec.Vec issy_core.formula.Formula × Usize) :
    alloc.vec.Vec belle.formula.Formula × Usize := (fromCanonicalFormulaVec state.1, state.2)

private theorem actual_context_state_roundtrip (state : alloc.vec.Vec belle.formula.Formula × Usize) :
    fromContextState (toContextState state) = state := by
  cases state
  simp only [toContextState, fromContextState, actualFormulaVecRoundtrip]

private theorem canonical_context_state_roundtrip (state : alloc.vec.Vec issy_core.formula.Formula × Usize) :
    toContextState (fromContextState state) = state := by
  cases state
  simp only [toContextState, fromContextState, canonicalFormulaVecRoundtrip]

def toCanonicalMergeOutcome : core.result.Result (alloc.vec.Vec belle.formula.Formula) belle.kernel.RuleError →
    core.result.Result (alloc.vec.Vec issy_core.formula.Formula) issy_core.kernel.RuleError
  | .Ok value => .Ok (toCanonicalFormulaVec value)
  | .Err error => .Err (toCanonicalRuleError error)

def toCanonicalMergeResult : Result (core.result.Result (alloc.vec.Vec belle.formula.Formula) belle.kernel.RuleError) →
    Result (core.result.Result (alloc.vec.Vec issy_core.formula.Formula) issy_core.kernel.RuleError)
  | .ok value => .ok (toCanonicalMergeOutcome value)
  | .fail error => .fail error
  | .div => .div

private theorem merge_as_map (result : Result (core.result.Result (alloc.vec.Vec belle.formula.Formula) belle.kernel.RuleError)) :
    toCanonicalMergeResult result = mapResult (mapOutcome toCanonicalFormulaVec toCanonicalRuleError) result := by
  cases result with
  | ok outcome => cases outcome <;> rfl
  | fail error => rfl
  | div => rfl

private theorem contains_context_result (hypotheses : alloc.vec.Vec belle.formula.Formula)
    (proposition : belle.formula.Formula) :
    belle.kernel.contains (alloc.vec.Vec.deref hypotheses) proposition =
      issy_core.kernel.contains (alloc.vec.Vec.deref (toCanonicalFormulaVec hypotheses))
        (toCanonicalFormula proposition) := contains_result hypotheses proposition

private theorem merge_body_result (additions : Slice belle.formula.Formula)
    (hypotheses : alloc.vec.Vec belle.formula.Formula) (index : Usize) :
    mapResult (mapFlow toContextState (mapOutcome toCanonicalFormulaVec toCanonicalRuleError))
      (belle.kernel.merge_loop.body additions hypotheses index) =
    issy_core.kernel.merge_loop.body (toCanonicalFormulaSlice additions) (toCanonicalFormulaVec hypotheses) index := by
  simp only [belle.kernel.merge_loop.body, issy_core.kernel.merge_loop.body, slice_len, context_len,
    belle.kernel.MAX_HYPOTHESES, issy_core.kernel.MAX_HYPOTHESES]
  split
  · rw [← slice_index]
    cases selected : Slice.index_usize additions index with
    | fail error => simp only [mapResult_fail, bind_tc_fail]
    | div => simp only [mapResult_div, bind_tc_div]
    | ok entry =>
      simp only [mapResult_ok, bind_tc_ok]
      rw [← contains_context_result]
      cases found : belle.kernel.contains (alloc.vec.Vec.deref hypotheses) entry with
      | fail error => simp only [bind_tc_fail, mapResult_fail]
      | div => simp only [bind_tc_div, mapResult_div]
      | ok duplicate =>
        simp only [bind_tc_ok]
        cases duplicate
        · simp only [Bool.false_eq_true, if_false, formula_clone_exact,
            issy_core.formula.Formula.Insts.CoreCloneClone.clone, Issy.copy_tree_exact, bind_tc_ok]
          split
          · simp only [mapResult_ok, mapFlow, mapOutcome, toCanonicalRuleError]
          · rw [← context_push]
            cases pushed : alloc.vec.Vec.push hypotheses entry with
            | fail error => simp only [mapResult_fail, bind_tc_fail]
            | div => simp only [mapResult_div, bind_tc_div]
            | ok next =>
              simp only [mapResult_ok, bind_tc_ok]
              rw [mapResult_bind_same]
              congr 1
        · simp only [if_true]
          rw [mapResult_bind_same]
          congr 1
  · simp only [mapResult_ok, mapFlow, mapOutcome]

private theorem merge_loop_result (hypotheses : alloc.vec.Vec belle.formula.Formula)
    (additions : Slice belle.formula.Formula) (index : Usize) :
    mapResult (mapOutcome toCanonicalFormulaVec toCanonicalRuleError)
      (belle.kernel.merge_loop hypotheses additions index) =
    issy_core.kernel.merge_loop (toCanonicalFormulaVec hypotheses) (toCanonicalFormulaSlice additions) index := by
  unfold belle.kernel.merge_loop issy_core.kernel.merge_loop
  exact loop_transport _ _ toContextState fromContextState
    (mapOutcome toCanonicalFormulaVec toCanonicalRuleError)
    (mapOutcome fromCanonicalFormulaVec fromCanonicalRuleError)
    actual_context_state_roundtrip canonical_context_state_roundtrip
    (mapOutcome_roundtrip toCanonicalFormulaVec fromCanonicalFormulaVec toCanonicalRuleError fromCanonicalRuleError
      actualFormulaVecRoundtrip actualRuleErrorRoundtrip)
    (mapOutcome_roundtrip fromCanonicalFormulaVec toCanonicalFormulaVec fromCanonicalRuleError toCanonicalRuleError
      canonicalFormulaVecRoundtrip canonicalRuleErrorRoundtrip)
    (fun state => merge_body_result additions state.1 state.2) (hypotheses, index)

theorem merge_result (hypotheses : alloc.vec.Vec belle.formula.Formula) (additions : Slice belle.formula.Formula) :
    toCanonicalMergeResult (belle.kernel.merge hypotheses additions) =
      issy_core.kernel.merge (toCanonicalFormulaVec hypotheses) (toCanonicalFormulaSlice additions) := by
  rw [merge_as_map]
  exact merge_loop_result hypotheses additions 0#usize

private theorem introduce_body_result (source : alloc.vec.Vec belle.formula.Formula)
    (premise : belle.formula.Formula) (hypotheses : alloc.vec.Vec belle.formula.Formula) (index : Usize) :
    mapResult (mapFlow toContextState toCanonicalFormulaVec)
      (belle.kernel.Theorem.introduce_loop.body source premise hypotheses index) =
    issy_core.kernel.Theorem.introduce_loop.body (toCanonicalFormulaVec source) (toCanonicalFormula premise)
      (toCanonicalFormulaVec hypotheses) index := by
  simp only [belle.kernel.Theorem.introduce_loop.body, issy_core.kernel.Theorem.introduce_loop.body, context_len]
  split
  · rw [← context_index]
    cases selected : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice belle.formula.Formula) source index with
    | fail error => simp only [mapResult_fail, bind_tc_fail]
    | div => simp only [mapResult_div, bind_tc_div]
    | ok entry =>
      simp only [mapResult_ok, bind_tc_ok, formula_ne_result]
      cases compared : core.cmp.impls.PartialEqShared.ne issy_core.formula.Formula.Insts.CoreCmpPartialEqFormula
          (toCanonicalFormula entry) (toCanonicalFormula premise) with
      | fail error => simp only [bind_tc_fail, mapResult_fail]
      | div => simp only [bind_tc_div, mapResult_div]
      | ok keep =>
        simp only [bind_tc_ok]
        cases keep
        · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
          rw [mapResult_bind_same]
          congr 1
        · simp only [if_true, formula_clone_exact, issy_core.formula.Formula.Insts.CoreCloneClone.clone,
            Issy.copy_tree_exact, bind_tc_ok]
          rw [← context_push]
          cases pushed : alloc.vec.Vec.push hypotheses entry with
          | fail error => simp only [mapResult_fail, bind_tc_fail]
          | div => simp only [mapResult_div, bind_tc_div]
          | ok next =>
            simp only [mapResult_ok, bind_tc_ok]
            rw [mapResult_bind_same]
            congr 1
  · simp only [mapResult_ok, mapFlow]

private theorem introduce_loop_result (source : alloc.vec.Vec belle.formula.Formula)
    (premise : belle.formula.Formula) (hypotheses : alloc.vec.Vec belle.formula.Formula) (index : Usize) :
    mapResult toCanonicalFormulaVec (belle.kernel.Theorem.introduce_loop source premise hypotheses index) =
    issy_core.kernel.Theorem.introduce_loop (toCanonicalFormulaVec source) (toCanonicalFormula premise)
      (toCanonicalFormulaVec hypotheses) index := by
  unfold belle.kernel.Theorem.introduce_loop issy_core.kernel.Theorem.introduce_loop
  exact loop_transport _ _ toContextState fromContextState toCanonicalFormulaVec fromCanonicalFormulaVec
    actual_context_state_roundtrip canonical_context_state_roundtrip
    actualFormulaVecRoundtrip canonicalFormulaVecRoundtrip
    (fun state => introduce_body_result source premise state.1 state.2) (hypotheses, index)

private theorem rule_as_map (result : Result (core.result.Result belle.kernel.Theorem belle.kernel.RuleError)) :
    toCanonicalRuleResult result = mapResult (mapOutcome toCanonicalTheorem toCanonicalRuleError) result := by
  cases result with
  | ok outcome => cases outcome <;> rfl
  | fail error => rfl
  | div => rfl

theorem assume_result (proposition : belle.formula.Formula) :
    toCanonicalAssumeResult (belle.kernel.Theorem.assume proposition) =
      issy_core.assume (toCanonicalFormula proposition) := by
  simp only [belle.kernel.Theorem.assume, issy_core.assume, issy_core.kernel.Theorem.assume,
    formula_clone_exact, issy_core.formula.Formula.Insts.CoreCloneClone.clone, Issy.copy_tree_exact, bind_tc_ok]
  rfl

theorem introduce_result (self : belle.kernel.Theorem) (premise : belle.formula.Formula) :
    toCanonicalRuleResult (belle.kernel.Theorem.introduce self premise) =
      issy_core.introduce (toCanonicalTheorem self) (toCanonicalFormula premise) := by
  rw [rule_as_map]
  simp only [belle.kernel.Theorem.introduce, issy_core.introduce, issy_core.kernel.Theorem.introduce,
    toCanonicalTheorem]
  rw [← implies_result, formulaLimit_as_map]
  cases built : belle.formula.Formula.implies premise self.conclusion with
  | fail error => simp only [mapResult_fail, bind_tc_fail]
  | div => simp only [mapResult_div, bind_tc_div]
  | ok outcome =>
    simp only [mapResult_ok, bind_tc_ok]
    cases outcome with
    | Err limit => simp only [mapOutcome, mapResult_ok, toCanonicalRuleError]
    | Ok conclusion =>
      simp only [mapOutcome]
      change mapResult (mapOutcome toCanonicalTheorem toCanonicalRuleError)
          (belle.kernel.Theorem.introduce_loop self.hypotheses premise (alloc.vec.Vec.new _) 0#usize >>= _) =
        issy_core.kernel.Theorem.introduce_loop (toCanonicalFormulaVec self.hypotheses)
          (toCanonicalFormula premise) (toCanonicalFormulaVec (alloc.vec.Vec.new _)) 0#usize >>= _
      rw [← introduce_loop_result]
      apply mapResult_bind
      intro hypotheses
      rfl

theorem eliminate_result (self argument : belle.kernel.Theorem) :
    toCanonicalRuleResult (belle.kernel.Theorem.eliminate self argument) =
      issy_core.eliminate (toCanonicalTheorem self) (toCanonicalTheorem argument) := by
  rw [rule_as_map]
  simp only [belle.kernel.Theorem.eliminate, issy_core.eliminate, issy_core.kernel.Theorem.eliminate,
    toCanonicalTheorem]
  rw [← apply_result, application_as_map]
  cases applied : belle.formula.Formula.apply self.conclusion argument.conclusion with
  | fail error => simp only [mapResult_fail, bind_tc_fail]
  | div => simp only [mapResult_div, bind_tc_div]
  | ok outcome =>
    simp only [mapResult_ok, bind_tc_ok]
    cases outcome with
    | Err error => cases error <;> rfl
    | Ok conclusion =>
      simp only [mapOutcome, vector_clone_exact, canonical_vector_clone_exact, bind_tc_ok]
      change mapResult (mapOutcome toCanonicalTheorem toCanonicalRuleError)
          (belle.kernel.merge self.hypotheses (alloc.vec.Vec.deref argument.hypotheses) >>= _) =
        issy_core.kernel.merge (toCanonicalFormulaVec self.hypotheses)
          (toCanonicalFormulaSlice (alloc.vec.Vec.deref argument.hypotheses)) >>= _
      rw [← merge_result self.hypotheses (alloc.vec.Vec.deref argument.hypotheses), merge_as_map]
      apply mapResult_bind
      intro merged
      cases merged <;> rfl

private theorem assume_result_injective : Function.Injective toCanonicalAssumeResult := by
  intro left right same
  have transported := congrArg fromCanonicalAssumeResult same
  simpa only [assume_result_roundtrip] using transported

private theorem rule_result_injective : Function.Injective toCanonicalRuleResult := by
  intro left right same
  have transported := congrArg fromCanonicalRuleResult same
  simpa only [rule_result_roundtrip] using transported

theorem assume_result_iff (proposition : belle.formula.Formula) (result : Result belle.kernel.Theorem) :
    belle.kernel.Theorem.assume proposition = result ↔
      issy_core.assume (toCanonicalFormula proposition) = toCanonicalAssumeResult result := by
  constructor
  · intro returned
    rw [← assume_result, returned]
  · intro returned
    apply assume_result_injective
    rw [assume_result, returned]

theorem introduce_result_iff (self : belle.kernel.Theorem) (premise : belle.formula.Formula)
    (result : Result (core.result.Result belle.kernel.Theorem belle.kernel.RuleError)) :
    belle.kernel.Theorem.introduce self premise = result ↔
      issy_core.introduce (toCanonicalTheorem self) (toCanonicalFormula premise) = toCanonicalRuleResult result := by
  constructor
  · intro returned
    rw [← introduce_result, returned]
  · intro returned
    apply rule_result_injective
    rw [introduce_result, returned]

theorem eliminate_result_iff (self argument : belle.kernel.Theorem)
    (result : Result (core.result.Result belle.kernel.Theorem belle.kernel.RuleError)) :
    belle.kernel.Theorem.eliminate self argument = result ↔
      issy_core.eliminate (toCanonicalTheorem self) (toCanonicalTheorem argument) = toCanonicalRuleResult result := by
  constructor
  · intro returned
    rw [← eliminate_result, returned]
  · intro returned
    apply rule_result_injective
    rw [eliminate_result, returned]

end Minerva.Verification.Belle.NamedFormula.KernelTransport

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.formula_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.formula_eq_iff

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.theorem_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.theorem_eq_iff

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.assume_result_roundtrip' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.assume_result_roundtrip

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.canonical_assume_result_roundtrip' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.canonical_assume_result_roundtrip

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.rule_outcome_roundtrip' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.rule_outcome_roundtrip

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.canonical_rule_outcome_roundtrip' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.canonical_rule_outcome_roundtrip

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.rule_result_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.rule_result_roundtrip

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.canonical_rule_result_roundtrip' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.canonical_rule_result_roundtrip

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.copy_tree_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.copy_tree_exact

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.formula_clone_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.formula_clone_exact

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.formula_clone_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.formula_clone_result

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.same_tree_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.same_tree_result

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.vector_clone_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.vector_clone_exact

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.vector_clone_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.vector_clone_result

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.implies_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.implies_result

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.apply_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.apply_result

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.implies_result_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.implies_result_iff

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.apply_result_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.apply_result_iff

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.contains_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.contains_result

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.merge_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.merge_result

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.assume_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.assume_result

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.introduce_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.introduce_result

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.eliminate_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.eliminate_result

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.assume_result_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.assume_result_iff

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.introduce_result_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.introduce_result_iff

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelTransport.eliminate_result_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelTransport.eliminate_result_iff

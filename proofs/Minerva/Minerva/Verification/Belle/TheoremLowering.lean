import Minerva.Verification.Belle.Lowering
import Mathlib.Data.List.Forall2

/-! Ordered hypothesis compilation through the captured balanced recursion. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result WP
open belle_named_formula

def sourceNodes (sources : List belle.formula.Formula) : Nat :=
  (sources.map (fun source => source.nodes.val)).sum

def comparisonSum {atoms : Nat} (targets : List (Minerva.Issy.Formula (Fin atoms))) : Nat :=
  (targets.map comparisonWork).sum

/-- Each formula retains its own cache admission and occurrence-local conversion facts. -/
def ResolvedFormulas (deref : String → Result Str) (names : Slice Str)
    (sources : List belle.formula.Formula)
    (targets : List (Minerva.Issy.Formula (Fin names.val.length))) : Prop :=
  List.Forall₂ (fun source target =>
    Admitted source ∧ ∃ work, Resolved deref names (decoded source) target work) sources targets

def formulaRange {α : Type} (values : List α) (start stop : Nat) : List α :=
  (values.drop start).take (stop - start)

theorem formula_range_length {α : Type} (values : List α) (start stop : Nat)
    (ordered : start ≤ stop) (bounded : stop ≤ values.length) :
    (formulaRange values start stop).length = stop - start := by
  simp only [formulaRange, List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)

theorem formula_range_split {α : Type} (values : List α) (start middle stop : Nat)
    (ordered : start ≤ middle ∧ middle ≤ stop) :
    formulaRange values start stop =
      formulaRange values start middle ++ formulaRange values middle stop := by
  have extent : stop - start = (middle - start) + (stop - middle) := by omega
  have split : start + (middle - start) = middle := by omega
  simp only [formulaRange]
  rw [extent, List.take_add, List.drop_drop, split]

theorem source_nodes_append (left right : List belle.formula.Formula) :
    sourceNodes (left ++ right) = sourceNodes left + sourceNodes right := by
  simp [sourceNodes]

theorem comparison_sum_append {atoms : Nat}
    (left right : List (Minerva.Issy.Formula (Fin atoms))) :
    comparisonSum (left ++ right) = comparisonSum left + comparisonSum right := by
  simp [comparisonSum]

theorem resolved_formula_work {deref : String → Result Str} {names : Slice Str}
    {source : belle.formula.Formula} {target : Minerva.Issy.Formula (Fin names.val.length)}
    {work : Nat} (admitted : Admitted source)
    (resolved : Resolved deref names (decoded source) target work) :
    work = source.nodes.val + comparisonWork target := by
  rw [resolved_work_exact resolved, ← (admitted_measures source admitted).1]

/-- The trace contains the actual per-formula returns and their original hypothesis positions. -/
inductive HypothesisCalls [primitives : _root_.Belle.NamedFormula.Primitives] (names : Slice Str) :
    Nat → List belle.formula.Formula → Slice intuit.formula.Node → belle.interpretation.Compiler →
      List Usize → Slice intuit.formula.Node → belle.interpretation.Compiler → Prop where
  | nil (position : Nat) (nodes : Slice intuit.formula.Node) (compiler : belle.interpretation.Compiler) :
      HypothesisCalls names position [] nodes compiler [] nodes compiler
  | cons {position : Nat} {source : belle.formula.Formula} {sources : List belle.formula.Formula}
      {before middle after : Slice intuit.formula.Node}
      {initial intermediate final : belle.interpretation.Compiler} {root : Usize} {roots : List Usize}
      (actualPosition : Usize) (positionEqual : actualPosition.val = position)
      (returned : belle.formula.Formula.lower source names before initial
        (.Hypothesis actualPosition) = ok (.Ok root, middle, intermediate))
      (rest : HypothesisCalls names (position + 1) sources middle intermediate roots after final) :
      HypothesisCalls names position (source :: sources) before initial (root :: roots) after final

theorem hypothesis_calls_append [primitives : _root_.Belle.NamedFormula.Primitives]
    {names : Slice Str} {position : Nat} {left right : List belle.formula.Formula}
    {before middle after : Slice intuit.formula.Node}
    {initial intermediate final : belle.interpretation.Compiler} {leftRoots rightRoots : List Usize}
    (first : HypothesisCalls names position left before initial leftRoots middle intermediate)
    (second : HypothesisCalls names (position + left.length) right middle intermediate rightRoots after final) :
    HypothesisCalls names position (left ++ right) before initial (leftRoots ++ rightRoots) after final := by
  induction first with
  | nil => simpa using second
  | @cons position source sources before middle after initial intermediate final root roots
      actualPosition positionEqual returned rest ih =>
      exact .cons actualPosition positionEqual returned
        (ih (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using second))

/-- The final storage contains one contiguous segment and actual root per hypothesis, in order. -/
inductive HypothesisLayout {atoms : Nat} (nodes : Slice intuit.formula.Node) :
    Nat → List belle.formula.Formula → List (Minerva.Issy.Formula (Fin atoms)) → List Usize → Nat → Prop where
  | nil (start : Nat) : HypothesisLayout nodes start [] [] [] start
  | cons {start middle stop : Nat} {source : belle.formula.Formula} {sources : List belle.formula.Formula}
      {target : Minerva.Issy.Formula (Fin atoms)} {targets : List (Minerva.Issy.Formula (Fin atoms))}
      {root : Usize} {roots : List Usize}
      (endEqual : middle = start + source.nodes.val)
      (layout : Postorder nodes start target middle) (rootEqual : root.val + 1 = middle)
      (rest : HypothesisLayout nodes middle sources targets roots stop) :
      HypothesisLayout nodes start (source :: sources) (target :: targets) (root :: roots) stop

theorem hypothesis_layout_append {atoms : Nat} {nodes : Slice intuit.formula.Node}
    {start middle stop : Nat} {left right : List belle.formula.Formula}
    {leftTargets rightTargets : List (Minerva.Issy.Formula (Fin atoms))} {leftRoots rightRoots : List Usize}
    (first : HypothesisLayout nodes start left leftTargets leftRoots middle)
    (second : HypothesisLayout nodes middle right rightTargets rightRoots stop) :
    HypothesisLayout nodes start (left ++ right) (leftTargets ++ rightTargets) (leftRoots ++ rightRoots) stop := by
  induction first with
  | nil => exact second
  | cons endEqual layout rootEqual rest ih => exact .cons endEqual layout rootEqual (ih second)

theorem hypothesis_layout_end {atoms : Nat} {nodes : Slice intuit.formula.Node}
    {start stop : Nat} {sources : List belle.formula.Formula}
    {targets : List (Minerva.Issy.Formula (Fin atoms))} {roots : List Usize}
    (layout : HypothesisLayout nodes start sources targets roots stop) :
    stop = start + sourceNodes sources := by
  induction layout with
  | nil => simp [sourceNodes]
  | cons endEqual layout rootEqual rest ih => simp only [sourceNodes, List.map_cons, List.sum_cons] at *; omega

def hypothesisRoots (start : Nat) : List belle.formula.Formula → List Nat
  | [] => []
  | source :: rest => (start + source.nodes.val - 1) :: hypothesisRoots (start + source.nodes.val) rest

theorem hypothesis_layout_roots {atoms : Nat} {nodes : Slice intuit.formula.Node}
    {start stop : Nat} {sources : List belle.formula.Formula}
    {targets : List (Minerva.Issy.Formula (Fin atoms))} {roots : List Usize}
    (layout : HypothesisLayout nodes start sources targets roots stop) :
    roots.map (fun root => root.val) = hypothesisRoots start sources := by
  induction layout with
  | nil => rfl
  | cons endEqual layout rootEqual rest ih =>
    simp only [List.map_cons, hypothesisRoots]
    rw [ih, endEqual]
    congr 1
    omega

theorem hypothesis_roots_length (start : Nat) (sources : List belle.formula.Formula) :
    (hypothesisRoots start sources).length = sources.length := by
  induction sources generalizing start with
  | nil => rfl
  | cons source rest ih => simp [hypothesisRoots, ih]

theorem hypothesis_layout_preserved {atoms : Nat} {before after : Slice intuit.formula.Node}
    {start stop : Nat} {sources : List belle.formula.Formula}
    {targets : List (Minerva.Issy.Formula (Fin atoms))} {roots : List Usize}
    (layout : HypothesisLayout before start sources targets roots stop)
    (unchanged : ∀ index, index < stop → after.val[index]? = before.val[index]?) :
    HypothesisLayout after start sources targets roots stop := by
  induction layout with
  | nil => exact .nil _
  | @cons start middle stop source sources target targets root roots endEqual layout rootEqual rest ih =>
      have order : middle ≤ stop := by have := hypothesis_layout_end rest; omega
      exact .cons endEqual (postorder_preserved layout (fun index bound => unchanged index (by omega)))
        rootEqual (ih unchanged)

def RootMeanings {atoms stop : Nat} {nodes : Slice intuit.formula.Node}
    (valid : PrefixValid atoms nodes stop)
    (targets : List (Minerva.Issy.Formula (Fin atoms))) (roots : List Usize) : Prop :=
  List.Forall₂ (fun target root => ∃ bound : root.val < stop,
    meaning valid ⟨root.val, bound⟩ = Minerva.Integration.IssyIntuit.embed target) targets roots

theorem root_meanings_preserved {atoms : Nat} {before after : Slice intuit.formula.Node}
    {initial final : belle.interpretation.Compiler} {root : Usize} {nodeCount work : Nat}
    {target : Minerva.Issy.Formula (Fin atoms)}
    {targets : List (Minerva.Issy.Formula (Fin atoms))} {roots : List Usize}
    (previous : PrefixValid atoms before initial.written.val)
    (prior : RootMeanings previous targets roots)
    (lowered : Lowered atoms before after initial final root nodeCount work target) :
    RootMeanings lowered.valid targets roots := by
  apply prior.imp
  rintro formula position ⟨bound, semantic⟩
  refine ⟨by rw [lowered.written]; omega, ?_⟩
  exact (lower_preserves_prior previous lowered ⟨position.val, bound⟩).trans semantic

structure HypothesesCompiled [primitives : _root_.Belle.NamedFormula.Primitives]
    (names : Slice Str) (position : Nat) (sources : List belle.formula.Formula)
    (targets : List (Minerva.Issy.Formula (Fin names.val.length)))
    (before after : Slice intuit.formula.Node) (initial final : belle.interpretation.Compiler)
    (rootsBefore rootsAfter : alloc.vec.Vec Usize) : Prop where
  written : final.written.val = initial.written.val + sourceNodes sources
  valid : PrefixValid names.val.length after final.written.val
  outside : Outside before after initial.written.val final.written.val
  charged : final.budget.remaining.val + sourceNodes sources + comparisonSum targets = initial.budget.remaining.val
  recorded : ∃ roots : List Usize, rootsAfter.val = rootsBefore.val ++ roots ∧
    HypothesisLayout after initial.written.val sources targets roots final.written.val ∧
    RootMeanings valid targets roots ∧ HypothesisCalls names position sources before initial roots after final

structure HypothesesLowered [primitives : _root_.Belle.NamedFormula.Primitives]
    (names : Slice Str) (position : Nat) (sources : List belle.formula.Formula)
    (targets : List (Minerva.Issy.Formula (Fin names.val.length)))
    (before after : Slice intuit.formula.Node) (initial final : belle.interpretation.Compiler)
    (root : Usize) (rootsBefore rootsAfter : alloc.vec.Vec Usize) : Prop
    extends HypothesesCompiled names position sources targets before after initial final rootsBefore rootsAfter where
  lastRoot : root.val + 1 = final.written.val

theorem record_hypothesis_returned (result : core.result.Result Usize belle.interpretation.Error)
    (before after : alloc.vec.Vec Usize) (root : Usize)
    (returned : belle.interpretation.record_hypothesis result before = ok (.Ok root, after)) :
    result = .Ok root ∧ after.val = before.val ++ [root] := by
  cases result with
  | Err error => simp [belle.interpretation.record_hypothesis] at returned
  | Ok actual =>
      rw [belle.interpretation.record_hypothesis] at returned
      obtain ⟨extended, pushRun, rest⟩ := bind_success _ _ _ returned
      have equal := Prod.mk.inj (Result.ok.inj rest)
      have same := core.result.Result.Ok.inj equal.1
      have extendedEqual := equal.2
      subst actual extended
      unfold alloc.vec.Vec.push at pushRun
      dsimp only at pushRun
      split at pushRun
      · cases pushRun
        exact ⟨rfl, by simp⟩
      · cases pushRun

theorem required_nodes_loop_returned (hypotheses : Slice belle.formula.Formula)
    (required position output : Usize) (bounded : position.val ≤ hypotheses.val.length)
    (returned : belle.interpretation.Subject.required_nodes_loop hypotheses required position = ok output) :
    output.val = required.val + sourceNodes (hypotheses.val.drop position.val) := by
  by_cases within : position.val < hypotheses.val.length
  · obtain ⟨entry, indexRun, entryEqual⟩ := spec_imp_exists (Slice.index_usize_spec hypotheses position within)
    obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
      (Usize.add_spec (x := position) (y := 1#usize) (by have := Slice.length_ineq hypotheses; scalar_tac))
    have nextNat : next.val = position.val + 1 := by simpa using nextValue
    cases sumRun : required + entry.nodes with
    | fail error =>
        simp [belle.interpretation.Subject.required_nodes_loop, loop.eq_1,
          belle.interpretation.Subject.required_nodes_loop.body, within, indexRun,
          belle.formula.Formula.node_count, sumRun] at returned
    | div =>
        simp [belle.interpretation.Subject.required_nodes_loop, loop.eq_1,
          belle.interpretation.Subject.required_nodes_loop.body, within, indexRun,
          belle.formula.Formula.node_count, sumRun] at returned
    | ok sum =>
        have step : belle.interpretation.Subject.required_nodes_loop.body hypotheses required position =
            ok (.cont (sum, next)) := by
          simp [belle.interpretation.Subject.required_nodes_loop.body, within, indexRun,
            belle.formula.Formula.node_count, sumRun, nextRun]
        rw [belle.interpretation.Subject.required_nodes_loop, loop.eq_1] at returned
        simp only [step] at returned
        have tail := required_nodes_loop_returned hypotheses sum next output (by omega) returned
        have sumValue := UScalar.add_equiv required entry.nodes
        rw [sumRun] at sumValue
        simp only at sumValue
        rw [nextNat] at tail
        rw [List.drop_eq_getElem_cons within, ← entryEqual]
        simp only [sourceNodes, List.map_cons, List.sum_cons] at *
        omega
  · have empty : hypotheses.val.drop position.val = [] := List.drop_eq_nil_of_le (by omega)
    have step : belle.interpretation.Subject.required_nodes_loop.body hypotheses required position = ok (.done required) := by
      simp [belle.interpretation.Subject.required_nodes_loop.body, within]
    rw [belle.interpretation.Subject.required_nodes_loop, loop.eq_1] at returned
    simp only [step] at returned
    cases returned
    simp [empty, sourceNodes]
termination_by hypotheses.val.length - position.val
decreasing_by omega

def theoremNodes (source : belle.kernel.Theorem) : Nat :=
  sourceNodes source.hypotheses.val + source.conclusion.nodes.val

theorem theorem_required_nodes_returned (source : belle.kernel.Theorem) (required : Usize)
    (returned : belle.interpretation.Subject.required_nodes (.Theorem source) = ok required) :
    required.val = theoremNodes source := by
  simp only [belle.interpretation.Subject.required_nodes, belle.kernel.Theorem.impl.hypotheses,
    bind_tc_ok] at returned
  obtain ⟨hypotheses, hypothesesRun, rest⟩ := bind_success _ _ _ returned
  simp only [belle.kernel.Theorem.impl.conclusion, belle.formula.Formula.node_count, bind_tc_ok] at rest
  have sum := required_nodes_loop_returned (alloc.vec.Vec.deref source.hypotheses) 0#usize 0#usize hypotheses
    (by simp) hypothesesRun
  have value := UScalar.add_equiv hypotheses source.conclusion.nodes
  rw [rest] at value
  simp only [alloc.vec.Vec.deref] at sum
  have sumNat : hypotheses.val = sourceNodes source.hypotheses.val := by simpa using sum
  simp only at value
  simp only [theoremNodes]
  exact value.2.1.trans (by rw [sumNat])

theorem root_meanings_outside {atoms start stop : Nat} {before after : Slice intuit.formula.Node}
    {targets : List (Minerva.Issy.Formula (Fin atoms))} {roots : List Usize}
    (previous : PrefixValid atoms before start) (current : PrefixValid atoms after stop)
    (order : start ≤ stop) (outside : Outside before after start stop)
    (prior : RootMeanings previous targets roots) : RootMeanings current targets roots := by
  apply prior.imp
  rintro formula position ⟨bound, semantic⟩
  have priorPrefix := prefix_valid_mono current order
  refine ⟨lt_of_lt_of_le bound order, ?_⟩
  exact (meaning_prefix priorPrefix current order ⟨position.val, bound⟩).trans
    ((meaning_outside previous priorPrefix outside ⟨position.val, bound⟩).symm.trans semantic)

theorem root_meanings_append {atoms stop : Nat} {nodes : Slice intuit.formula.Node}
    {valid : PrefixValid atoms nodes stop}
    {leftTargets rightTargets : List (Minerva.Issy.Formula (Fin atoms))} {leftRoots rightRoots : List Usize}
    (first : RootMeanings valid leftTargets leftRoots) (second : RootMeanings valid rightTargets rightRoots) :
    RootMeanings valid (leftTargets ++ rightTargets) (leftRoots ++ rightRoots) := by
  induction first with
  | nil => exact second
  | cons head rest ih => exact .cons head ih

theorem lower_hypotheses_returned [primitives : _root_.Belle.NamedFormula.Primitives]
    (hypotheses : Slice belle.formula.Formula) (names : Slice Str)
    (targets : List (Minerva.Issy.Formula (Fin names.val.length))) (start stop : Usize)
    (before after : Slice intuit.formula.Node) (initial final : belle.interpretation.Compiler)
    (root : Usize) (rootsBefore rootsAfter : alloc.vec.Vec Usize)
    (unique : names.val.Nodup)
    (inputs : ResolvedFormulas primitives.deref names (formulaRange hypotheses.val start.val stop.val) targets)
    (ordered : start.val < stop.val) (bounded : stop.val ≤ hypotheses.val.length)
    (previous : PrefixValid names.val.length before initial.written.val)
    (capacity : initial.written.val + sourceNodes (formulaRange hypotheses.val start.val stop.val) ≤ before.val.length)
    (returned : belle.interpretation.lower_hypotheses hypotheses names before initial rootsBefore start stop =
      ok (.Ok root, after, final, rootsAfter)) :
    HypothesesLowered names start.val (formulaRange hypotheses.val start.val stop.val) targets
      before after initial final root rootsBefore rootsAfter := by
  rw [belle.interpretation.lower_hypotheses] at returned
  obtain ⟨length, lengthRun, lengthValue, _⟩ := spec_imp_exists
    (Usize.sub_spec (x := stop) (y := start) (by omega))
  rw [lengthRun] at returned
  simp only [bind_tc_ok] at returned
  by_cases single : length = 1#usize
  · have singleValue : stop.val - start.val = 1 := by scalar_tac
    have within : start.val < hypotheses.val.length := by omega
    obtain ⟨entry, indexRun, entryEqual⟩ := spec_imp_exists (Slice.index_usize_spec hypotheses start within)
    simp only [single, ite_true, indexRun, bind_tc_ok] at returned
    obtain ⟨⟨status, emitted, state⟩, lowerRun, rest⟩ := bind_success _ _ _ returned
    obtain ⟨⟨recordedStatus, extended⟩, recordRun, finalReturn⟩ := bind_success _ _ _ rest
    have equal := Prod.mk.inj (Result.ok.inj finalReturn)
    have statusEq := equal.1
    have outputEq := (Prod.mk.inj equal.2).1
    have stateEq := (Prod.mk.inj (Prod.mk.inj equal.2).2).1
    have rootsEq := (Prod.mk.inj (Prod.mk.inj equal.2).2).2
    subst recordedStatus emitted state extended
    have recorded := record_hypothesis_returned status rootsBefore rootsAfter root recordRun
    rw [recorded.1] at lowerRun
    have rangeEq : formulaRange hypotheses.val start.val stop.val = [entry] := by
      simp only [formulaRange, singleValue]
      rw [List.take_one_drop_eq_of_lt_length within]
      simpa using congrArg (fun value => [value]) entryEqual.symm
    rw [rangeEq] at inputs capacity ⊢
    cases inputs with
    | @cons _ target _ targetTail head rest =>
      cases rest
      obtain ⟨admitted, work, resolved⟩ := head
      have lowered := lower_returned entry names target work before after initial final root
        (.Hypothesis start) unique admitted resolved previous (by simpa [sourceNodes] using capacity) lowerRun
      have workEqual := resolved_formula_work admitted resolved
      refine ⟨⟨?_, lowered.valid, lowered.outside, ?_, ?_⟩, lowered.lastRoot⟩
      · simpa [sourceNodes] using lowered.written
      · simp only [sourceNodes, comparisonSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        have cost := lowered.charged
        rw [workEqual] at cost
        omega
      · refine ⟨[root], recorded.2, .cons lowered.written lowered.layout lowered.lastRoot (.nil _),
          .cons ⟨lowered.rootBound, lowered.semantic⟩ .nil, ?_⟩
        exact .cons start rfl lowerRun (.nil _ _ _)
  · simp only [single, ite_false] at returned
    obtain ⟨half, halfRun, halfValue⟩ := spec_imp_exists (Usize.div_spec length (y := 2#usize) (by simp))
    obtain ⟨middle, middleRun, middleValue⟩ := spec_imp_exists
      (Usize.add_spec (x := start) (y := half) (by have := Slice.length_ineq hypotheses; scalar_tac))
    rw [halfRun] at returned
    simp only [bind_tc_ok] at returned
    rw [middleRun] at returned
    simp only [bind_tc_ok] at returned
    have leftOrder : start.val < middle.val := by scalar_tac
    have rightOrder : middle.val < stop.val := by scalar_tac
    obtain ⟨⟨status, middleStorage, middleCompiler, middleRoots⟩, firstRun, rest⟩ := bind_success _ _ _ returned
    cases status with
    | Err error =>
      simp [belle.interpretation.lowering_failed, belle.interpretation.lowering_status] at rest
    | Ok leftRoot =>
      simp [belle.interpretation.lowering_failed, belle.interpretation.lowering_status] at rest
      have sourceSplit := formula_range_split hypotheses.val start.val middle.val stop.val ⟨by omega, by omega⟩
      let leftSources := formulaRange hypotheses.val start.val middle.val
      let rightSources := formulaRange hypotheses.val middle.val stop.val
      let leftTargets := targets.take leftSources.length
      let rightTargets := targets.drop leftSources.length
      have leftInputs : ResolvedFormulas primitives.deref names leftSources leftTargets := by
        have subresolved := List.forall₂_take leftSources.length inputs
        rw [sourceSplit, List.take_left] at subresolved
        exact subresolved
      have rightInputs : ResolvedFormulas primitives.deref names rightSources rightTargets := by
        have subresolved := List.forall₂_drop leftSources.length inputs
        rw [sourceSplit, List.drop_left] at subresolved
        exact subresolved
      have nodeSplit : sourceNodes (formulaRange hypotheses.val start.val stop.val) =
          sourceNodes leftSources + sourceNodes rightSources := by rw [sourceSplit, source_nodes_append]
      dsimp only [leftSources, rightSources] at nodeSplit
      have targetSplit : leftTargets ++ rightTargets = targets := List.take_append_drop _ _
      have left := lower_hypotheses_returned hypotheses names leftTargets start middle before middleStorage
        initial middleCompiler leftRoot rootsBefore middleRoots unique leftInputs leftOrder (by omega)
        previous (by rw [nodeSplit] at capacity; omega) firstRun
      have right := lower_hypotheses_returned hypotheses names rightTargets middle stop middleStorage after
        middleCompiler final root middleRoots rootsAfter unique rightInputs rightOrder bounded left.valid
        (by rw [left.outside.1, left.written]; rw [nodeSplit] at capacity; omega) rest
      have order : initial.written.val ≤ middleCompiler.written.val ∧ middleCompiler.written.val ≤ final.written.val := by
        have leftWritten := left.written
        have rightWritten := right.written
        omega
      obtain ⟨leftRoots, leftRecorded, leftLayout, leftMeanings, leftCalls⟩ := left.recorded
      obtain ⟨rightRoots, rightRecorded, rightLayout, rightMeanings, rightCalls⟩ := right.recorded
      have savedLayout := hypothesis_layout_preserved leftLayout
        (fun index bound => right.outside.2 index (Or.inl bound))
      have savedMeanings := root_meanings_outside left.valid right.valid order.2 right.outside leftMeanings
      refine ⟨⟨?_, right.valid, outside_trans left.outside right.outside order, ?_, ?_⟩, right.lastRoot⟩
      · rw [right.written, left.written, nodeSplit]; omega
      · have cost := comparison_sum_append leftTargets rightTargets
        rw [targetSplit] at cost
        have leftCost := left.charged
        have rightCost := right.charged
        rw [nodeSplit, cost]
        omega
      · refine ⟨leftRoots ++ rightRoots, ?_, ?_, ?_, ?_⟩
        · rw [rightRecorded, leftRecorded, List.append_assoc]
        · rw [sourceSplit, ← targetSplit]
          exact hypothesis_layout_append savedLayout rightLayout
        · rw [← targetSplit]
          exact root_meanings_append savedMeanings rightMeanings
        · rw [sourceSplit]
          have count : leftSources.length = middle.val - start.val :=
            formula_range_length hypotheses.val start.val middle.val (by omega) (by omega)
          exact hypothesis_calls_append leftCalls (by
            have aligned : start.val + leftSources.length = middle.val := by omega
            rw [aligned]
            exact rightCalls)
termination_by stop.val - start.val
decreasing_by all_goals omega

structure TheoremLowered [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.kernel.Theorem) (names : Slice Str)
    (targets : List (Minerva.Issy.Formula (Fin names.val.length)))
    (conclusion : Minerva.Issy.Formula (Fin names.val.length))
    (before after : Slice intuit.formula.Node) (initial final : belle.interpretation.Compiler)
    (root : Usize) (rootsBefore rootsAfter : alloc.vec.Vec Usize) : Prop where
  written : final.written.val = initial.written.val + theoremNodes source
  lastRoot : root.val + 1 = final.written.val
  rootBound : root.val < final.written.val
  valid : PrefixValid names.val.length after final.written.val
  outside : Outside before after initial.written.val final.written.val
  charged : final.budget.remaining.val + theoremNodes source + comparisonSum targets + comparisonWork conclusion =
    initial.budget.remaining.val
  conclusionLayout : Postorder after (initial.written.val + sourceNodes source.hypotheses.val) conclusion final.written.val
  conclusionMeaning : meaning valid ⟨root.val, rootBound⟩ = Minerva.Integration.IssyIntuit.embed conclusion
  hypotheses : ∃ roots : List Usize, rootsAfter.val = rootsBefore.val ++ roots ∧
    HypothesisLayout after initial.written.val source.hypotheses.val targets roots
      (initial.written.val + sourceNodes source.hypotheses.val) ∧ RootMeanings valid targets roots ∧
    ∃ middle intermediate, HypothesisCalls names 0 source.hypotheses.val before initial roots middle intermediate ∧
      belle.formula.Formula.lower source.conclusion names middle intermediate .Conclusion = ok (.Ok root, after, final)

theorem theorem_compile_conclusion [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.kernel.Theorem) (names : Slice Str)
    (targets : List (Minerva.Issy.Formula (Fin names.val.length)))
    (conclusion : Minerva.Issy.Formula (Fin names.val.length)) (work : Nat)
    (before middle after : Slice intuit.formula.Node)
    (initial intermediate final : belle.interpretation.Compiler) (root : Usize)
    (rootsBefore rootsAfter : alloc.vec.Vec Usize)
    (unique : names.val.Nodup) (admitted : Admitted source.conclusion)
    (resolved : Resolved primitives.deref names (decoded source.conclusion) conclusion work)
    (hypotheses : HypothesesCompiled names 0 source.hypotheses.val targets before middle initial intermediate rootsBefore rootsAfter)
    (capacity : initial.written.val + theoremNodes source ≤ before.val.length)
    (returned : belle.formula.Formula.lower source.conclusion names middle intermediate .Conclusion = ok (.Ok root, after, final)) :
    TheoremLowered source names targets conclusion before after initial final root rootsBefore rootsAfter := by
  have lowered := lower_returned source.conclusion names conclusion work middle after intermediate final root
    .Conclusion unique admitted resolved hypotheses.valid (by
      rw [hypotheses.outside.1, hypotheses.written]
      simpa only [theoremNodes, Nat.add_assoc] using capacity) returned
  have order : initial.written.val ≤ intermediate.written.val ∧ intermediate.written.val ≤ final.written.val := by
    have first := hypotheses.written
    have second := lowered.written
    omega
  obtain ⟨roots, rootsEqual, layout, meanings, calls⟩ := hypotheses.recorded
  have savedLayout := hypothesis_layout_preserved layout
    (fun index bound => lowered.outside.2 index (Or.inl bound))
  have savedMeanings := root_meanings_preserved hypotheses.valid meanings lowered
  refine ⟨?_, lowered.lastRoot, lowered.rootBound, lowered.valid,
    outside_trans hypotheses.outside lowered.outside order, ?_, ?_, lowered.semantic, ?_⟩
  · rw [lowered.written, hypotheses.written, theoremNodes]; omega
  · have first := hypotheses.charged
    have second := lowered.charged
    have cost := resolved_formula_work admitted resolved
    simp only [theoremNodes]
    omega
  · simpa only [hypotheses.written] using lowered.layout
  · refine ⟨roots, rootsEqual, ?_, savedMeanings, middle, intermediate, calls, returned⟩
    simpa only [hypotheses.written] using savedLayout

theorem lower_theorem_returned [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.kernel.Theorem) (names : Slice Str)
    (targets : List (Minerva.Issy.Formula (Fin names.val.length)))
    (conclusion : Minerva.Issy.Formula (Fin names.val.length)) (work : Nat)
    (before after : Slice intuit.formula.Node) (initial final : belle.interpretation.Compiler)
    (root : Usize) (rootsBefore rootsAfter : alloc.vec.Vec Usize)
    (unique : names.val.Nodup) (inputs : ResolvedFormulas primitives.deref names source.hypotheses.val targets)
    (admitted : Admitted source.conclusion)
    (resolved : Resolved primitives.deref names (decoded source.conclusion) conclusion work)
    (previous : PrefixValid names.val.length before initial.written.val)
    (capacity : initial.written.val + theoremNodes source ≤ before.val.length)
    (returned : belle.interpretation.Subject.lower (.Theorem source) names before initial rootsBefore =
      ok (.Ok root, after, final, rootsAfter)) :
    TheoremLowered source names targets conclusion before after initial final root rootsBefore rootsAfter := by
  rw [belle.interpretation.Subject.lower] at returned
  simp only [belle.kernel.Theorem.impl.hypotheses, bind_tc_ok] at returned
  by_cases empty : source.hypotheses.val = []
  · have targetsEmpty : targets = [] := by
      have count := inputs.length_eq
      rw [empty] at count
      exact List.length_eq_zero_iff.mp count.symm
    simp [core.slice.Slice.is_empty, alloc.vec.Vec.deref, empty, belle.kernel.Theorem.impl.conclusion] at returned
    obtain ⟨⟨status, output, compiler⟩, lowerRun, rest⟩ := bind_success _ _ _ returned
    have equal := Prod.mk.inj (Result.ok.inj rest)
    have statusEq := equal.1
    have outputEq := (Prod.mk.inj equal.2).1
    have compilerEq := (Prod.mk.inj (Prod.mk.inj equal.2).2).1
    have rootsEq := (Prod.mk.inj (Prod.mk.inj equal.2).2).2
    subst status output compiler rootsAfter
    have hypotheses : HypothesesCompiled names 0 source.hypotheses.val targets before before initial initial rootsBefore rootsBefore := by
      rw [empty, targetsEmpty]
      refine ⟨by simp [sourceNodes], previous, outside_refl _ _ _, by simp [sourceNodes, comparisonSum], ?_⟩
      exact ⟨[], by simp, .nil _, .nil, .nil _ _ _⟩
    exact theorem_compile_conclusion source names targets conclusion work before before after initial initial final
      root rootsBefore rootsBefore unique admitted resolved hypotheses capacity lowerRun
  · simp [core.slice.Slice.is_empty, alloc.vec.Vec.deref, empty] at returned
    obtain ⟨⟨status, middleStorage, middleCompiler, middleRoots⟩, firstRun, rest⟩ := bind_success _ _ _ returned
    cases status with
    | Err error => simp [belle.interpretation.lowering_failed, belle.interpretation.lowering_status] at rest
    | Ok hypothesisRoot =>
      simp [belle.interpretation.lowering_failed, belle.interpretation.lowering_status,
        belle.kernel.Theorem.impl.conclusion] at rest
      obtain ⟨⟨conclusionStatus, output, compiler⟩, conclusionRun, finalReturn⟩ := bind_success _ _ _ rest
      have equal := Prod.mk.inj (Result.ok.inj finalReturn)
      have statusEq := equal.1
      have outputEq := (Prod.mk.inj equal.2).1
      have compilerEq := (Prod.mk.inj (Prod.mk.inj equal.2).2).1
      have rootsEq := (Prod.mk.inj (Prod.mk.inj equal.2).2).2
      subst conclusionStatus output compiler rootsAfter
      have rangeEqual : formulaRange (alloc.vec.Vec.deref source.hypotheses).val 0
          (Slice.len (alloc.vec.Vec.deref source.hypotheses)).val = source.hypotheses.val := by
        simp [formulaRange, alloc.vec.Vec.deref]
      have zero : (0#usize).val = 0 := rfl
      have lengthNat : (Slice.len (alloc.vec.Vec.deref source.hypotheses)).val = source.hypotheses.val.length := by
        simp [alloc.vec.Vec.deref]
      have hypotheses := lower_hypotheses_returned (alloc.vec.Vec.deref source.hypotheses) names targets
        0#usize (Slice.len (alloc.vec.Vec.deref source.hypotheses)) before middleStorage initial middleCompiler
        hypothesisRoot rootsBefore middleRoots unique (by simpa only [zero, rangeEqual] using inputs)
        (by have positive := List.length_pos_iff.mpr empty; simpa only [zero, lengthNat] using positive)
        (by simp) previous (by
          simp only [zero, rangeEqual]
          simp only [theoremNodes] at capacity
          omega) firstRun
      have compiled : HypothesesCompiled names 0 source.hypotheses.val targets before middleStorage initial middleCompiler
          rootsBefore middleRoots := by
        simpa only [zero, rangeEqual] using hypotheses.toHypothesesCompiled
      exact theorem_compile_conclusion source names targets conclusion work before middleStorage after initial middleCompiler
        final root rootsBefore middleRoots unique admitted resolved compiled capacity conclusionRun

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.formula_range_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.formula_range_length
/-- info: 'Minerva.Verification.Belle.NamedFormula.formula_range_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.formula_range_split
/-- info: 'Minerva.Verification.Belle.NamedFormula.source_nodes_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.source_nodes_append
/-- info: 'Minerva.Verification.Belle.NamedFormula.comparison_sum_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.comparison_sum_append
/-- info: 'Minerva.Verification.Belle.NamedFormula.resolved_formula_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.resolved_formula_work
/-- info: 'Minerva.Verification.Belle.NamedFormula.hypothesis_calls_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.hypothesis_calls_append
/-- info: 'Minerva.Verification.Belle.NamedFormula.hypothesis_layout_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.hypothesis_layout_append
/-- info: 'Minerva.Verification.Belle.NamedFormula.hypothesis_layout_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.hypothesis_layout_end
/-- info: 'Minerva.Verification.Belle.NamedFormula.hypothesis_layout_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.hypothesis_layout_roots
/-- info: 'Minerva.Verification.Belle.NamedFormula.hypothesis_roots_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.hypothesis_roots_length
/-- info: 'Minerva.Verification.Belle.NamedFormula.hypothesis_layout_preserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.hypothesis_layout_preserved
/-- info: 'Minerva.Verification.Belle.NamedFormula.root_meanings_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.root_meanings_preserved
/-- info: 'Minerva.Verification.Belle.NamedFormula.record_hypothesis_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.record_hypothesis_returned
/-- info: 'Minerva.Verification.Belle.NamedFormula.required_nodes_loop_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.required_nodes_loop_returned
/-- info: 'Minerva.Verification.Belle.NamedFormula.theorem_required_nodes_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.theorem_required_nodes_returned
/-- info: 'Minerva.Verification.Belle.NamedFormula.root_meanings_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.root_meanings_outside
/-- info: 'Minerva.Verification.Belle.NamedFormula.root_meanings_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.root_meanings_append
/-- info: 'Minerva.Verification.Belle.NamedFormula.lower_hypotheses_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.lower_hypotheses_returned
/-- info: 'Minerva.Verification.Belle.NamedFormula.theorem_compile_conclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.theorem_compile_conclusion
/-- info: 'Minerva.Verification.Belle.NamedFormula.lower_theorem_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.lower_theorem_returned

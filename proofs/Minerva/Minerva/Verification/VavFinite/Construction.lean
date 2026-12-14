import Minerva.Verification.VavFinite.Model
import Minerva.Verification.VavFinite.Arithmetic

/-! Construction and refusal laws for the actual generated finite-code methods.

The per-call budget is not stored. Every successful join retains complete
child syntax, including below zero products; every refusal returns both exact
original operands. Rust domain refusals remain inside the outer Aeneas result.
-/

open Aeneas Aeneas.Std Result vav_core
open Minerva.Affect.DependentCode

namespace Minerva.Verification.VavFinite

theorem budget_new_ok (nodes depth : Usize) :
    finite.Budget.new nodes depth = ok (.Ok ⟨nodes, depth⟩) ↔
      nodes.val ≤ 193 ∧ depth.val ≤ 32 := by
  simp only [finite.Budget.new, finite.MAX_NODES, finite.MAX_DEPTH]
  split <;> (try split) <;> simp_all

theorem budget_new_nodes (nodes depth : Usize) (bound : 193 < nodes.val) :
    finite.Budget.new nodes depth = ok (.Err (.Limit .Nodes)) := by
  simp only [finite.Budget.new, finite.MAX_NODES]
  have refused : nodes > 193#usize := by scalar_tac
  simp only [refused, ↓reduceIte]

theorem budget_new_depth (nodes depth : Usize)
    (nodes_ok : nodes.val ≤ 193) (bound : 32 < depth.val) :
    finite.Budget.new nodes depth = ok (.Err (.Limit .Depth)) := by
  simp only [finite.Budget.new, finite.MAX_NODES, finite.MAX_DEPTH]
  have node_check : ¬ nodes > 193#usize := by scalar_tac
  have refused : depth > 32#usize := by scalar_tac
  simp only [node_check, refused, ↓reduceIte]

theorem budget_new_wf {nodes depth : Usize} {budget : finite.Budget}
    (returned : finite.Budget.new nodes depth = ok (.Ok budget)) : Budget.Wf budget := by
  simp only [finite.Budget.new, finite.MAX_NODES, finite.MAX_DEPTH] at returned
  split at returned <;> (try split at returned) <;> simp_all [Budget.Wf]
  rw [← returned]
  exact ⟨by assumption, by assumption⟩

theorem budget_max_wf : Budget.Wf finite.Budget.MAX := by
  simp [Budget.Wf, finite.Budget.MAX, finite.MAX_NODES, finite.MAX_DEPTH]

theorem budget_check_ok (budget : finite.Budget) (nodes depth : Usize) :
    finite.Budget.check budget nodes depth = ok (.Ok ()) ↔
      nodes.val ≤ budget.nodes.val ∧ depth.val ≤ budget.depth.val := by
  simp only [finite.Budget.check]
  split <;> (try split) <;> simp_all

theorem budget_check_nodes (budget : finite.Budget) (nodes depth : Usize)
    (bound : budget.nodes.val < nodes.val) :
    finite.Budget.check budget nodes depth = ok (.Err (.Limit .Nodes)) := by
  have refused : nodes > budget.nodes := by scalar_tac
  simp only [finite.Budget.check, refused, ↓reduceIte]

theorem budget_check_depth (budget : finite.Budget) (nodes depth : Usize)
    (nodes_ok : nodes.val ≤ budget.nodes.val) (bound : budget.depth.val < depth.val) :
    finite.Budget.check budget nodes depth = ok (.Err (.Limit .Depth)) := by
  have node_check : ¬ nodes > budget.nodes := by scalar_tac
  have refused : depth > budget.depth := by scalar_tac
  simp only [finite.Budget.check, node_check, refused, ↓reduceIte]

theorem budget_new_total (nodes depth : Usize) :
    ∃ result, finite.Budget.new nodes depth = ok result := by
  by_cases nodes_bound : nodes.val ≤ 193
  · by_cases depth_bound : depth.val ≤ 32
    · exact ⟨.Ok ⟨nodes, depth⟩, (budget_new_ok nodes depth).mpr ⟨nodes_bound, depth_bound⟩⟩
    · exact ⟨.Err (.Limit .Depth), budget_new_depth nodes depth nodes_bound (by omega)⟩
  · exact ⟨.Err (.Limit .Nodes), budget_new_nodes nodes depth (by omega)⟩

theorem budget_check_total (budget : finite.Budget) (nodes depth : Usize) :
    ∃ result, finite.Budget.check budget nodes depth = ok result := by
  by_cases nodes_bound : nodes.val ≤ budget.nodes.val
  · by_cases depth_bound : depth.val ≤ budget.depth.val
    · exact ⟨.Ok (), (budget_check_ok budget nodes depth).mpr ⟨nodes_bound, depth_bound⟩⟩
    · exact ⟨.Err (.Limit .Depth), budget_check_depth budget nodes depth nodes_bound (by omega)⟩
  · exact ⟨.Err (.Limit .Nodes), budget_check_nodes budget nodes depth (by omega)⟩

theorem fin_ok (width : Usize) (budget : finite.Budget)
    (nodes : 1 ≤ budget.nodes.val) (depth : 1 ≤ budget.depth.val) :
    finite.Code.fin width budget = ok (.Ok ⟨.Fin width⟩) := by
  have checked := (budget_check_ok budget 1#usize 1#usize).mpr ⟨nodes, depth⟩
  simp only [finite.Code.fin, checked, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem fin_wf (width : Usize) : Code.Wf ⟨.Fin width⟩ := Node.Wf.fin width

theorem fin_iff (width : Usize) (budget : finite.Budget) (code : finite.Code) :
    finite.Code.fin width budget = ok (.Ok code) ↔
      code = ⟨.Fin width⟩ ∧ 1 ≤ budget.nodes.val ∧ 1 ≤ budget.depth.val := by
  simp only [finite.Code.fin, finite.Budget.check]
  split <;> (try split) <;>
    simp_all [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  constructor
  · intro same
    exact ⟨same.symm, by omega, by omega⟩
  · intro ⟨same, _, _⟩
    exact same.symm

theorem fin_total (width : Usize) (budget : finite.Budget) :
    ∃ result, finite.Code.fin width budget = ok result := by
  obtain ⟨result, checked⟩ := budget_check_total budget 1#usize 1#usize
  cases result with
  | Ok accepted =>
      exact ⟨.Ok ⟨.Fin width⟩, by
        simp only [finite.Code.fin, checked, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch]⟩
  | Err error =>
      exact ⟨.Err error, by
        simp only [finite.Code.fin, checked, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch]
        rfl⟩

theorem fin_success {width : Usize} {budget : finite.Budget} {code : finite.Code}
    (returned : finite.Code.fin width budget = ok (.Ok code)) :
    Code.Wf code ∧ Code.code code = .fin width.val ∧
      FiniteNormalizers.nodes (Code.code code) ≤ budget.nodes.val ∧
      FiniteNormalizers.depth (Code.code code) ≤ budget.depth.val := by
  obtain ⟨same, nodes_bound, depth_bound⟩ := (fin_iff width budget code).mp returned
  subst code
  exact ⟨Node.Wf.fin width, rfl, nodes_bound, depth_bound⟩

theorem metrics_joined_checks (left right : finite.Metrics) (budget : finite.Budget)
    (product : Bool) (left_caps : left.nodes.val ≤ 193 ∧ left.depth.val ≤ 32)
    (right_caps : right.nodes.val ≤ 193 ∧ right.depth.val ≤ 32)
    (width_bound : (if product then left.width.val * right.width.val
      else left.width.val + right.width.val) ≤ Usize.max) :
    ∃ metrics,
      metrics.width.val = (if product then left.width.val * right.width.val
        else left.width.val + right.width.val) ∧
      metrics.nodes.val = left.nodes.val + right.nodes.val + 1 ∧
      metrics.depth.val = max left.depth.val right.depth.val + 1 ∧
      ∀ result, finite.Budget.check budget metrics.nodes metrics.depth = ok result →
        finite.Metrics.joined left right budget product = ok (match result with
          | .Ok _ => .Ok metrics
          | .Err error => .Err error) := by
  obtain ⟨width, width_call, width_value⟩ :
      ∃ width, finite.checked (if product then Usize.checked_mul left.width right.width
        else Usize.checked_add left.width right.width) = ok (.Ok width) ∧
        width.val = (if product then left.width.val * right.width.val
          else left.width.val + right.width.val) := by
    cases product with
    | false => exact checked_add left.width right.width width_bound
    | true => exact checked_mul left.width right.width width_bound
  have left_nodes := left_caps.1
  have left_depth := left_caps.2
  have right_nodes := right_caps.1
  have right_depth := right_caps.2
  obtain ⟨children, children_call, children_value⟩ :=
    checked_add left.nodes right.nodes (by scalar_tac)
  obtain ⟨nodes, nodes_call, nodes_value⟩ :=
    checked_add children 1#usize (by scalar_tac)
  let deepest : Usize := if left.depth > right.depth then left.depth else right.depth
  have deepest_value : deepest.val = max left.depth.val right.depth.val := by
    dsimp [deepest]
    split <;> scalar_tac
  have deepest_call :
      (if left.depth > right.depth then (ok left.depth : Result Usize) else ok right.depth) =
        ok deepest := by
    dsimp [deepest]
    split <;> rfl
  obtain ⟨depth, depth_call, depth_value⟩ :=
    checked_add deepest 1#usize (by scalar_tac)
  refine ⟨⟨width, nodes, depth⟩, width_value, by scalar_tac, by scalar_tac, ?_⟩
  intro result checked
  cases result <;> cases product <;>
    simp_all only [finite.Metrics.joined, Bool.false_eq_true,
      ↓reduceIte, bind_tc_ok, lift, core.result.Result.Insts.CoreOpsTry.branch] <;> rfl

theorem metrics_joined_ok (left right : finite.Metrics) (budget : finite.Budget)
    (product : Bool) (left_caps : left.nodes.val ≤ 193 ∧ left.depth.val ≤ 32)
    (right_caps : right.nodes.val ≤ 193 ∧ right.depth.val ≤ 32)
    (width_bound : (if product then left.width.val * right.width.val
      else left.width.val + right.width.val) ≤ Usize.max)
    (nodes_bound : left.nodes.val + right.nodes.val + 1 ≤ budget.nodes.val)
    (depth_bound : max left.depth.val right.depth.val + 1 ≤ budget.depth.val) :
    ∃ metrics, finite.Metrics.joined left right budget product = ok (.Ok metrics) ∧
      metrics.width.val = (if product then left.width.val * right.width.val
        else left.width.val + right.width.val) ∧
      metrics.nodes.val = left.nodes.val + right.nodes.val + 1 ∧
      metrics.depth.val = max left.depth.val right.depth.val + 1 := by
  obtain ⟨metrics, width_value, nodes_value, depth_value, checked⟩ :=
    metrics_joined_checks left right budget product left_caps right_caps width_bound
  refine ⟨metrics, checked (.Ok ()) ?_, width_value, nodes_value, depth_value⟩
  apply (budget_check_ok budget metrics.nodes metrics.depth).mpr
  exact ⟨by omega, by omega⟩

theorem metrics_joined_overflow (left right : finite.Metrics) (budget : finite.Budget)
    (product : Bool) (bound : Usize.max < (if product then left.width.val * right.width.val
      else left.width.val + right.width.val)) :
    finite.Metrics.joined left right budget product = ok (.Err .Overflow) := by
  have width_call : finite.checked (if product then Usize.checked_mul left.width right.width
      else Usize.checked_add left.width right.width) = ok (.Err .Overflow) := by
    cases product with
    | false => exact checked_add_overflow left.width right.width bound
    | true => exact checked_mul_overflow left.width right.width bound
  cases product <;>
    simp_all only [finite.Metrics.joined, Bool.false_eq_true, ↓reduceIte,
      bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] <;> rfl

theorem metrics_joined_nodes (left right : finite.Metrics) (budget : finite.Budget)
    (product : Bool) (left_caps : left.nodes.val ≤ 193 ∧ left.depth.val ≤ 32)
    (right_caps : right.nodes.val ≤ 193 ∧ right.depth.val ≤ 32)
    (width_bound : (if product then left.width.val * right.width.val
      else left.width.val + right.width.val) ≤ Usize.max)
    (nodes_bound : budget.nodes.val < left.nodes.val + right.nodes.val + 1) :
    finite.Metrics.joined left right budget product = ok (.Err (.Limit .Nodes)) := by
  obtain ⟨metrics, _, nodes_value, _, checked⟩ :=
    metrics_joined_checks left right budget product left_caps right_caps width_bound
  apply checked (.Err (.Limit .Nodes))
  exact budget_check_nodes budget metrics.nodes metrics.depth (by omega)

theorem metrics_joined_depth (left right : finite.Metrics) (budget : finite.Budget)
    (product : Bool) (left_caps : left.nodes.val ≤ 193 ∧ left.depth.val ≤ 32)
    (right_caps : right.nodes.val ≤ 193 ∧ right.depth.val ≤ 32)
    (width_bound : (if product then left.width.val * right.width.val
      else left.width.val + right.width.val) ≤ Usize.max)
    (nodes_bound : left.nodes.val + right.nodes.val + 1 ≤ budget.nodes.val)
    (depth_bound : budget.depth.val < max left.depth.val right.depth.val + 1) :
    finite.Metrics.joined left right budget product = ok (.Err (.Limit .Depth)) := by
  obtain ⟨metrics, _, nodes_value, depth_value, checked⟩ :=
    metrics_joined_checks left right budget product left_caps right_caps width_bound
  apply checked (.Err (.Limit .Depth))
  exact budget_check_depth budget metrics.nodes metrics.depth (by omega) (by omega)

theorem join_ok {left right : finite.Code} (left_wf : Code.Wf left)
    (right_wf : Code.Wf right) (budget : finite.Budget) (budget_wf : Budget.Wf budget)
    (product : Bool)
    (width_bound : (if product then FiniteNormalizers.card (Code.code left) *
        FiniteNormalizers.card (Code.code right)
      else FiniteNormalizers.card (Code.code left) +
        FiniteNormalizers.card (Code.code right)) ≤ Usize.max)
    (nodes_bound : FiniteNormalizers.nodes (Code.code left) +
      FiniteNormalizers.nodes (Code.code right) + 1 ≤ budget.nodes.val)
    (depth_bound : max (FiniteNormalizers.depth (Code.code left))
      (FiniteNormalizers.depth (Code.code right)) + 1 ≤ budget.depth.val) :
    ∃ code, finite.Code.join left right budget product = ok (.Ok code) ∧ Code.Wf code ∧
      Code.code code = (if product then .product (Code.code left) (Code.code right)
        else .sum (Code.code left) (Code.code right)) ∧
      FiniteNormalizers.nodes (Code.code code) ≤ budget.nodes.val ∧
      FiniteNormalizers.depth (Code.code code) ≤ budget.depth.val := by
  simp only [Code.code] at width_bound nodes_bound depth_bound
  obtain ⟨lm, left_call, left_exact, left_nodes, left_depth⟩ := left_wf.metrics
  obtain ⟨rm, right_call, right_exact, right_nodes, right_depth⟩ := right_wf.metrics
  obtain ⟨metrics, metrics_call, width_value, nodes_value, depth_value⟩ :=
    metrics_joined_ok lm rm budget product ⟨left_nodes, left_depth⟩
      ⟨right_nodes, right_depth⟩
      (by simpa only [left_exact.width, right_exact.width] using width_bound)
      (by simpa only [left_exact.nodes, right_exact.nodes] using nodes_bound)
      (by simpa only [left_exact.depth, right_exact.depth] using depth_bound)
  let code : finite.Code := ⟨if product then .Product metrics left.node right.node
    else .Sum metrics left.node right.node⟩
  have exact_metrics : Metrics.Exact metrics (Code.code code) := by
    cases product with
    | false =>
        refine ⟨?_, ?_, ?_⟩
        · change metrics.width.val = FiniteNormalizers.card (Node.code left.node) +
            FiniteNormalizers.card (Node.code right.node)
          simpa only [Bool.false_eq_true, ↓reduceIte, left_exact.width, right_exact.width]
            using width_value
        · change metrics.nodes.val = 1 + FiniteNormalizers.nodes (Node.code left.node) +
            FiniteNormalizers.nodes (Node.code right.node)
          rw [← left_exact.nodes, ← right_exact.nodes]
          omega
        · change metrics.depth.val = 1 + max (FiniteNormalizers.depth (Node.code left.node))
            (FiniteNormalizers.depth (Node.code right.node))
          rw [← left_exact.depth, ← right_exact.depth]
          omega
    | true =>
        refine ⟨?_, ?_, ?_⟩
        · change metrics.width.val = FiniteNormalizers.card (Node.code left.node) *
            FiniteNormalizers.card (Node.code right.node)
          simpa only [↓reduceIte, left_exact.width, right_exact.width] using width_value
        · change metrics.nodes.val = 1 + FiniteNormalizers.nodes (Node.code left.node) +
            FiniteNormalizers.nodes (Node.code right.node)
          rw [← left_exact.nodes, ← right_exact.nodes]
          omega
        · change metrics.depth.val = 1 + max (FiniteNormalizers.depth (Node.code left.node))
            (FiniteNormalizers.depth (Node.code right.node))
          rw [← left_exact.depth, ← right_exact.depth]
          omega
  have nodes_cap : metrics.nodes.val ≤ 193 := by
    have := budget_wf.1
    rw [left_exact.nodes, right_exact.nodes] at nodes_value
    omega
  have depth_cap : metrics.depth.val ≤ 32 := by
    have := budget_wf.2
    rw [left_exact.depth, right_exact.depth] at depth_value
    omega
  have code_wf : Code.Wf code := by
    cases product with
    | false => exact Node.Wf.sum left_wf right_wf exact_metrics nodes_cap depth_cap
    | true => exact Node.Wf.product left_wf right_wf exact_metrics nodes_cap depth_cap
  refine ⟨code, ?_, code_wf, ?_, ?_, ?_⟩
  · simp only [finite.Code.join, left_call, right_call, bind_tc_ok, metrics_call]
    cases product <;> rfl
  · cases product <;> rfl
  · rw [← exact_metrics.nodes]
    rw [left_exact.nodes, right_exact.nodes] at nodes_value
    omega
  · rw [← exact_metrics.depth]
    rw [left_exact.depth, right_exact.depth] at depth_value
    omega

theorem join_refused_of_metrics {left right : finite.Code} (budget : finite.Budget)
    (product : Bool) (lm rm : finite.Metrics) (error : finite.Error)
    (left_call : finite.Node.metrics left.node = ok lm)
    (right_call : finite.Node.metrics right.node = ok rm)
    (metrics_call : finite.Metrics.joined lm rm budget product = ok (.Err error)) :
    finite.Code.join left right budget product = ok (.Err ⟨error, left, right⟩) := by
  simp only [finite.Code.join, left_call, right_call, bind_tc_ok, metrics_call]

theorem join_refusal_retains {left right : finite.Code} {budget : finite.Budget}
    {product : Bool} {refusal : finite.JoinRefusal}
    (returned : finite.Code.join left right budget product = ok (.Err refusal)) :
    refusal.left = left ∧ refusal.right = right := by
  obtain ⟨lm, left_call⟩ := Node.metrics_total left.node
  obtain ⟨rm, right_call⟩ := Node.metrics_total right.node
  simp only [finite.Code.join, left_call, right_call, bind_tc_ok] at returned
  cases computed : finite.Metrics.joined lm rm budget product <;>
    simp [computed] at returned
  rename_i result
  cases result <;> simp_all only [Result.ok.injEq, core.result.Result.Err.injEq]
  · cases product <;> simp_all
  · rw [← returned]
    exact ⟨rfl, rfl⟩

theorem join_overflow {left right : finite.Code} (left_wf : Code.Wf left)
    (right_wf : Code.Wf right) (budget : finite.Budget) (product : Bool)
    (bound : Usize.max < (if product then FiniteNormalizers.card (Code.code left) *
        FiniteNormalizers.card (Code.code right)
      else FiniteNormalizers.card (Code.code left) +
        FiniteNormalizers.card (Code.code right))) :
    finite.Code.join left right budget product = ok (.Err ⟨.Overflow, left, right⟩) := by
  obtain ⟨lm, left_call, left_exact, _, _⟩ := left_wf.metrics
  obtain ⟨rm, right_call, right_exact, _, _⟩ := right_wf.metrics
  apply join_refused_of_metrics budget product lm rm .Overflow left_call right_call
  apply metrics_joined_overflow
  simpa only [Code.code, left_exact.width, right_exact.width] using bound

theorem join_nodes {left right : finite.Code} (left_wf : Code.Wf left)
    (right_wf : Code.Wf right) (budget : finite.Budget) (product : Bool)
    (width_bound : (if product then FiniteNormalizers.card (Code.code left) *
        FiniteNormalizers.card (Code.code right)
      else FiniteNormalizers.card (Code.code left) +
        FiniteNormalizers.card (Code.code right)) ≤ Usize.max)
    (nodes_bound : budget.nodes.val < FiniteNormalizers.nodes (Code.code left) +
      FiniteNormalizers.nodes (Code.code right) + 1) :
    finite.Code.join left right budget product = ok (.Err ⟨.Limit .Nodes, left, right⟩) := by
  obtain ⟨lm, left_call, left_exact, left_nodes, left_depth⟩ := left_wf.metrics
  obtain ⟨rm, right_call, right_exact, right_nodes, right_depth⟩ := right_wf.metrics
  apply join_refused_of_metrics budget product lm rm (.Limit .Nodes) left_call right_call
  apply metrics_joined_nodes lm rm budget product ⟨left_nodes, left_depth⟩ ⟨right_nodes, right_depth⟩
  · simpa only [Code.code, left_exact.width, right_exact.width] using width_bound
  · simpa only [Code.code, left_exact.nodes, right_exact.nodes] using nodes_bound

theorem join_depth {left right : finite.Code} (left_wf : Code.Wf left)
    (right_wf : Code.Wf right) (budget : finite.Budget) (product : Bool)
    (width_bound : (if product then FiniteNormalizers.card (Code.code left) *
        FiniteNormalizers.card (Code.code right)
      else FiniteNormalizers.card (Code.code left) +
        FiniteNormalizers.card (Code.code right)) ≤ Usize.max)
    (nodes_bound : FiniteNormalizers.nodes (Code.code left) +
      FiniteNormalizers.nodes (Code.code right) + 1 ≤ budget.nodes.val)
    (depth_bound : budget.depth.val < max (FiniteNormalizers.depth (Code.code left))
      (FiniteNormalizers.depth (Code.code right)) + 1) :
    finite.Code.join left right budget product = ok (.Err ⟨.Limit .Depth, left, right⟩) := by
  obtain ⟨lm, left_call, left_exact, left_nodes, left_depth⟩ := left_wf.metrics
  obtain ⟨rm, right_call, right_exact, right_nodes, right_depth⟩ := right_wf.metrics
  apply join_refused_of_metrics budget product lm rm (.Limit .Depth) left_call right_call
  apply metrics_joined_depth lm rm budget product ⟨left_nodes, left_depth⟩ ⟨right_nodes, right_depth⟩
  · simpa only [Code.code, left_exact.width, right_exact.width] using width_bound
  · simpa only [Code.code, left_exact.nodes, right_exact.nodes] using nodes_bound
  · simpa only [Code.code, left_exact.depth, right_exact.depth] using depth_bound

theorem join_total {left right : finite.Code} (left_wf : Code.Wf left)
    (right_wf : Code.Wf right) (budget : finite.Budget) (budget_wf : Budget.Wf budget)
    (product : Bool) :
    ∃ result, finite.Code.join left right budget product = ok result := by
  by_cases width_bound : (if product then FiniteNormalizers.card (Code.code left) *
      FiniteNormalizers.card (Code.code right) else FiniteNormalizers.card (Code.code left) +
      FiniteNormalizers.card (Code.code right)) ≤ Usize.max
  · by_cases nodes_bound : FiniteNormalizers.nodes (Code.code left) +
        FiniteNormalizers.nodes (Code.code right) + 1 ≤ budget.nodes.val
    · by_cases depth_bound : max (FiniteNormalizers.depth (Code.code left))
          (FiniteNormalizers.depth (Code.code right)) + 1 ≤ budget.depth.val
      · obtain ⟨code, returned, _⟩ :=
          join_ok left_wf right_wf budget budget_wf product width_bound nodes_bound depth_bound
        exact ⟨.Ok code, returned⟩
      · exact ⟨.Err ⟨.Limit .Depth, left, right⟩,
          join_depth left_wf right_wf budget product width_bound nodes_bound (by omega)⟩
    · exact ⟨.Err ⟨.Limit .Nodes, left, right⟩,
        join_nodes left_wf right_wf budget product width_bound (by omega)⟩
  · exact ⟨.Err ⟨.Overflow, left, right⟩,
      join_overflow left_wf right_wf budget product (by omega)⟩

theorem join_success {left right : finite.Code} (left_wf : Code.Wf left)
    (right_wf : Code.Wf right) (budget : finite.Budget) (budget_wf : Budget.Wf budget)
    (product : Bool) {code : finite.Code}
    (returned : finite.Code.join left right budget product = ok (.Ok code)) :
    Code.Wf code ∧
      Code.code code = (if product then .product (Code.code left) (Code.code right)
        else .sum (Code.code left) (Code.code right)) ∧
      FiniteNormalizers.nodes (Code.code code) ≤ budget.nodes.val ∧
      FiniteNormalizers.depth (Code.code code) ≤ budget.depth.val := by
  by_cases width_bound : (if product then FiniteNormalizers.card (Code.code left) *
      FiniteNormalizers.card (Code.code right) else FiniteNormalizers.card (Code.code left) +
      FiniteNormalizers.card (Code.code right)) ≤ Usize.max
  · by_cases nodes_bound : FiniteNormalizers.nodes (Code.code left) +
        FiniteNormalizers.nodes (Code.code right) + 1 ≤ budget.nodes.val
    · by_cases depth_bound : max (FiniteNormalizers.depth (Code.code left))
          (FiniteNormalizers.depth (Code.code right)) + 1 ≤ budget.depth.val
      · obtain ⟨actual, actual_returned, actual_wf, actual_code, actual_nodes, actual_depth⟩ :=
          join_ok left_wf right_wf budget budget_wf product width_bound nodes_bound depth_bound
        rw [returned] at actual_returned
        have same : code = actual := by simpa only [Result.ok.injEq,
          core.result.Result.Ok.injEq] using actual_returned
        subst code
        exact ⟨actual_wf, actual_code, actual_nodes, actual_depth⟩
      · have refused := join_depth left_wf right_wf budget product width_bound nodes_bound (by omega)
        rw [returned] at refused
        cases refused
    · have refused := join_nodes left_wf right_wf budget product width_bound (by omega)
      rw [returned] at refused
      cases refused
  · have refused := join_overflow left_wf right_wf budget product (by omega)
    rw [returned] at refused
    cases refused

theorem join_refusal_reason {left right : finite.Code} (left_wf : Code.Wf left)
    (right_wf : Code.Wf right) (budget : finite.Budget) (budget_wf : Budget.Wf budget)
    (product : Bool) {refusal : finite.JoinRefusal}
    (returned : finite.Code.join left right budget product = ok (.Err refusal)) :
    (refusal.error = .Overflow ∧ Usize.max < (if product then
      FiniteNormalizers.card (Code.code left) * FiniteNormalizers.card (Code.code right)
      else FiniteNormalizers.card (Code.code left) + FiniteNormalizers.card (Code.code right))) ∨
    (refusal.error = .Limit .Nodes ∧ (if product then
      FiniteNormalizers.card (Code.code left) * FiniteNormalizers.card (Code.code right)
      else FiniteNormalizers.card (Code.code left) + FiniteNormalizers.card (Code.code right)) ≤
        Usize.max ∧ budget.nodes.val < FiniteNormalizers.nodes (Code.code left) +
          FiniteNormalizers.nodes (Code.code right) + 1) ∨
    (refusal.error = .Limit .Depth ∧ (if product then
      FiniteNormalizers.card (Code.code left) * FiniteNormalizers.card (Code.code right)
      else FiniteNormalizers.card (Code.code left) + FiniteNormalizers.card (Code.code right)) ≤
        Usize.max ∧ FiniteNormalizers.nodes (Code.code left) +
          FiniteNormalizers.nodes (Code.code right) + 1 ≤ budget.nodes.val ∧
        budget.depth.val < max (FiniteNormalizers.depth (Code.code left))
          (FiniteNormalizers.depth (Code.code right)) + 1) := by
  by_cases width_bound : (if product then FiniteNormalizers.card (Code.code left) *
      FiniteNormalizers.card (Code.code right) else FiniteNormalizers.card (Code.code left) +
      FiniteNormalizers.card (Code.code right)) ≤ Usize.max
  · by_cases nodes_bound : FiniteNormalizers.nodes (Code.code left) +
        FiniteNormalizers.nodes (Code.code right) + 1 ≤ budget.nodes.val
    · by_cases depth_bound : max (FiniteNormalizers.depth (Code.code left))
          (FiniteNormalizers.depth (Code.code right)) + 1 ≤ budget.depth.val
      · obtain ⟨code, accepted, _⟩ :=
          join_ok left_wf right_wf budget budget_wf product width_bound nodes_bound depth_bound
        rw [returned] at accepted
        cases accepted
      · have refused := join_depth left_wf right_wf budget product width_bound nodes_bound (by omega)
        rw [returned] at refused
        simp only [Result.ok.injEq, core.result.Result.Err.injEq] at refused
        exact Or.inr (Or.inr ⟨congrArg finite.JoinRefusal.error refused,
          width_bound, nodes_bound, by omega⟩)
    · have refused := join_nodes left_wf right_wf budget product width_bound (by omega)
      rw [returned] at refused
      simp only [Result.ok.injEq, core.result.Result.Err.injEq] at refused
      exact Or.inr (Or.inl ⟨congrArg finite.JoinRefusal.error refused, width_bound, by omega⟩)
  · have refused := join_overflow left_wf right_wf budget product (by omega)
    rw [returned] at refused
    simp only [Result.ok.injEq, core.result.Result.Err.injEq] at refused
    exact Or.inl ⟨congrArg finite.JoinRefusal.error refused, by omega⟩

theorem sum_success {left right : finite.Code} (left_wf : Code.Wf left)
    (right_wf : Code.Wf right) (budget : finite.Budget) (budget_wf : Budget.Wf budget)
    {code : finite.Code} (returned : finite.Code.sum left right budget = ok (.Ok code)) :
    Code.Wf code ∧ Code.code code = .sum (Code.code left) (Code.code right) ∧
      FiniteNormalizers.nodes (Code.code code) ≤ budget.nodes.val ∧
      FiniteNormalizers.depth (Code.code code) ≤ budget.depth.val := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    join_success left_wf right_wf budget budget_wf false returned

theorem product_success {left right : finite.Code} (left_wf : Code.Wf left)
    (right_wf : Code.Wf right) (budget : finite.Budget) (budget_wf : Budget.Wf budget)
    {code : finite.Code} (returned : finite.Code.product left right budget = ok (.Ok code)) :
    Code.Wf code ∧ Code.code code = .product (Code.code left) (Code.code right) ∧
      FiniteNormalizers.nodes (Code.code code) ≤ budget.nodes.val ∧
      FiniteNormalizers.depth (Code.code code) ≤ budget.depth.val := by
  simpa only [↓reduceIte] using join_success left_wf right_wf budget budget_wf true returned

theorem sum_total {left right : finite.Code} (left_wf : Code.Wf left)
    (right_wf : Code.Wf right) (budget : finite.Budget) (budget_wf : Budget.Wf budget) :
    ∃ result, finite.Code.sum left right budget = ok result :=
  join_total left_wf right_wf budget budget_wf false

theorem product_total {left right : finite.Code} (left_wf : Code.Wf left)
    (right_wf : Code.Wf right) (budget : finite.Budget) (budget_wf : Budget.Wf budget) :
    ∃ result, finite.Code.product left right budget = ok result :=
  join_total left_wf right_wf budget budget_wf true

theorem refusal_error (refusal : finite.JoinRefusal) :
    finite.JoinRefusal.impl.error refusal = ok refusal.error := rfl

theorem refusal_parts (refusal : finite.JoinRefusal) :
    finite.JoinRefusal.into_parts refusal = ok (refusal.error, refusal.left, refusal.right) := rfl

end Minerva.Verification.VavFinite

/-- info: 'Minerva.Verification.VavFinite.budget_new_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.budget_new_ok

/-- info: 'Minerva.Verification.VavFinite.budget_new_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.budget_new_nodes

/-- info: 'Minerva.Verification.VavFinite.budget_new_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.budget_new_depth

/-- info: 'Minerva.Verification.VavFinite.budget_new_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.budget_new_wf

/-- info: 'Minerva.Verification.VavFinite.budget_max_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.budget_max_wf

/-- info: 'Minerva.Verification.VavFinite.budget_check_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.budget_check_ok

/-- info: 'Minerva.Verification.VavFinite.budget_check_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.budget_check_nodes

/-- info: 'Minerva.Verification.VavFinite.budget_check_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.budget_check_depth

/-- info: 'Minerva.Verification.VavFinite.budget_new_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.budget_new_total

/-- info: 'Minerva.Verification.VavFinite.budget_check_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.budget_check_total

/-- info: 'Minerva.Verification.VavFinite.fin_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.fin_ok

/-- info: 'Minerva.Verification.VavFinite.fin_wf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.fin_wf

/-- info: 'Minerva.Verification.VavFinite.fin_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.fin_iff

/-- info: 'Minerva.Verification.VavFinite.fin_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.fin_total

/-- info: 'Minerva.Verification.VavFinite.fin_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.fin_success

/-- info: 'Minerva.Verification.VavFinite.metrics_joined_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.metrics_joined_checks

/-- info: 'Minerva.Verification.VavFinite.metrics_joined_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.metrics_joined_ok

/-- info: 'Minerva.Verification.VavFinite.metrics_joined_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.metrics_joined_overflow

/-- info: 'Minerva.Verification.VavFinite.metrics_joined_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.metrics_joined_nodes

/-- info: 'Minerva.Verification.VavFinite.metrics_joined_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.metrics_joined_depth

/-- info: 'Minerva.Verification.VavFinite.join_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.join_ok

/-- info: 'Minerva.Verification.VavFinite.join_refused_of_metrics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.join_refused_of_metrics

/-- info: 'Minerva.Verification.VavFinite.join_refusal_retains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.join_refusal_retains

/-- info: 'Minerva.Verification.VavFinite.join_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.join_overflow

/-- info: 'Minerva.Verification.VavFinite.join_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.join_nodes

/-- info: 'Minerva.Verification.VavFinite.join_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.join_depth

/-- info: 'Minerva.Verification.VavFinite.join_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.join_total

/-- info: 'Minerva.Verification.VavFinite.join_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.join_success

/-- info: 'Minerva.Verification.VavFinite.join_refusal_reason' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.join_refusal_reason

/-- info: 'Minerva.Verification.VavFinite.sum_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.sum_success

/-- info: 'Minerva.Verification.VavFinite.product_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.product_success

/-- info: 'Minerva.Verification.VavFinite.sum_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.sum_total

/-- info: 'Minerva.Verification.VavFinite.product_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.product_total

/-- info: 'Minerva.Verification.VavFinite.refusal_error' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.refusal_error

/-- info: 'Minerva.Verification.VavFinite.refusal_parts' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.refusal_parts

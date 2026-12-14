import Vav.Funs
import Minerva.Affect.DependentCode.FiniteNormalizers

/-! Recursive invariants for the actual extracted finite-code representation.

Generated constructors can forge private Rust fields. `Code.Wf` excludes such
caches; each child is checked independently, including below zero products.
Rust refusal remains inside the outer Aeneas result. Allocation success is
outside the generated graph's correspondence boundary.
-/

open Aeneas Aeneas.Std Result vav_core
open Minerva.Affect.DependentCode

namespace Minerva.Verification.VavFinite

def Node.code : finite.Node → FiniteNormalizers.Code
  | .Fin width => .fin width.val
  | .Sum _ left right => .sum (Node.code left) (Node.code right)
  | .Product _ left right => .product (Node.code left) (Node.code right)

structure Metrics.Exact (metrics : finite.Metrics) (code : FiniteNormalizers.Code) : Prop where
  width : metrics.width.val = FiniteNormalizers.card code
  nodes : metrics.nodes.val = FiniteNormalizers.nodes code
  depth : metrics.depth.val = FiniteNormalizers.depth code

inductive Node.Wf : finite.Node → Prop where
  | fin (width : Usize) : Wf (.Fin width)
  | sum {metrics : finite.Metrics} {left right : finite.Node}
      (left_wf : Wf left) (right_wf : Wf right)
      (exact_metrics : Metrics.Exact metrics (.sum (Node.code left) (Node.code right)))
      (nodes : metrics.nodes.val ≤ 193) (depth : metrics.depth.val ≤ 32) :
      Wf (.Sum metrics left right)
  | product {metrics : finite.Metrics} {left right : finite.Node}
      (left_wf : Wf left) (right_wf : Wf right)
      (exact_metrics : Metrics.Exact metrics (.product (Node.code left) (Node.code right)))
      (nodes : metrics.nodes.val ≤ 193) (depth : metrics.depth.val ≤ 32) :
      Wf (.Product metrics left right)

def Code.Wf (code : finite.Code) : Prop := Node.Wf code.node

def Code.code (code : finite.Code) : FiniteNormalizers.Code := Node.code code.node

def Budget.Wf (budget : finite.Budget) : Prop :=
  budget.nodes.val ≤ 193 ∧ budget.depth.val ≤ 32

def Normal.Wf (normal : finite.Normal) : Prop := normal.rank.val < normal.width.val

def Normal.At (code : finite.Code) (normal : finite.Normal)
    (index : Fin (FiniteNormalizers.card (Code.code code))) : Prop :=
  normal.width.val = FiniteNormalizers.card (Code.code code) ∧ normal.rank.val = index.val

def Node.WidthsFit : finite.Node → Prop
  | .Fin width => width.val ≤ Usize.max
  | .Sum _ left right =>
      FiniteNormalizers.card (.sum (Node.code left) (Node.code right)) ≤ Usize.max ∧
        Node.WidthsFit left ∧ Node.WidthsFit right
  | .Product _ left right =>
      FiniteNormalizers.card (.product (Node.code left) (Node.code right)) ≤ Usize.max ∧
        Node.WidthsFit left ∧ Node.WidthsFit right

theorem Node.metrics_total (node : finite.Node) :
    ∃ metrics, finite.Node.metrics node = ok metrics := by
  cases node <;> exact ⟨_, rfl⟩

theorem Node.Wf.metrics {node : finite.Node} (wf : Node.Wf node) :
    ∃ metrics, finite.Node.metrics node = ok metrics ∧
      Metrics.Exact metrics (Node.code node) ∧
      metrics.nodes.val ≤ 193 ∧ metrics.depth.val ≤ 32 := by
  cases wf with
  | fin width =>
      exact ⟨⟨width, 1#usize, 1#usize⟩, rfl, ⟨rfl, rfl, rfl⟩, by norm_num, by norm_num⟩
  | sum _ _ exact_metrics nodes depth => exact ⟨_, rfl, exact_metrics, nodes, depth⟩
  | product _ _ exact_metrics nodes depth => exact ⟨_, rfl, exact_metrics, nodes, depth⟩

theorem Node.Wf.card_fit {node : finite.Node} (wf : Node.Wf node) :
    FiniteNormalizers.card (Node.code node) ≤ Usize.max := by
  obtain ⟨metrics, _, exact_metrics, _, _⟩ := wf.metrics
  rw [← exact_metrics.width]
  scalar_tac

theorem Node.Wf.caps {node : finite.Node} (wf : Node.Wf node) :
    FiniteNormalizers.nodes (Node.code node) ≤ 193 ∧
      FiniteNormalizers.depth (Node.code node) ≤ 32 := by
  obtain ⟨metrics, _, exact_metrics, nodes, depth⟩ := wf.metrics
  exact ⟨exact_metrics.nodes ▸ nodes, exact_metrics.depth ▸ depth⟩

theorem Node.Wf.widths_fit {node : finite.Node} (wf : Node.Wf node) : Node.WidthsFit node := by
  induction wf with
  | fin width => dsimp [Node.WidthsFit]; scalar_tac
  | sum _ _ exact_metrics _ _ ih_left ih_right =>
      refine ⟨?_, ih_left, ih_right⟩
      rw [← exact_metrics.width]
      scalar_tac
  | product _ _ exact_metrics _ _ ih_left ih_right =>
      refine ⟨?_, ih_left, ih_right⟩
      rw [← exact_metrics.width]
      scalar_tac

inductive Realizes : (node : finite.Node) → finite.Value →
    FiniteNormalizers.El (Node.code node) → Prop where
  | index {width index : Usize} {value : Fin width.val}
      (same : index.val = value.val) : Realizes (.Fin width) (.Index index) value
  | left {metrics : finite.Metrics} {left right : finite.Node} {raw : finite.Value}
      {value : FiniteNormalizers.El (Node.code left)} (child : Realizes left raw value) :
      Realizes (.Sum metrics left right) (.Left raw) (Sum.inl value)
  | right {metrics : finite.Metrics} {left right : finite.Node} {raw : finite.Value}
      {value : FiniteNormalizers.El (Node.code right)} (child : Realizes right raw value) :
      Realizes (.Sum metrics left right) (.Right raw) (Sum.inr value)
  | pair {metrics : finite.Metrics} {left right : finite.Node} {first second : finite.Value}
      {a : FiniteNormalizers.El (Node.code left)} {b : FiniteNormalizers.El (Node.code right)}
      (first_value : Realizes left first a) (second_value : Realizes right second b) :
      Realizes (.Product metrics left right) (.Pair first second) (a, b)

theorem Realizes.exists_raw {node : finite.Node} (wf : Node.Wf node)
    (value : FiniteNormalizers.El (Node.code node)) : ∃ raw, Realizes node raw value := by
  induction wf with
  | fin width =>
      let index := Usize.ofNatCore value.val (by have := value.isLt; scalar_tac)
      exact ⟨.Index index, .index rfl⟩
  | sum _ _ _ _ _ ih_left ih_right =>
      cases value with
      | inl value => obtain ⟨raw, rel⟩ := ih_left value; exact ⟨.Left raw, .left rel⟩
      | inr value => obtain ⟨raw, rel⟩ := ih_right value; exact ⟨.Right raw, .right rel⟩
  | product _ _ _ _ _ ih_left ih_right =>
      obtain ⟨first, left_rel⟩ := ih_left value.1
      obtain ⟨second, right_rel⟩ := ih_right value.2
      exact ⟨.Pair first second, .pair left_rel right_rel⟩

def Value.nodes : finite.Value → Nat
  | .Index _ => 1
  | .Left child | .Right child => 1 + Value.nodes child
  | .Pair first second => 1 + Value.nodes first + Value.nodes second

def Value.depth : finite.Value → Nat
  | .Index _ => 1
  | .Left child | .Right child => 1 + Value.depth child
  | .Pair first second => 1 + max (Value.depth first) (Value.depth second)

theorem Realizes.bounds {node : finite.Node} {raw : finite.Value}
    {value : FiniteNormalizers.El (Node.code node)} (realizes : Realizes node raw value) :
    Value.nodes raw ≤ FiniteNormalizers.nodes (Node.code node) ∧
      Value.depth raw ≤ FiniteNormalizers.depth (Node.code node) := by
  induction realizes with
  | index same => exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  | left child ih =>
      simp only [Value.nodes, Value.depth, Node.code, FiniteNormalizers.nodes_sum,
        FiniteNormalizers.depth_sum]
      exact ⟨by omega, Nat.add_le_add_left (ih.2.trans (Nat.le_max_left _ _)) 1⟩
  | right child ih =>
      simp only [Value.nodes, Value.depth, Node.code, FiniteNormalizers.nodes_sum,
        FiniteNormalizers.depth_sum]
      exact ⟨by omega, Nat.add_le_add_left (ih.2.trans (Nat.le_max_right _ _)) 1⟩
  | pair first second ih_first ih_second =>
      simp only [Value.nodes, Value.depth, Node.code, FiniteNormalizers.nodes_product,
        FiniteNormalizers.depth_product]
      exact ⟨by omega, Nat.add_le_add_left (max_le_max ih_first.2 ih_second.2) 1⟩

theorem Realizes.raw_unique {node : finite.Node} {first second : finite.Value}
    {value : FiniteNormalizers.El (Node.code node)}
    (left : Realizes node first value) (right : Realizes node second value) : first = second := by
  induction left generalizing second with
  | index same =>
      cases right with
      | index other => exact congrArg finite.Value.Index (UScalar.eq_of_val_eq (same.trans other.symm))
  | left child ih =>
      cases right with
      | left other => exact congrArg finite.Value.Left (ih other)
  | right child ih =>
      cases right with
      | right other => exact congrArg finite.Value.Right (ih other)
  | pair first second ih_first ih_second =>
      cases right with
      | pair other_first other_second =>
          exact congrArg₂ finite.Value.Pair (ih_first other_first) (ih_second other_second)

theorem Realizes.value_unique {node : finite.Node} {raw : finite.Value}
    {first second : FiniteNormalizers.El (Node.code node)}
    (left : Realizes node raw first) (right : Realizes node raw second) : first = second := by
  induction left with
  | index same =>
      cases right with
      | index other => exact Fin.ext (same.symm.trans other)
  | left child ih =>
      cases right with
      | left other => exact congrArg Sum.inl (ih other)
  | right child ih =>
      cases right with
      | right other => exact congrArg Sum.inr (ih other)
  | pair first second ih_first ih_second =>
      cases right with
      | pair other_first other_second =>
          exact congrArg₂ Prod.mk (ih_first other_first) (ih_second other_second)

theorem Normal.At.wf {code : finite.Code} {normal : finite.Normal}
    {index : Fin (FiniteNormalizers.card (Code.code code))} (at_index : Normal.At code normal index) :
    Normal.Wf normal := by
  dsimp [Normal.Wf]
  rw [at_index.1, at_index.2]
  exact index.isLt

theorem Normal.At.unique {code : finite.Code} {first second : finite.Normal}
    {index : Fin (FiniteNormalizers.card (Code.code code))}
    (left : Normal.At code first index) (right : Normal.At code second index) : first = second := by
  cases first with
  | mk first_width first_rank =>
      cases second with
      | mk second_width second_rank =>
          exact congrArg₂ finite.Normal.mk
            (UScalar.eq_of_val_eq (left.1.trans right.1.symm))
            (UScalar.eq_of_val_eq (left.2.trans right.2.symm))

end Minerva.Verification.VavFinite

/-- info: 'Minerva.Verification.VavFinite.Node.code' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.code

/-- info: 'Minerva.Verification.VavFinite.Metrics.Exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Metrics.Exact

/-- info: 'Minerva.Verification.VavFinite.Node.Wf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.Wf

/-- info: 'Minerva.Verification.VavFinite.Code.Wf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.Wf

/-- info: 'Minerva.Verification.VavFinite.Code.code' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Code.code

/-- info: 'Minerva.Verification.VavFinite.Budget.Wf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Budget.Wf

/-- info: 'Minerva.Verification.VavFinite.Normal.Wf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Normal.Wf

/-- info: 'Minerva.Verification.VavFinite.Normal.At' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Normal.At

/-- info: 'Minerva.Verification.VavFinite.Node.WidthsFit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.WidthsFit

/-- info: 'Minerva.Verification.VavFinite.Node.metrics_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.metrics_total

/-- info: 'Minerva.Verification.VavFinite.Node.Wf.metrics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.Wf.metrics

/-- info: 'Minerva.Verification.VavFinite.Node.Wf.card_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.Wf.card_fit

/-- info: 'Minerva.Verification.VavFinite.Node.Wf.caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.Wf.caps

/-- info: 'Minerva.Verification.VavFinite.Node.Wf.widths_fit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Node.Wf.widths_fit

/-- info: 'Minerva.Verification.VavFinite.Realizes' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Realizes

/-- info: 'Minerva.Verification.VavFinite.Realizes.exists_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Realizes.exists_raw

/-- info: 'Minerva.Verification.VavFinite.Value.nodes' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Value.nodes

/-- info: 'Minerva.Verification.VavFinite.Value.depth' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Value.depth

/-- info: 'Minerva.Verification.VavFinite.Realizes.bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Realizes.bounds

/-- info: 'Minerva.Verification.VavFinite.Realizes.raw_unique' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Realizes.raw_unique

/-- info: 'Minerva.Verification.VavFinite.Realizes.value_unique' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Realizes.value_unique

/-- info: 'Minerva.Verification.VavFinite.Normal.At.wf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Normal.At.wf

/-- info: 'Minerva.Verification.VavFinite.Normal.At.unique' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavFinite.Normal.At.unique

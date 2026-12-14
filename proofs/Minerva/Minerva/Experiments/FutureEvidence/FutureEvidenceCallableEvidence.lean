import Minerva.Experiments.FutureEvidence.FutureEvidenceEndpointPruning
import MinervaOrder.FutureEvidenceUnitCallableCapacity

/-!
# Applying and pruning native evidence of represented callables

Application transports whole callable values before selecting their outputs.
Finite rows construct native inputs by direct image; later identity merging is
allowed. Pruning preserves the observed endpoint, not arbitrary later masks.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory
open scoped Classical

universe u

variable {C : Type u} [Category.{u} C] {B : C ⥤ Type u} {root : C}

noncomputable def Behavior.immediateRow (row : Finset (B.obj root)) : Behavior B root := by
  classical
  refine ⟨fun {target} f => row.image (B.map f), ?_⟩
  intro target endpoint f g b image_member
  obtain ⟨value, member, rfl⟩ := Finset.mem_image.mp image_member
  exact Finset.mem_image.mpr ⟨value, member, B.map_comp_apply f g value⟩

theorem Behavior.immediateRow_current (row : Finset (B.obj root)) :
    (Behavior.immediateRow row).app (𝟙 root) = row := by
  classical
  change row.image (fun value => B.map (𝟙 root) value) = row
  have identity : (fun value => B.map (𝟙 root) value) = id := by
    funext value
    exact B.map_id_apply root value
  rw [identity, Finset.image_id]

theorem Behavior.immediateRow_future (row : Finset (B.obj root))
    {target : C} (f : root ⟶ target) :
    (Behavior.immediateRow row).app f = row.image (B.map f) := rfl

namespace Polynomial.Unrestricted.Callable

variable {Atom : Type u} [DecidableEq Atom] {D : Finset Atom ⥤ Type u}
variable {arity : Nat} {source target : Finset Atom}

noncomputable def evidenceApply (evidence : Behavior (diagram D arity) source)
    (input : Input D arity source) : Behavior D source := by
  classical
  refine ⟨fun {target} f => (evidence.app f).biUnion
    (fun value => (value.apply (input.restrict f)).app (𝟙 target)), ?_⟩
  intro target endpoint f g b member
  obtain ⟨value, selected, member⟩ := Finset.mem_biUnion.mp member
  refine Finset.mem_biUnion.mpr ⟨value.restrict g, evidence.transport f g selected, ?_⟩
  have transported : D.map g b ∈ ((value.apply (input.restrict f)).restrict g).app (𝟙 endpoint) := by
    simpa only [Behavior.restrict, Category.id_comp, Category.comp_id] using
      (value.apply (input.restrict f)).transport (𝟙 target) g member
  rw [Value.apply_restrict, Input.restrict_comp] at transported
  exact transported

theorem mem_evidenceApply (evidence : Behavior (diagram D arity) source)
    (input : Input D arity source) (f : source ⟶ target) (b : D.obj target) :
    b ∈ (evidenceApply evidence input).app f ↔
      ∃ value ∈ evidence.app f, b ∈ (value.apply (input.restrict f)).app (𝟙 target) := by
  classical
  exact Finset.mem_biUnion

theorem evidenceApply_restrict (evidence : Behavior (diagram D arity) source)
    (input : Input D arity source) (f : source ⟶ target) :
    (evidenceApply evidence input).restrict f =
      evidenceApply (evidence.restrict f) (input.restrict f) := by
  apply Behavior.ext
  intro endpoint g
  rfl

namespace Unit

open Coefficients Endpoint Seeds

variable {inputs masks size : Nat}

theorem current_evidenceApply (evidence : Behavior (diagram (unitDisplay Atom) 1) source)
    (input : Behavior (unitDisplay Atom) source) :
    decide (PUnit.unit ∈ (evidenceApply evidence (fun _ => input)).app (𝟙 source)) =
      decide (∃ value ∈ evidence.app (𝟙 source),
        current value (decide (PUnit.unit ∈ input.app (𝟙 source))) = true) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [mem_evidenceApply, Input.restrict_id]
  apply exists_congr
  intro value
  rw [← current_apply value input, decide_eq_true_eq]

noncomputable def rootEnvironment (data : Fin inputs → Behavior (unitDisplay Atom) source)
    (rows : Fin masks → Behavior (diagram (unitDisplay Atom) 1) source) :
    Environment (Unary Atom source) inputs masks := by
  classical
  exact ⟨fun i => decide (PUnit.unit ∈ (data i).app (𝟙 source)),
    fun i => (rows i).app (𝟙 source), current⟩

noncomputable def nodeNative (data : Fin inputs → Behavior (unitDisplay Atom) source)
    (rows : Fin masks → Behavior (diagram (unitDisplay Atom) 1) source)
    (previous : Fin size → Behavior (unitDisplay Atom) source) :
    Node (Unary Atom source) inputs masks size → Behavior (unitDisplay Atom) source
  | .constant bit => if bit then Behavior.immediateRow {PUnit.unit} else Behavior.empty
  | .input index => data index
  | .union left right => (previous left).union (previous right)
  | .inter left right => nativeMeet (previous left) (previous right)
  | .call value argument => value.apply (fun _ => previous argument)
  | .app evidence argument =>
      evidenceApply (evidence.eval Behavior.immediateRow rows) (fun _ => previous argument)

theorem nodeNative_current (node : Node (Unary Atom source) inputs masks size)
    (data : Fin inputs → Behavior (unitDisplay Atom) source)
    (rows : Fin masks → Behavior (diagram (unitDisplay Atom) 1) source)
    (previous : Fin size → Behavior (unitDisplay Atom) source) :
    decide (PUnit.unit ∈ (nodeNative data rows previous node).app (𝟙 source)) =
      node.eval (rootEnvironment data rows)
        (fun i => decide (PUnit.unit ∈ (previous i).app (𝟙 source))) := by
  classical
  cases node with
  | constant bit => cases bit <;> simp [nodeNative, Node.eval, Behavior.empty, Behavior.immediateRow_current]
  | input index => rfl
  | union left right => simp [nodeNative, Node.eval, Behavior.union]
  | inter left right => simp [nodeNative, Node.eval, nativeMeet]
  | call value argument => exact current_apply value (previous argument)
  | app evidence argument =>
    rw [nodeNative, current_evidenceApply]
    have same : (evidence.eval Behavior.immediateRow rows).app (𝟙 source) =
        evidence.evalRows id (fun i => (rows i).app (𝟙 source)) := by
      rw [← Expr.evalRows_native]
      simp only [Behavior.immediateRow_current]
      rfl
    rw [same]
    rfl

noncomputable def graphNative (data : Fin inputs → Behavior (unitDisplay Atom) source)
    (rows : Fin masks → Behavior (diagram (unitDisplay Atom) 1) source) :
    {size : Nat} → Graph (Unary Atom source) inputs masks size →
      Fin size → Behavior (unitDisplay Atom) source
  | _, .empty => Fin.elim0
  | _, .snoc previous node =>
      Fin.lastCases (nodeNative data rows (graphNative data rows previous) node)
        (graphNative data rows previous)

theorem graphNative_current (graph : Graph (Unary Atom source) inputs masks size)
    (data : Fin inputs → Behavior (unitDisplay Atom) source)
    (rows : Fin masks → Behavior (diagram (unitDisplay Atom) 1) source) :
    (fun i => decide (PUnit.unit ∈ (graphNative data rows graph i).app (𝟙 source))) =
      graph.eval (rootEnvironment data rows) := by
  classical
  induction graph with
  | empty => funext i; exact Fin.elim0 i
  | snoc previous node ih =>
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [graphNative, Graph.eval, Fin.lastCases_last]
      rw [nodeNative_current]
      exact congrArg (fun bits => node.eval (rootEnvironment data rows) bits) ih
    · intro index
      simpa only [graphNative, Graph.eval, Fin.lastCases_castSucc] using congrFun ih index

theorem native_row_pruning (graph : Graph (Unary Atom source) inputs masks size)
    (data : Fin inputs → Behavior (unitDisplay Atom) source)
    (rows : Fin masks → Behavior (diagram (unitDisplay Atom) 1) source)
    (named : Finset (Unary Atom source)) (has_top : top source ∈ named) :
    ∃ selected : Finset (Unary Atom source),
      ∃ replacement : Fin masks → Behavior (diagram (unitDisplay Atom) 1) source,
        selected.card ≤ graph.appCount ∧
        (∀ value ∈ selected, value ∉ named ∧ current value = id) ∧
        graph.eval (rootEnvironment data replacement) = graph.eval (rootEnvironment data rows) ∧
        (∀ i, (replacement i).app (𝟙 source) = (rows i).app (𝟙 source) ∩ (named ∪ selected)) ∧
        (∀ i target (f : source ⟶ target), (replacement i).app f =
          ((rows i).app (𝟙 source) ∩ (named ∪ selected)).image (fun value => value.restrict f)) := by
  classical
  let env := rootEnvironment data rows
  have anchored : ∀ value, env.call value false = true → value ∈ named := by
    intro value active
    rw [top_unique value active]
    exact has_top
  obtain ⟨selected, bound, identity, preserves, _⟩ := graph.prune_endpoint env named anchored
  let replacement (i : Fin masks) : Behavior (diagram (unitDisplay Atom) 1) source :=
    Behavior.immediateRow ((env.prune (named ∪ selected)).rows i)
  have same : rootEnvironment data replacement = env.prune (named ∪ selected) := by
    simp only [rootEnvironment, replacement, Behavior.immediateRow_current, Environment.prune, env]
  refine ⟨selected, replacement, bound, identity, ?_, ?_, ?_⟩
  · rw [same]
    exact preserves
  · intro i
    exact Behavior.immediateRow_current _
  · intro i target f
    rfl

theorem native_graph_pruning (graph : Graph (Unary Atom source) inputs masks size)
    (data : Fin inputs → Behavior (unitDisplay Atom) source)
    (rows : Fin masks → Behavior (diagram (unitDisplay Atom) 1) source)
    (named : Finset (Unary Atom source)) (has_top : top source ∈ named) :
    ∃ selected : Finset (Unary Atom source),
      ∃ replacement : Fin masks → Behavior (diagram (unitDisplay Atom) 1) source,
        selected.card ≤ graph.appCount ∧
        (∀ value ∈ selected, value ∉ named ∧ current value = id) ∧
        (∀ i, (graphNative data replacement graph i).app (𝟙 source) =
          (graphNative data rows graph i).app (𝟙 source)) ∧
        (∀ i target (f : source ⟶ target), (replacement i).app f =
          ((rows i).app (𝟙 source) ∩ (named ∪ selected)).image (fun value => value.restrict f)) := by
  classical
  obtain ⟨selected, replacement, bound, identity, preserves, _, future⟩ :=
    native_row_pruning graph data rows named has_top
  refine ⟨selected, replacement, bound, identity, ?_, future⟩
  intro i
  apply Finset.ext
  intro value
  have unique : value = PUnit.unit := Subsingleton.elim _ _
  subst value
  have same := congrFun ((graphNative_current graph data replacement).trans
    (preserves.trans (graphNative_current graph data rows).symm)) i
  exact decide_eq_decide.mp same

end Unit
end Polynomial.Unrestricted.Callable
end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.immediateRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.immediateRow

/-- info: 'MinervaOrder.FutureEvidence.Behavior.immediateRow_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.immediateRow_current

/-- info: 'MinervaOrder.FutureEvidence.Behavior.immediateRow_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.immediateRow_future

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.evidenceApply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.evidenceApply

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.mem_evidenceApply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.mem_evidenceApply

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.evidenceApply_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.evidenceApply_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.current_evidenceApply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.current_evidenceApply

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.nodeNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.nodeNative

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.nodeNative_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.nodeNative_current

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.graphNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.graphNative

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.graphNative_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.graphNative_current

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.native_row_pruning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.native_row_pruning

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.native_graph_pruning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Unit.native_graph_pruning

import Minerva.Experiments.FutureEvidence.FutureEvidenceCallableBindingsGraph

/-!
# Source callable identities lower before evidence set operations

Different source IDs may decode to the same callable. Map literal identity sets
before evaluating their intersections; only the class-to-value map is injective.
The native comparison retains arbitrary input data and evidence rows.
-/

namespace MinervaOrder.FutureEvidence.Polynomial

namespace Endpoint

variable {Source Target Next : Type*} [DecidableEq Target] [DecidableEq Next]
variable {inputs masks size : Nat}

def Node.mapCallables (map : Source → Target) :
    Node Source inputs masks size → Node Target inputs masks size
  | .constant value => .constant value
  | .input index => .input index
  | .union left right => .union left right
  | .inter left right => .inter left right
  | .call value argument => .call (map value) argument
  | .app evidence argument => .app (evidence.map (Finset.image map)) argument

theorem Node.mapCallables_relabel (node : Node Source inputs masks size)
    (map : Source → Target) (rename : Target ↪ Next) :
    (node.mapCallables map).relabel rename = node.mapCallables (fun value => rename (map value)) := by
  cases node with
  | constant value | input index | union left right | inter left right | call value argument => rfl
  | app evidence argument =>
    simp only [mapCallables, relabel]
    congr 1
    induction evidence <;> simp_all [Expr.map, Finset.map_eq_image, Finset.image_image, Function.comp_def]

def Graph.mapCallables (map : Source → Target) :
    {size : Nat} → Graph Source inputs masks size → Graph Target inputs masks size
  | _, .empty => .empty
  | _, .snoc previous node => .snoc (previous.mapCallables map) (node.mapCallables map)

theorem Graph.mapCallables_relabel (graph : Graph Source inputs masks size)
    (map : Source → Target) (rename : Target ↪ Next) :
    (graph.mapCallables map).relabel rename = graph.mapCallables (fun value => rename (map value)) := by
  induction graph with
  | empty => rfl
  | snoc previous node ih => simp only [mapCallables, relabel, ih, Node.mapCallables_relabel]

theorem Node.appCount_mapCallables (node : Node Source inputs masks size) (map : Source → Target) :
    (node.mapCallables map).appCount = node.appCount := by
  cases node <;> rfl

theorem Graph.appCount_mapCallables (graph : Graph Source inputs masks size) (map : Source → Target) :
    (graph.mapCallables map).appCount = graph.appCount := by
  induction graph with
  | empty => rfl
  | snoc previous node ih => simp only [mapCallables, appCount, ih, Node.appCount_mapCallables]

end Endpoint

namespace Coefficients.Profile

open CategoryTheory Endpoint Unrestricted.Callable
open scoped Classical

universe u

variable {Atom : Type u} [DecidableEq Atom] {root : Finset Atom}
variable {static arity clauses count inputs masks calls size : Nat}
variable {system : System static arity clauses} {profile : Profile system count inputs masks}
variable {classes : Fin calls → Fin count}

theorem CallableGraph.mapCallables_decode (callables : CallableGraph profile classes)
    (bounds : CommonBounds system) (layout : Layout Atom static clauses root)
    (source : Graph (Fin calls) inputs masks size) :
    source.mapCallables (fun i => (callables.programs bounds layout i).decode) =
      (source.mapCallables classes).relabel (profile.embedding bounds layout) := by
  rw [Graph.mapCallables_relabel]
  have same : (fun i => (callables.programs bounds layout i).decode) =
      (fun i => profile.embedding bounds layout (classes i)) := by
    funext i
    exact callables.decode_programs bounds layout i
  rw [same]

theorem CallableGraph.source_native (callables : CallableGraph profile classes)
    (bounds : CommonBounds system) (layout : Layout Atom static clauses root)
    (source : Graph (Fin calls) inputs masks size)
    (data : Fin inputs → Behavior (unitDisplay Atom) root)
    (rows : Fin masks → Behavior (Unrestricted.Callable.diagram (unitDisplay Atom) 1) root) :
    Unit.graphNative data rows
        (source.mapCallables (fun i => (callables.programs bounds layout i).decode)) =
      Unit.graphNative data rows
        ((source.mapCallables classes).relabel (profile.embedding bounds layout)) := by
  rw [callables.mapCallables_decode bounds layout source]

theorem CallableGraph.source_current (callables : CallableGraph profile classes)
    (bounds : CommonBounds system) (layout : Layout Atom static clauses root)
    (source : Graph (Fin calls) inputs masks size) :
    (fun i => decide (PUnit.unit ∈
      (Unit.graphNative (profile.dataEvidence root) (profile.nativeRows bounds layout)
        (source.mapCallables (fun n => (callables.programs bounds layout n).decode)) i).app (𝟙 root))) =
      (source.mapCallables classes).eval profile.environment := by
  rw [callables.mapCallables_decode bounds layout source]
  exact profile.nativeGraph_current bounds layout (source.mapCallables classes)

end Coefficients.Profile
end MinervaOrder.FutureEvidence.Polynomial

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.mapCallables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.mapCallables

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.mapCallables_relabel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.mapCallables_relabel

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.mapCallables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.mapCallables

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.mapCallables_relabel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.mapCallables_relabel

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.appCount_mapCallables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.appCount_mapCallables

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.appCount_mapCallables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.appCount_mapCallables

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.mapCallables_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.mapCallables_decode

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.source_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.source_native

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.source_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.source_current

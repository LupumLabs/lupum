import Minerva.Experiments.FutureEvidence.FutureEvidenceEndpointPruning

/-!
# Injective relabeling preserves endpoint profiles

An embedding preserves intersections of identity sets. Graph relabeling retains
the original node references, input indices, and application count.
-/

namespace MinervaOrder.FutureEvidence.Polynomial

variable {Callable Other : Type*} [DecidableEq Callable] [DecidableEq Other]
variable {inputs masks size : Nat}

theorem Expr.evalRows_relabel (p : Expr masks (Finset Callable)) (rename : Callable ↪ Other)
    (rows : Fin masks → Finset Callable) :
    (p.map (Finset.map rename)).evalRows id (fun i => (rows i).map rename) =
      (p.evalRows id rows).map rename := by
  induction p <;> simp_all [Expr.map, evalRows, Finset.map_union, Finset.map_inter]

namespace Endpoint

structure Environment.Relabels (rename : Callable ↪ Other)
    (source : Environment Callable inputs masks) (target : Environment Other inputs masks) : Prop where
  data : target.data = source.data
  rows : ∀ i, target.rows i = (source.rows i).map rename
  call : ∀ value bit, target.call (rename value) bit = source.call value bit

def Node.relabel (rename : Callable ↪ Other) :
    Node Callable inputs masks size → Node Other inputs masks size
  | .constant value => .constant value
  | .input index => .input index
  | .union left right => .union left right
  | .inter left right => .inter left right
  | .call value argument => .call (rename value) argument
  | .app evidence argument => .app (evidence.map (Finset.map rename)) argument

theorem Node.eval_relabel (node : Node Callable inputs masks size) (rename : Callable ↪ Other)
    (source : Environment Callable inputs masks) (target : Environment Other inputs masks)
    (agrees : source.Relabels rename target) (previous : Fin size → Bool) :
    (node.relabel rename).eval target previous = node.eval source previous := by
  cases node with
  | constant value | union left right | inter left right => rfl
  | input index => exact congrFun agrees.data index
  | call value argument => exact agrees.call value (previous argument)
  | app evidence argument =>
    simp only [relabel, eval]
    rw [funext agrees.rows, Expr.evalRows_relabel]
    apply Bool.eq_iff_iff.mpr
    simp [Finset.mem_map, agrees.call]

omit [DecidableEq Callable] [DecidableEq Other] in
theorem Node.appCount_relabel (node : Node Callable inputs masks size) (rename : Callable ↪ Other) :
    (node.relabel rename).appCount = node.appCount := by
  cases node <;> rfl

def Graph.relabel (rename : Callable ↪ Other) :
    {size : Nat} → Graph Callable inputs masks size → Graph Other inputs masks size
  | _, .empty => .empty
  | _, .snoc previous node => .snoc (previous.relabel rename) (node.relabel rename)

theorem Graph.eval_relabel (graph : Graph Callable inputs masks size) (rename : Callable ↪ Other)
    (source : Environment Callable inputs masks) (target : Environment Other inputs masks)
    (agrees : source.Relabels rename target) :
    (graph.relabel rename).eval target = graph.eval source := by
  induction graph with
  | empty => rfl
  | snoc previous node ih =>
    simp only [relabel, eval, ih, Node.eval_relabel node rename source target agrees]

omit [DecidableEq Callable] [DecidableEq Other] in
theorem Graph.appCount_relabel (graph : Graph Callable inputs masks size) (rename : Callable ↪ Other) :
    (graph.relabel rename).appCount = graph.appCount := by
  induction graph with
  | empty => rfl
  | snoc previous node ih => simp only [relabel, appCount, ih, Node.appCount_relabel]

end Endpoint
end MinervaOrder.FutureEvidence.Polynomial

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.evalRows_relabel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.evalRows_relabel

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.relabel

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.eval_relabel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.eval_relabel

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.appCount_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.appCount_relabel

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.relabel

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.eval_relabel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.eval_relabel

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.appCount_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.appCount_relabel

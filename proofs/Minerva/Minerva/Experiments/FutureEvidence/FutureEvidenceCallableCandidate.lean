import Minerva.Experiments.FutureEvidence.FutureEvidenceProfileConstraints
import Minerva.Experiments.FutureEvidence.FutureEvidenceCallableSourceGraph

/-!
# Candidate source graphs generate their binding obligations

The class assignment is candidate data. Each source node emits both coefficient
equations; admission to the generated system supplies every membership proof.
The attached programs equal direct structural interpretation of that candidate.
Class-value leaves already carry their candidate identity index; operation
operands address earlier source nodes.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate

open CategoryTheory Unrestricted.Callable CallablePair

universe u

variable {Atom : Type u} [DecidableEq Atom] {root : Finset Atom}
variable {static count inputs masks size : Nat}

inductive Node (static count previous : Nat) where
  | classValue (index : Fin count)
  | anchor (value : CallablePair static 0)
  | join (left right : Fin previous)
  | meet (left right : Fin previous)
  | compose (outer inner : Fin previous)

def Node.equations (previous : Fin size → Fin count) (assigned : Fin count) :
    Node static count size → List (Equation static (count + count))
  | .classValue index => (classRef assigned).equalities (classRef index)
  | .anchor value => (classRef assigned).anchorEquations value
  | .join left right => (classRef assigned).joinEquations
      (classRef (previous left)) (classRef (previous right))
  | .meet left right => (classRef assigned).meetEquations
      (classRef (previous left)) (classRef (previous right))
  | .compose outer inner => (classRef assigned).composeEquations
      (classRef (previous outer)) (classRef (previous inner))

theorem Node.equations_length (node : Node static count size)
    (previous : Fin size → Fin count) (assigned : Fin count) :
    (node.equations previous assigned).length = 2 := by
  cases node <;> rfl

inductive Graph (static count : Nat) : {size : Nat} → (Fin size → Fin count) → Type where
  | empty : Graph static count (size := 0) Fin.elim0
  | snoc {size : Nat} {classes : Fin size → Fin count}
      (previous : Graph static count classes) (assigned : Fin count) (node : Node static count size) :
      Graph static count (Fin.lastCases assigned classes)

def Graph.equations : {size : Nat} → {classes : Fin size → Fin count} →
    Graph static count classes → List (Equation static (count + count))
  | _, _, .empty => []
  | _, _, .snoc (classes := classes) previous assigned node =>
      previous.equations ++ node.equations classes assigned

theorem Graph.equations_length {classes : Fin size → Fin count} (graph : Graph static count classes) :
    graph.equations.length = size * 2 := by
  induction graph with
  | empty => rfl
  | snoc previous assigned node ih => simp [equations, ih, Node.equations_length, Nat.add_mul]

def Node.admit (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count))) :
    Node static count size → CallableNode (candidate.system bindings) size
  | .classValue index => .reference ((candidate.profile bindings).callables index)
  | .anchor value => .anchor value
  | .join left right => .join left right
  | .meet left right => .meet left right
  | .compose outer inner => .compose outer inner

theorem Node.admit_equations (node : Node static count size) (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count))) (previous : Fin size → Fin count)
    (assigned : Fin count) :
    (node.admit candidate bindings).equations (candidate.profile bindings) previous assigned =
      node.equations previous assigned := by
  cases node <;> rfl

def Graph.bind (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count))) :
    {size : Nat} → {classes : Fin size → Fin count} → (graph : Graph static count classes) →
      (∀ equation ∈ graph.equations, equation ∈ bindings) →
      CallableGraph (candidate.profile bindings) classes
  | _, _, .empty, _ => .empty
  | _, _, .snoc previous assigned node, included =>
      .snoc (previous.bind candidate bindings (fun equation member =>
        included equation (List.mem_append_left _ member))) assigned (node.admit candidate bindings) (by
          intro equation member
          apply candidate.binding_mem bindings equation
          apply included equation
          apply List.mem_append_right
          simpa only [Node.admit_equations] using member)

def Graph.admit (candidate : Candidate count inputs masks)
    {classes : Fin size → Fin count} (graph : Graph static count classes) :
    CallableGraph (candidate.profile graph.equations) classes :=
  graph.bind candidate graph.equations (fun _ member => member)

def Node.program (values : Fin count → Program (unitDisplay Atom) 1 root)
    (layout : Layout Atom static 0 root) (previous : Fin size → Program (unitDisplay Atom) 1 root) :
    Node static count size → Program (unitDisplay Atom) 1 root
  | .classValue index => values index
  | .anchor value => value.program layout
  | .join left right => .union (previous left) (previous right)
  | .meet left right => .inter (previous left) (previous right)
  | .compose outer inner => (previous outer).substitute (fun _ => previous inner)

def Graph.programs (values : Fin count → Program (unitDisplay Atom) 1 root)
    (layout : Layout Atom static 0 root) :
    {size : Nat} → {classes : Fin size → Fin count} → Graph static count classes →
      Fin size → Program (unitDisplay Atom) 1 root
  | _, _, .empty => Fin.elim0
  | _, _, .snoc previous _ node =>
      Fin.lastCases (node.program values layout (previous.programs values layout)) (previous.programs values layout)

theorem Node.admit_program (node : Node static count size) (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count))) (bounds : CommonBounds (candidate.system bindings))
    (layout : Layout Atom static (distinctPairs count).length root)
    (previous : Fin size → Program (unitDisplay Atom) 1 root) :
    (node.admit candidate bindings).program bounds layout previous =
      node.program (fun i => ((candidate.profile bindings).callables i).program bounds layout)
        layout.staticOnly previous := by
  cases node <;> rfl

theorem Graph.bind_programs (candidate : Candidate count inputs masks)
    (bindings : List (Equation static (count + count))) (bounds : CommonBounds (candidate.system bindings))
    (layout : Layout Atom static (distinctPairs count).length root)
    {classes : Fin size → Fin count} (graph : Graph static count classes)
    (included : ∀ equation ∈ graph.equations, equation ∈ bindings) :
    (graph.bind candidate bindings included).programs bounds layout =
      graph.programs (fun i => ((candidate.profile bindings).callables i).program bounds layout) layout.staticOnly := by
  induction graph with
  | empty => funext i; exact Fin.elim0 i
  | snoc previous assigned node ih =>
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [bind, CallableGraph.programs, programs, Fin.lastCases_last, Node.admit_program, ih]
    · intro index
      simp only [bind, CallableGraph.programs, programs, Fin.lastCases_castSucc, ih]

theorem Graph.admit_programs (candidate : Candidate count inputs masks)
    {classes : Fin size → Fin count} (graph : Graph static count classes)
    (bounds : CommonBounds (candidate.system graph.equations))
    (layout : Layout Atom static (distinctPairs count).length root) :
    (graph.admit candidate).programs bounds layout =
      graph.programs (fun i => ((candidate.profile graph.equations).callables i).program bounds layout)
        layout.staticOnly :=
  graph.bind_programs candidate graph.equations bounds layout (fun _ member => member)

theorem Graph.decode_programs (candidate : Candidate count inputs masks)
    {classes : Fin size → Fin count} (graph : Graph static count classes)
    (bounds : CommonBounds (candidate.system graph.equations))
    (layout : Layout Atom static (distinctPairs count).length root) (i : Fin size) :
    (graph.programs (fun c => ((candidate.profile graph.equations).callables c).program bounds layout)
      layout.staticOnly i).decode = (candidate.profile graph.equations).value bounds layout (classes i) := by
  rw [← graph.admit_programs candidate bounds layout]
  exact (graph.admit candidate).decode_programs bounds layout i

theorem Graph.system_equations_length (candidate : Candidate count inputs masks)
    {classes : Fin size → Fin count} (graph : Graph static count classes) :
    (candidate.system graph.equations).equations.length = count + size * 2 := by
  rw [Candidate.equations_length, Graph.equations_length]

open scoped Classical in
theorem Graph.source_native {calls : Nat} (candidate : Candidate count inputs masks)
    {classes : Fin calls → Fin count} (graph : Graph static count classes)
    (bounds : CommonBounds (candidate.system graph.equations))
    (layout : Layout Atom static (distinctPairs count).length root)
    (source : Endpoint.Graph (Fin calls) inputs masks size)
    (data : Fin inputs → Behavior (unitDisplay Atom) root)
    (rows : Fin masks → Behavior (Unrestricted.Callable.diagram (unitDisplay Atom) 1) root) :
    Unit.graphNative data rows
        (source.mapCallables (fun i => (graph.programs
          (fun c => ((candidate.profile graph.equations).callables c).program bounds layout)
          layout.staticOnly i).decode)) =
      Unit.graphNative data rows ((source.mapCallables classes).relabel
        ((candidate.profile graph.equations).embedding bounds layout)) := by
  have result := (graph.admit candidate).source_native bounds layout source data rows
  rw [graph.admit_programs candidate bounds layout] at result
  exact result

open scoped Classical in
theorem Graph.source_current {calls : Nat} (candidate : Candidate count inputs masks)
    {classes : Fin calls → Fin count} (graph : Graph static count classes)
    (bounds : CommonBounds (candidate.system graph.equations))
    (layout : Layout Atom static (distinctPairs count).length root)
    (source : Endpoint.Graph (Fin calls) inputs masks size) :
    (fun i => decide (PUnit.unit ∈
      (Unit.graphNative ((candidate.profile graph.equations).dataEvidence root)
        ((candidate.profile graph.equations).nativeRows bounds layout)
        (source.mapCallables (fun n => (graph.programs
          (fun c => ((candidate.profile graph.equations).callables c).program bounds layout)
          layout.staticOnly n).decode)) i).app (𝟙 root))) =
      (source.mapCallables classes).eval (candidate.profile graph.equations).environment := by
  have result := (graph.admit candidate).source_current bounds layout source
  rw [graph.admit_programs candidate bounds layout] at result
  exact result

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.equations' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.equations

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.equations_length' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.equations_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.equations' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.equations

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.equations_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.equations_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.admit' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.admit

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.admit_equations' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.admit_equations

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.bind' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.bind

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.admit' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.admit

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.program

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.programs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.programs

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.admit_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Node.admit_program

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.bind_programs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.bind_programs

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.admit_programs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.admit_programs

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.decode_programs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.decode_programs

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.system_equations_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.system_equations_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.source_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.source_native

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.source_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.Candidate.Graph.source_current

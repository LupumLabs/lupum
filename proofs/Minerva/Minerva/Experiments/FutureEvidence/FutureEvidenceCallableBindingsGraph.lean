import Minerva.Experiments.FutureEvidence.FutureEvidenceSolvedProfile
import Minerva.Experiments.FutureEvidence.FutureEvidenceCallablePairBindings

/-!
# Shared callable DAGs bind actual programs to profile classes

Each node points to earlier source nodes and carries membership of its two
coefficient equations. Class assignments then follow the actual decoded code.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

open CategoryTheory Seeds Unrestricted.Callable CallablePair

universe u

variable {Atom : Type u} [DecidableEq Atom] {root : Finset Atom}
variable {static arity clauses count inputs masks size : Nat}
variable {system : System static arity clauses}

namespace Profile

inductive CallableNode (system : System static arity clauses) (previous : Nat) where
  | reference (value : Admitted system)
  | anchor (value : CallablePair static 0)
  | join (left right : Fin previous)
  | meet (left right : Fin previous)
  | compose (outer inner : Fin previous)

def CallableNode.equations (profile : Profile system count inputs masks)
    (previous : Fin size → Fin count) (assigned : Fin count) :
    CallableNode system size → List (Equation static arity)
  | .reference value => (profile.callables assigned).ref.equalities value.ref
  | .anchor value => (profile.callables assigned).ref.anchorEquations value
  | .join left right => (profile.callables assigned).ref.joinEquations
      (profile.callables (previous left)).ref (profile.callables (previous right)).ref
  | .meet left right => (profile.callables assigned).ref.meetEquations
      (profile.callables (previous left)).ref (profile.callables (previous right)).ref
  | .compose outer inner => (profile.callables assigned).ref.composeEquations
      (profile.callables (previous outer)).ref (profile.callables (previous inner)).ref

def CallableNode.program (bounds : CommonBounds system) (layout : Layout Atom static clauses root)
    (previous : Fin size → Program (unitDisplay Atom) 1 root) :
    CallableNode system size → Program (unitDisplay Atom) 1 root
  | .reference value => value.program bounds layout
  | .anchor value => value.program layout.staticOnly
  | .join left right => .union (previous left) (previous right)
  | .meet left right => .inter (previous left) (previous right)
  | .compose outer inner => (previous outer).substitute (fun _ => previous inner)

omit [DecidableEq Atom] in
private theorem union_decode_congr (p q p' q' : Program (unitDisplay Atom) 1 root)
    (left : p.decode = p'.decode) (right : q.decode = q'.decode) :
    Program.decode (.union p q) = Program.decode (.union p' q') := by
  apply Subtype.ext
  have left := congrArg Subtype.val left
  have right := congrArg Subtype.val right
  funext target f input
  exact congrArg₂ Behavior.union (congrFun (congrFun (congrFun left target) f) input)
    (congrFun (congrFun (congrFun right target) f) input)

omit [DecidableEq Atom] in
private theorem inter_decode_congr (p q p' q' : Program (unitDisplay Atom) 1 root)
    (left : p.decode = p'.decode) (right : q.decode = q'.decode) :
    Program.decode (.inter p q) = Program.decode (.inter p' q') := by
  apply Subtype.ext
  have left := congrArg Subtype.val left
  have right := congrArg Subtype.val right
  funext target f input
  exact congrArg₂ nativeMeet (congrFun (congrFun (congrFun left target) f) input)
    (congrFun (congrFun (congrFun right target) f) input)

theorem CallableNode.decode_program (profile : Profile system count inputs masks)
    (bounds : CommonBounds system) (layout : Layout Atom static clauses root)
    (previous : Fin size → Fin count) (programs : Fin size → Program (unitDisplay Atom) 1 root)
    (realized : ∀ i, (programs i).decode = profile.value bounds layout (previous i))
    (assigned : Fin count) (node : CallableNode system size)
    (included : ∀ equation ∈ node.equations profile previous assigned, equation ∈ system.equations) :
    (node.program bounds layout programs).decode = profile.value bounds layout assigned := by
  cases node with
  | reference value => exact ((profile.callables assigned).value_eq value bounds layout included).symm
  | anchor value => exact ((profile.callables assigned).value_anchor bounds layout value included).symm
  | join left right =>
    exact (union_decode_congr _ _ _ _ (realized left) (realized right)).trans
      ((profile.callables assigned).value_join (profile.callables (previous left))
        (profile.callables (previous right)) bounds layout included).symm
  | meet left right =>
    exact (inter_decode_congr _ _ _ _ (realized left) (realized right)).trans
      ((profile.callables assigned).value_meet (profile.callables (previous left))
        (profile.callables (previous right)) bounds layout included).symm
  | compose outer inner =>
    change Program.decode ((programs outer).substitute (fun _ => programs inner)) = _
    rw [Program.decode_substitute, realized outer, realized inner]
    exact ((profile.callables assigned).value_compose (profile.callables (previous outer))
      (profile.callables (previous inner)) bounds layout included).symm

inductive CallableGraph (profile : Profile system count inputs masks) :
    {size : Nat} → (Fin size → Fin count) → Type where
  | empty : CallableGraph profile (size := 0) Fin.elim0
  | snoc {size : Nat} {classes : Fin size → Fin count}
      (previous : CallableGraph profile classes) (assigned : Fin count)
      (node : CallableNode system size)
      (included : ∀ equation ∈ node.equations profile classes assigned, equation ∈ system.equations) :
      CallableGraph profile (Fin.lastCases assigned classes)

def CallableGraph.programs {profile : Profile system count inputs masks}
    (bounds : CommonBounds system) (layout : Layout Atom static clauses root) :
    {size : Nat} → {classes : Fin size → Fin count} → CallableGraph profile classes →
      Fin size → Program (unitDisplay Atom) 1 root
  | _, _, .empty => Fin.elim0
  | _, _, .snoc previous _ node _ =>
      Fin.lastCases (node.program bounds layout (previous.programs bounds layout)) (previous.programs bounds layout)

theorem CallableGraph.decode_programs {profile : Profile system count inputs masks}
    (bounds : CommonBounds system) (layout : Layout Atom static clauses root)
    {classes : Fin size → Fin count} (graph : CallableGraph profile classes) :
    ∀ i, (graph.programs bounds layout i).decode = profile.value bounds layout (classes i) := by
  induction graph with
  | empty => intro i; exact Fin.elim0 i
  | snoc previous assigned node included ih =>
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [programs, Fin.lastCases_last]
      exact node.decode_program profile bounds layout _ _ ih assigned included
    · intro index
      simpa only [programs, Fin.lastCases_castSucc] using ih index

theorem CallableGraph.partition {profile : Profile system count inputs masks}
    (bounds : CommonBounds system) (layout : Layout Atom static clauses root)
    {classes : Fin size → Fin count} (graph : CallableGraph profile classes) (i j : Fin size) :
    (graph.programs bounds layout i).decode = (graph.programs bounds layout j).decode ↔ classes i = classes j :=
  profile.partition_of_bindings bounds layout (fun n => (graph.programs bounds layout n).decode)
    classes (graph.decode_programs bounds layout) i j

theorem CallableGraph.mask {profile : Profile system count inputs masks}
    (bounds : CommonBounds system) (layout : Layout Atom static clauses root)
    {classes : Fin size → Fin count} (graph : CallableGraph profile classes) (i : Fin size) (row : Fin masks) :
    (graph.programs bounds layout i).decode ∈ (profile.nativeRows bounds layout row).app (𝟙 root) ↔
      classes i ∈ profile.rows row :=
  profile.mask_of_binding bounds layout _ (classes i) (graph.decode_programs bounds layout i) row

end Profile
end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableNode.equations' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableNode.equations

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableNode.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableNode.program

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableNode.decode_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableNode.decode_program

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.programs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.programs

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.decode_programs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.decode_programs

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.partition

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Profile.CallableGraph.mask

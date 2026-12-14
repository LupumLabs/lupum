import Minerva.Experiments.FutureEvidence.FutureEvidenceCallablePairConstraints
import Minerva.Experiments.FutureEvidence.FutureEvidenceCallablePairOperations

/-!
# Coefficient equations bind derived callables and static anchors

An assigned reference is tied to both coefficients of its intended operation.
All bindings consume the same supplied solution and actual equation membership.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

open CategoryTheory Unrestricted.Callable
open scoped Classical

universe u

variable {Atom : Type u} [DecidableEq Atom] {root : Finset Atom}
variable {static fresh arity clauses : Nat}

def Layout.staticOnly (layout : Layout Atom static fresh root) : Layout Atom static 0 root where
  names := ⟨Sum.elim (fun i => layout.names (.inl i)) Fin.elim0, by
    intro i j same
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (Sum.inl.inj (layout.names.injective same))
      | inr j => exact Fin.elim0 j
    | inr i => exact Fin.elim0 i⟩
  outside i := by
    cases i with
    | inl i => exact layout.outside (.inl i)
    | inr i => exact Fin.elim0 i

namespace CallablePair

def ofStatic (anchor : CallablePair static 0) : CallablePair static fresh where
  lower := anchor.lower.substitute Fin.elim0
  upper := anchor.upper.substitute Fin.elim0
  normalized := by
    intro fixed input
    simp only [Formula.eval_substitute]
    exact anchor.normalized fixed _

theorem ofStatic_observe (anchor : CallablePair static 0)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) (bit : Bool) :
    (ofStatic anchor).observe fixed input bit = anchor.observe fixed Fin.elim0 bit := by
  simp only [observe, ofStatic, Formula.eval_substitute]
  have empty : (fun i : Fin 0 => (Fin.elim0 i : Formula static fresh).eval fixed input) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [empty]

theorem ofStatic_value (anchor : CallablePair static 0) (layout : Layout Atom static fresh root) :
    (ofStatic anchor).value layout = anchor.value layout.staticOnly := by
  classical
  apply Subtype.ext
  funext target f input
  apply Behavior.ext
  intro endpoint g
  apply Finset.ext
  intro b
  have unit : b = PUnit.unit := Subsingleton.elim _ _
  subst b
  rw [mem_value, mem_value, ofStatic_observe]
  have empty : (fun i : Fin 0 => decide (layout.staticOnly.names (.inr i) ∈ endpoint)) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [empty]
  rfl

def Ref.equationsFor (assigned : Ref arity) (lower upper : Formula static arity) :
    List (Equation static arity) :=
  [⟨.var assigned.lower, lower⟩, ⟨.var assigned.upper, upper⟩]

def Ref.joinEquations (assigned left right : Ref arity) : List (Equation static arity) :=
  assigned.equationsFor (.union (.var left.lower) (.var right.lower))
    (.union (.var left.upper) (.var right.upper))

def Ref.meetEquations (assigned left right : Ref arity) : List (Equation static arity) :=
  assigned.equationsFor (.inter (.var left.lower) (.var right.lower))
    (.inter (.var left.upper) (.var right.upper))

def Ref.composeEquations (assigned outer inner : Ref arity) : List (Equation static arity) :=
  assigned.equationsFor (.union (.var outer.lower) (.inter (.var outer.upper) (.var inner.lower)))
    (.union (.var outer.lower) (.inter (.var outer.upper) (.var inner.upper)))

def Ref.anchorEquations (assigned : Ref arity) (anchor : CallablePair static 0) :
    List (Equation static arity) :=
  assigned.equationsFor (anchor.lower.substitute Fin.elim0) (anchor.upper.substitute Fin.elim0)

variable {system : System static arity clauses}

theorem Admitted.value_of_equations (assigned : Admitted system) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (lower upper : Formula static arity)
    (expected : CallablePair static clauses)
    (lower_correct : ∀ fixed input, lower.eval fixed (fun i => (bounds.code i).eval fixed input) =
      expected.lower.eval fixed input)
    (upper_correct : ∀ fixed input, upper.eval fixed (fun i => (bounds.code i).eval fixed input) =
      expected.upper.eval fixed input)
    (included : ∀ equation ∈ assigned.ref.equationsFor lower upper, equation ∈ system.equations) :
    assigned.value bounds layout = expected.value layout := by
  apply (CallablePair.value_eq_iff (assigned.pair bounds) expected layout).mpr
  constructor
  · intro fixed input
    have realized := bounds.realizes.equations ⟨.var assigned.ref.lower, lower⟩
      (included _ (by simp [Ref.equationsFor])) fixed input
    exact realized.trans (lower_correct fixed input)
  · intro fixed input
    have realized := bounds.realizes.equations ⟨.var assigned.ref.upper, upper⟩
      (included _ (by simp [Ref.equationsFor])) fixed input
    exact realized.trans (upper_correct fixed input)

theorem Admitted.value_join (assigned left right : Admitted system) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root)
    (included : ∀ equation ∈ assigned.ref.joinEquations left.ref right.ref, equation ∈ system.equations) :
    assigned.value bounds layout = Program.decode (.union (left.program bounds layout) (right.program bounds layout)) := by
  exact (assigned.value_of_equations bounds layout _ _
    ((left.pair bounds).join (right.pair bounds)) (fun _ _ => rfl) (fun _ _ => rfl) included).trans
    (CallablePair.value_join _ _ layout)

theorem Admitted.value_meet (assigned left right : Admitted system) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root)
    (included : ∀ equation ∈ assigned.ref.meetEquations left.ref right.ref, equation ∈ system.equations) :
    assigned.value bounds layout = Program.decode (.inter (left.program bounds layout) (right.program bounds layout)) := by
  exact (assigned.value_of_equations bounds layout _ _
    ((left.pair bounds).meet (right.pair bounds)) (fun _ _ => rfl) (fun _ _ => rfl) included).trans
    (CallablePair.value_meet _ _ layout)

theorem Admitted.value_compose (assigned outer inner : Admitted system) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root)
    (included : ∀ equation ∈ assigned.ref.composeEquations outer.ref inner.ref, equation ∈ system.equations) :
    assigned.value bounds layout =
      (outer.value bounds layout).substitute (fun _ => inner.value bounds layout) := by
  exact (assigned.value_of_equations bounds layout _ _
    ((outer.pair bounds).compose (inner.pair bounds)) (fun _ _ => rfl) (fun _ _ => rfl) included).trans
    (CallablePair.value_compose _ _ layout)

theorem Admitted.value_anchor (assigned : Admitted system) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (anchor : CallablePair static 0)
    (included : ∀ equation ∈ assigned.ref.anchorEquations anchor, equation ∈ system.equations) :
    assigned.value bounds layout = anchor.value layout.staticOnly := by
  refine (assigned.value_of_equations bounds layout _ _ (ofStatic anchor) ?_ ?_ included).trans
    (ofStatic_value anchor layout)
  · intro fixed input
    simp only [ofStatic, Formula.eval_substitute]
    apply congrArg (anchor.lower.eval fixed)
    funext i
    exact Fin.elim0 i
  · intro fixed input
    simp only [ofStatic, Formula.eval_substitute]
    apply congrArg (anchor.upper.eval fixed)
    funext i
    exact Fin.elim0 i

end CallablePair
end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.staticOnly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Layout.staticOnly

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.ofStatic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.ofStatic

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.ofStatic_observe' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.ofStatic_observe

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.ofStatic_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.ofStatic_value

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.equationsFor' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.equationsFor

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.joinEquations' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.joinEquations

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.meetEquations' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.meetEquations

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.composeEquations' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.composeEquations

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.anchorEquations' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.anchorEquations

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_of_equations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_of_equations

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_join

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_meet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_meet

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_compose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_compose

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_anchor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_anchor

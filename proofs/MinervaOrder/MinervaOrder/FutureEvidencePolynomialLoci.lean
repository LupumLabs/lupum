import MinervaOrder.FutureEvidencePolynomial
import MinervaOrder.FutureEvidenceContainment

/-!
# Exact finite equality regions for envelope-bounded polynomials

Coefficients are actual finite words, computed by the supplied entry-locus
provider. Their birth-residual containment regions cover equality on every
native input below the envelope, including inputs with no finite code.
-/

namespace MinervaOrder.FutureEvidence.Polynomial

open CategoryTheory Seeds
open scoped Classical

universe u

variable {arity : Nat}

section Native

variable {W : Type u} [Preorder W] {B : W ⥤ Type u} {root : W}

def Expr.realize (loci : LocusProvider B root) (input : Fin arity → List (Seed B root)) :
    Expr arity (List (Seed B root)) → List (Seed B root)
  | .var i => input i
  | .empty => []
  | .const c => c
  | .union p q => p.realize loci input ++ q.realize loci input
  | .inter p q => intersect loci (p.realize loci input) (q.realize loci input)

theorem Expr.realize_realizes (p : Expr arity (List (Seed B root)))
    (loci : LocusProvider B root) (input : Fin arity → List (Seed B root)) :
    denote (p.realize loci input) = p.eval denote (fun i => denote (input i)) := by
  induction p <;> simp_all [realize, eval, denote_append, intersect_realizes]
  rfl

def Expr.coefficient (p : Expr arity (List (Seed B root)))
    (loci : LocusProvider B root) (envelope : List (Seed B root))
    (bits : Fin arity → Bool) : List (Seed B root) :=
  p.realize loci (fun i => if bits i then envelope else [])

theorem Expr.coefficient_realizes (p : Expr arity (List (Seed B root)))
    (loci : LocusProvider B root) (envelope : List (Seed B root))
    (bits : Fin arity → Bool) :
    denote (p.coefficient loci envelope bits) = p.vertex denote (denote envelope) bits := by
  rw [coefficient, realize_realizes]
  congr 1
  funext i
  cases same : bits i <;> simp [vertexInput, same, denote]

end Native

section Restriction

variable {W : Type u} [SemilatticeSup W] {B : W ⥤ Type u} {root : W}

def Expr.atRoot (p : Expr arity (List (Seed B root))) (target : W) :
    Expr arity (List (Seed B target)) := p.map (fun c => Seeds.atRoot c target)

theorem Expr.atRoot_eval (p : Expr arity (List (Seed B root)))
    {target : W} (later : root ≤ target) (input : Fin arity → Behavior B target) :
    (p.atRoot target).eval denote input =
      p.eval (fun c => (denote c).restrict (homOfLE later)) input := by
  rw [atRoot, eval_map]
  congr 1
  funext c
  exact atRoot_realizes c later

theorem Expr.atRoot_admitted (p : Expr arity (List (Seed B root)))
    (M : Behavior B root) (hp : p.AllConstants fun c => Below (denote c) M)
    {target : W} (later : root ≤ target) :
    (p.atRoot target).AllConstants fun c => Below (denote c) (M.restrict (homOfLE later)) := by
  rw [atRoot, allConstants_map]
  apply p.allConstants_mono _ hp
  intro c hc
  simpa only [Function.comp_def, atRoot_realizes c later] using hc.restrict (homOfLE later)

end Restriction

variable {Atom : Type u} [DecidableEq Atom]

namespace Finite

variable {B : Finset Atom ⥤ Type u} {root : Finset Atom}

/-- The envelope is part of the comparison domain. -/
structure Code (envelope : List (Seed B root)) (arity : Nat) where
  expr : Expr arity (List (Seed B root))
  admitted : expr.AllConstants fun c => Below (denote c) (denote envelope)

variable {envelope : List (Seed B root)}

def Code.var (i : Fin arity) : Code envelope arity := ⟨.var i, trivial⟩

def Code.empty : Code envelope arity := ⟨.empty, trivial⟩

def Code.const (c : List (Seed B root)) (included : Below (denote c) (denote envelope)) :
    Code envelope arity := ⟨.const c, included⟩

def Code.union (p q : Code envelope arity) : Code envelope arity :=
  ⟨.union p.expr q.expr, p.admitted, q.admitted⟩

def Code.inter (p q : Code envelope arity) : Code envelope arity :=
  ⟨.inter p.expr q.expr, p.admitted, q.admitted⟩

def Code.substitute {next : Nat} (p : Code envelope arity)
    (input : Fin arity → Code envelope next) : Code envelope next :=
  ⟨p.expr.substitute (fun i => (input i).expr),
    p.expr.allConstants_substitute _ _ p.admitted (fun i => (input i).admitted)⟩

omit [DecidableEq Atom] in
theorem Code.substitute_eval {next : Nat} (p : Code envelope arity)
    (terms : Fin arity → Code envelope next) (input : Fin next → Behavior B root) :
    (p.substitute terms).expr.eval denote input =
      p.expr.eval denote (fun i => (terms i).expr.eval denote input) :=
  p.expr.eval_substitute (fun i => (terms i).expr) denote input

def inclusionBasis (loci : LocusProvider B root) (p q : Code envelope arity) :
    List (Containment.Rooted root) :=
  Containment.product ((patterns arity).map fun bits =>
    Containment.basis loci (p.expr.coefficient loci envelope bits)
      (q.expr.coefficient loci envelope bits))

def InclusionAt (p q : Code envelope arity) (w : Containment.Rooted root) : Prop :=
  BoundedInclusion p.expr q.expr (fun c => (denote c).restrict (homOfLE w.property))
    ((denote envelope).restrict (homOfLE w.property))

theorem inclusionBasis_realizes (loci : LocusProvider B root)
    (p q : Code envelope arity) (w : Containment.Rooted root) :
    Containment.Covers (inclusionBasis loci p q) w.val ↔ InclusionAt p q w := by
  rw [inclusionBasis, Containment.product_covers]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hp := p.expr.allConstants_mono
    (fun _ h => h.restrict (homOfLE w.property)) p.admitted
  rw [InclusionAt, bounded_inclusion_iff_vertices _ _ _ _ hp]
  constructor
  · intro covered bits z f
    have h := (Containment.basis_realizes loci _ _ w).mp
      (covered bits (patterns_complete bits)) z (leOfHom f)
    rw [p.expr.coefficient_realizes, q.expr.coefficient_realizes] at h
    rw [← p.expr.vertex_restrict denote (denote envelope) bits (homOfLE w.property),
      ← q.expr.vertex_restrict denote (denote envelope) bits (homOfLE w.property)]
    exact h
  · intro coefficients bits _
    apply (Containment.basis_realizes loci _ _ w).mpr
    intro z later
    have h := coefficients bits z (homOfLE later)
    rw [← p.expr.vertex_restrict denote (denote envelope) bits (homOfLE w.property),
      ← q.expr.vertex_restrict denote (denote envelope) bits (homOfLE w.property)] at h
    rw [p.expr.coefficient_realizes, q.expr.coefficient_realizes]
    exact h

def equalityBasis (loci : LocusProvider B root) (p q : Code envelope arity) :
    List (Containment.Rooted root) :=
  Containment.combine (inclusionBasis loci p q) (inclusionBasis loci q p)

/-- Equality compares entire output behaviors for every bounded native argument tuple. -/
def EqualAt (p q : Code envelope arity) (w : Containment.Rooted root) : Prop :=
  ∀ target (f : w.val ⟶ target) (input : Fin arity → Behavior B target),
    (∀ i, Below (input i) ((denote envelope).restrict (homOfLE w.property ≫ f))) →
    p.expr.eval (fun c => (denote c).restrict (homOfLE w.property ≫ f)) input =
      q.expr.eval (fun c => (denote c).restrict (homOfLE w.property ≫ f)) input

omit [DecidableEq Atom] in
theorem equalAt_iff_inclusions (p q : Code envelope arity) (w : Containment.Rooted root) :
    EqualAt p q w ↔ InclusionAt p q w ∧ InclusionAt q p w := by
  constructor
  · intro same
    constructor
    · intro target f input bounded
      exact le_of_eq (congrArg (fun R => R.app (𝟙 target)) (same target f input bounded))
    · intro target f input bounded
      exact le_of_eq (congrArg (fun R => R.app (𝟙 target)) (same target f input bounded).symm)
  · rintro ⟨pq, qp⟩ target f input bounded
    apply Behavior.ext
    intro z g
    have hInput : ∀ i, Below ((input i).restrict g)
        ((denote envelope).restrict (homOfLE w.property ≫ f ≫ g)) :=
      fun i => (bounded i).restrict g
    have forward := pq z (f ≫ g) (fun i => (input i).restrict g) hInput
    have backward := qp z (f ≫ g) (fun i => (input i).restrict g) hInput
    have same := Finset.Subset.antisymm forward backward
    have constants (c : List (Seed B root)) :
        ((denote c).restrict (homOfLE w.property)).restrict (f ≫ g) =
          ((denote c).restrict (homOfLE w.property ≫ f)).restrict g := by
      apply Behavior.ext
      intro endpoint arrow
      simp [Behavior.restrict]
    simp_rw [constants] at same
    rw [← p.expr.eval_restrict (fun c => (denote c).restrict (homOfLE w.property ≫ f)) input g,
      ← q.expr.eval_restrict (fun c => (denote c).restrict (homOfLE w.property ≫ f)) input g] at same
    simpa only [Behavior.restrict, Category.comp_id] using same

theorem equalityBasis_realizes (loci : LocusProvider B root)
    (p q : Code envelope arity) (w : Containment.Rooted root) :
    Containment.Covers (equalityBasis loci p q) w.val ↔ EqualAt p q w := by
  rw [equalityBasis, Containment.combine_covers, inclusionBasis_realizes,
    inclusionBasis_realizes, equalAt_iff_inclusions]

theorem equalityBasis_choice_independent (left right : LocusProvider B root)
    (p q : Code envelope arity) (w : Containment.Rooted root) :
    Containment.Covers (equalityBasis left p q) w.val ↔
      Containment.Covers (equalityBasis right p q) w.val := by
  rw [equalityBasis_realizes, equalityBasis_realizes]

theorem inclusionBasis_length (loci : LocusProvider B root) (p q : Code envelope arity) :
    (inclusionBasis loci p q).length =
      ((patterns arity).map fun bits =>
        (Containment.basis loci (p.expr.coefficient loci envelope bits)
          (q.expr.coefficient loci envelope bits)).length).prod := by
  simp only [inclusionBasis, Containment.product_length, List.map_map, Function.comp_def]

theorem equalityBasis_length (loci : LocusProvider B root) (p q : Code envelope arity) :
    (equalityBasis loci p q).length =
      (inclusionBasis loci p q).length * (inclusionBasis loci q p).length :=
  Containment.combine_length _ _

end Finite
end MinervaOrder.FutureEvidence.Polynomial

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.realize_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.realize_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.coefficient_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.coefficient_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.atRoot_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.atRoot_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.atRoot_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.atRoot_admitted

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Finite.Code.substitute_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Finite.Code.substitute_eval

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Finite.inclusionBasis_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Finite.inclusionBasis_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Finite.equalAt_iff_inclusions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Finite.equalAt_iff_inclusions

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Finite.equalityBasis_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Finite.equalityBasis_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Finite.equalityBasis_choice_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Finite.equalityBasis_choice_independent

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Finite.inclusionBasis_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Finite.inclusionBasis_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Finite.equalityBasis_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Finite.equalityBasis_length

import MinervaOrder.FutureEvidencePolynomialLoci
import MinervaOrder.FutureEvidenceTotality

/-!
# Unrestricted polynomial comparison from entry and totality providers

Formal top occurs only in symbolic coefficient membership. Native inputs and
outputs remain pointwise finite. The top-to-word case uses an actual certified
totality constructor; the other nontrivial case uses birth-residual containment.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Unrestricted

open CategoryTheory Seeds
open scoped Classical

universe u

variable {Atom : Type u} [DecidableEq Atom] {B : Finset Atom ⥤ Type u}
variable {root : Finset Atom} {arity : Nat}

inductive Coefficient (B : Finset Atom ⥤ Type u) (root : Finset Atom) where
  | top
  | word : List (Seed B root) → Coefficient B root

def Coefficient.Contains (c : Coefficient B root) {target : Finset Atom}
    (f : root ⟶ target) (b : B.obj target) : Prop :=
  match c with
  | .top => True
  | .word p => b ∈ (denote p).app f

def Coefficient.union : Coefficient B root → Coefficient B root → Coefficient B root
  | .top, _ | _, .top => .top
  | .word p, .word q => .word (p ++ q)

def Coefficient.inter (loci : LocusProvider B root) :
    Coefficient B root → Coefficient B root → Coefficient B root
  | .top, q => q
  | p, .top => p
  | .word p, .word q => .word (intersect loci p q)

omit [DecidableEq Atom] in
theorem Coefficient.contains_union (p q : Coefficient B root) {target : Finset Atom}
    (f : root ⟶ target) (b : B.obj target) :
    (p.union q).Contains f b ↔ p.Contains f b ∨ q.Contains f b := by
  cases p <;> cases q <;>
    simp [union, Contains, denote_append, Behavior.union]

omit [DecidableEq Atom] in
theorem Coefficient.contains_inter (loci : LocusProvider B root)
    (p q : Coefficient B root) {target : Finset Atom} (f : root ⟶ target) (b : B.obj target) :
    (p.inter loci q).Contains f b ↔ p.Contains f b ∧ q.Contains f b := by
  cases p <;> cases q <;>
    simp [inter, Contains, intersect_realizes, nativeMeet]

def coefficient (loci : LocusProvider B root) (bits : Fin arity → Bool) :
    Expr arity (List (Seed B root)) → Coefficient B root
  | .var i => if bits i then .top else .word []
  | .empty => .word []
  | .const p => .word p
  | .union p q => (coefficient loci bits p).union (coefficient loci bits q)
  | .inter p q => (coefficient loci bits p).inter loci (coefficient loci bits q)

omit [DecidableEq Atom] in
theorem coefficient_contains (loci : LocusProvider B root) (bits : Fin arity → Bool)
    (p : Expr arity (List (Seed B root))) {target : Finset Atom}
    (f : root ⟶ target) (b : B.obj target) :
    (coefficient loci bits p).Contains f b ↔
      p.truth (fun c => decide (b ∈ (denote c).app f)) bits = true := by
  induction p with
  | var i => cases same : bits i <;>
      simp [coefficient, same, Coefficient.Contains, Expr.truth, denote, Behavior.empty]
  | empty => simp [coefficient, Coefficient.Contains, Expr.truth, denote, Behavior.empty]
  | const _ => simp [coefficient, Coefficient.Contains, Expr.truth]
  | union p q hp hq =>
    simpa only [coefficient, Coefficient.contains_union, Expr.truth, Bool.or_eq_true] using
      or_congr hp hq
  | inter p q hp hq =>
    simpa only [coefficient, Coefficient.contains_inter, Expr.truth, Bool.and_eq_true] using
      and_congr hp hq

def Coefficient.inclusionBasis (loci : LocusProvider B root) (totality : Totality.Provider B root) :
    Coefficient B root → Coefficient B root → List (Containment.Rooted root)
  | .word p, .word q => Containment.basis loci p q
  | .top, .word q => (totality q).basis
  | _, .top => [⟨root, Finset.Subset.refl root⟩]

def Coefficient.Included (p q : Coefficient B root) (w : Containment.Rooted root) : Prop :=
  ∀ target (later : w.val ⊆ target) b,
    p.Contains (homOfLE (w.property.trans later)) b →
      q.Contains (homOfLE (w.property.trans later)) b

theorem Coefficient.inclusionBasis_realizes (loci : LocusProvider B root)
    (totality : Totality.Provider B root) (p q : Coefficient B root)
    (w : Containment.Rooted root) :
    Containment.Covers (p.inclusionBasis loci totality q) w.val ↔ p.Included q w := by
  cases p with
  | top =>
    cases q with
    | top => simp [inclusionBasis, Containment.Covers, Included, Contains, w.property]
    | word q => simpa only [inclusionBasis, Included, Contains, true_implies, Totality.Holds]
        using (totality q).cover w
  | word p =>
    cases q with
    | top => simp [inclusionBasis, Containment.Covers, Included, Contains, w.property]
    | word q => exact Containment.basis_realizes loci p q w

def inclusionBasis (loci : LocusProvider B root) (totality : Totality.Provider B root)
    (p q : Expr arity (List (Seed B root))) : List (Containment.Rooted root) :=
  Containment.product ((patterns arity).map fun bits =>
    (coefficient loci bits p).inclusionBasis loci totality (coefficient loci bits q))

def InclusionAt (p q : Expr arity (List (Seed B root))) (w : Containment.Rooted root) : Prop :=
  ∀ target (later : w.val ⊆ target) (input : Fin arity → Behavior B target),
    (p.eval (fun c => (denote c).restrict (homOfLE (w.property.trans later))) input).app
      (𝟙 target) ⊆
    (q.eval (fun c => (denote c).restrict (homOfLE (w.property.trans later))) input).app (𝟙 target)

theorem inclusionBasis_realizes (loci : LocusProvider B root) (totality : Totality.Provider B root)
    (p q : Expr arity (List (Seed B root))) (w : Containment.Rooted root) :
    Containment.Covers (inclusionBasis loci totality p q) w.val ↔ InclusionAt p q w := by
  rw [inclusionBasis, Containment.product_covers]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  simp_rw [Coefficient.inclusionBasis_realizes]
  constructor
  · intro covered target later
    apply (current_inclusion_iff_truth p q _).mpr
    intro b bits source
    have member := (coefficient_contains loci bits p (homOfLE (w.property.trans later)) b).mpr
      (by simpa only [Behavior.restrict, Category.comp_id] using source)
    have result := covered bits (patterns_complete bits) target later b member
    simpa only [Behavior.restrict, Category.comp_id] using
      (coefficient_contains loci bits q (homOfLE (w.property.trans later)) b).mp result
  · intro included bits _ target later b source
    have member := (coefficient_contains loci bits p (homOfLE (w.property.trans later)) b).mp source
    have result := (current_inclusion_iff_truth p q _).mp (included target later) b bits
      (by simpa only [Behavior.restrict, Category.comp_id] using member)
    exact (coefficient_contains loci bits q (homOfLE (w.property.trans later)) b).mpr
      (by simpa only [Behavior.restrict, Category.comp_id] using result)

def equalityBasis (loci : LocusProvider B root) (totality : Totality.Provider B root)
    (p q : Expr arity (List (Seed B root))) : List (Containment.Rooted root) :=
  Containment.combine (inclusionBasis loci totality p q) (inclusionBasis loci totality q p)

def EqualAt (p q : Expr arity (List (Seed B root))) (w : Containment.Rooted root) : Prop :=
  ∀ target (later : w.val ⊆ target) (input : Fin arity → Behavior B target),
    p.eval (fun c => (denote c).restrict (homOfLE (w.property.trans later))) input =
      q.eval (fun c => (denote c).restrict (homOfLE (w.property.trans later))) input

omit [DecidableEq Atom] in
theorem equalAt_iff_inclusions (p q : Expr arity (List (Seed B root)))
    (w : Containment.Rooted root) : EqualAt p q w ↔ InclusionAt p q w ∧ InclusionAt q p w := by
  constructor
  · intro same
    constructor
    · intro target later input
      exact le_of_eq (congrArg (fun R => R.app (𝟙 target)) (same target later input))
    · intro target later input
      exact le_of_eq (congrArg (fun R => R.app (𝟙 target)) (same target later input).symm)
  · rintro ⟨pq, qp⟩ target later input
    apply Behavior.ext
    intro endpoint f
    have forward := pq endpoint (later.trans (leOfHom f)) (fun i => (input i).restrict f)
    have backward := qp endpoint (later.trans (leOfHom f)) (fun i => (input i).restrict f)
    have same := Finset.Subset.antisymm forward backward
    have constants (c : List (Seed B root)) :
        (denote c).restrict (homOfLE (w.property.trans (later.trans (leOfHom f)))) =
          ((denote c).restrict (homOfLE (w.property.trans later))).restrict f := by
      apply Behavior.ext
      intro z g
      rfl
    simp_rw [constants] at same
    rw [← p.eval_restrict _ input f, ← q.eval_restrict _ input f] at same
    simpa only [Behavior.restrict, Category.comp_id] using same

theorem equalityBasis_realizes (loci : LocusProvider B root) (totality : Totality.Provider B root)
    (p q : Expr arity (List (Seed B root))) (w : Containment.Rooted root) :
    Containment.Covers (equalityBasis loci totality p q) w.val ↔ EqualAt p q w := by
  rw [equalityBasis, Containment.combine_covers, inclusionBasis_realizes,
    inclusionBasis_realizes, equalAt_iff_inclusions]

theorem equalityBasis_choice_independent (left right : LocusProvider B root)
    (leftTotal rightTotal : Totality.Provider B root)
    (p q : Expr arity (List (Seed B root))) (w : Containment.Rooted root) :
    Containment.Covers (equalityBasis left leftTotal p q) w.val ↔
      Containment.Covers (equalityBasis right rightTotal p q) w.val := by
  rw [equalityBasis_realizes, equalityBasis_realizes]

omit [DecidableEq Atom] in
theorem identity_clipping_iff_totality (p : List (Seed B root)) (w : Containment.Rooted root) :
    EqualAt (.var 0 : Expr 1 (List (Seed B root))) (.inter (.var 0) (.const p)) w ↔
      Totality.Holds p w := by
  constructor
  · intro same target later b
    let seed : Seed B target := ⟨target, le_refl target, b⟩
    have present : b ∈ seed.trajectory.app (𝟙 target) :=
      (seed.mem_trajectory _ b).mpr (seed_at_birth seed)
    have equality := same target later (fun _ => seed.trajectory)
    change seed.trajectory = nativeMeet seed.trajectory
      ((denote p).restrict (homOfLE (w.property.trans later))) at equality
    have member := congrArg (fun R => R.app (𝟙 target)) equality
    rw [member] at present
    have result := (Finset.mem_inter.mp present).2
    simpa only [Behavior.restrict, Category.comp_id] using result
  · intro total target later input
    apply Behavior.ext
    intro endpoint f
    ext b
    change b ∈ (input 0).app f ↔
      b ∈ (nativeMeet (input 0) ((denote p).restrict
        (homOfLE (w.property.trans later)))).app f
    rw [show (nativeMeet (input 0) ((denote p).restrict
        (homOfLE (w.property.trans later)))).app f =
        (input 0).app f ∩ (denote p).app (homOfLE (w.property.trans later) ≫ f) from rfl,
      Finset.mem_inter]
    exact ⟨fun member => ⟨member, total endpoint (later.trans (leOfHom f)) b⟩, And.left⟩

theorem eval_atRoot (p : Expr arity (List (Seed B root)))
    (target : Containment.Rooted root) {endpoint : Finset Atom} (f : target.val ⟶ endpoint)
    (input : Fin arity → Behavior B endpoint) :
    (p.atRoot target.val).eval (fun c => (denote c).restrict f) input =
      p.eval (fun c => (denote c).restrict (homOfLE target.property ≫ f)) input := by
  rw [Expr.atRoot, Expr.eval_map]
  congr 1
  funext c
  dsimp only [Function.comp_def]
  rw [atRoot_realizes c target.property]
  apply Behavior.ext
  intro z g
  rfl

theorem equalAt_atRoot (p q : Expr arity (List (Seed B root)))
    (target : Containment.Rooted root) (w : Containment.Rooted target.val) :
    EqualAt (p.atRoot target.val) (q.atRoot target.val) w ↔
      EqualAt p q ⟨w.val, target.property.trans w.property⟩ := by
  simp only [EqualAt, eval_atRoot p target, eval_atRoot q target]
  rfl

theorem equalityBasis_atRoot (loci : LocusProvider B root) (totality : Totality.Provider B root)
    (p q : Expr arity (List (Seed B root))) (target : Containment.Rooted root)
    (targetLoci : LocusProvider B target.val) (targetTotality : Totality.Provider B target.val)
    (w : Containment.Rooted target.val) :
    Containment.Covers (equalityBasis targetLoci targetTotality
      (p.atRoot target.val) (q.atRoot target.val)) w.val ↔
      Containment.Covers (equalityBasis loci totality p q) w.val := by
  rw [equalityBasis_realizes, equalAt_atRoot]
  exact (equalityBasis_realizes loci totality p q ⟨w.val, target.property.trans w.property⟩).symm

theorem inclusionBasis_length (loci : LocusProvider B root) (totality : Totality.Provider B root)
    (p q : Expr arity (List (Seed B root))) :
    (inclusionBasis loci totality p q).length =
      ((patterns arity).map fun bits =>
        ((coefficient loci bits p).inclusionBasis loci totality (coefficient loci bits q)).length).prod := by
  simp only [inclusionBasis, Containment.product_length, List.map_map, Function.comp_def]

theorem equalityBasis_length (loci : LocusProvider B root) (totality : Totality.Provider B root)
    (p q : Expr arity (List (Seed B root))) :
    (equalityBasis loci totality p q).length =
      (inclusionBasis loci totality p q).length * (inclusionBasis loci totality q p).length :=
  Containment.combine_length _ _

end MinervaOrder.FutureEvidence.Polynomial.Unrestricted

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Coefficient.contains_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Coefficient.contains_union

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Coefficient.contains_inter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Coefficient.contains_inter

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.coefficient_contains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.coefficient_contains

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Coefficient.inclusionBasis_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Coefficient.inclusionBasis_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.inclusionBasis_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.inclusionBasis_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalAt_iff_inclusions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalAt_iff_inclusions

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalityBasis_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalityBasis_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalityBasis_choice_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalityBasis_choice_independent

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.identity_clipping_iff_totality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.identity_clipping_iff_totality

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.eval_atRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.eval_atRoot

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalAt_atRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalAt_atRoot

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalityBasis_atRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalityBasis_atRoot

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.inclusionBasis_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.inclusionBasis_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalityBasis_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalityBasis_length

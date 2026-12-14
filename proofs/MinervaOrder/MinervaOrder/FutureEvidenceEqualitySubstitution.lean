import MinervaOrder.FutureEvidencePolynomialUnrestricted

/-!
# Equality certificates under polynomial substitution

Substitution retains positive equality for all native assignments. Coverage
of the old assignments at every future root suffices to retain exactness.
The finite basis is retained verbatim when only its soundness is transported.
-/

namespace MinervaOrder.FutureEvidence.Polynomial

open CategoryTheory Seeds
open scoped Classical

universe u v

variable {arity next last : Nat} {Constant : Type u} {Other : Type v}

theorem Expr.substitute_vars (p : Expr arity Constant) :
    p.substitute Expr.var = p := by
  induction p <;> simp_all [substitute]

theorem Expr.substitute_comp (p : Expr arity Constant)
    (first : Fin arity → Expr next Constant) (second : Fin next → Expr last Constant) :
    (p.substitute first).substitute second =
      p.substitute (fun i => (first i).substitute second) := by
  induction p <;> simp_all [substitute]

theorem Expr.map_substitute (p : Expr arity Constant)
    (terms : Fin arity → Expr next Constant) (f : Constant → Other) :
    (p.substitute terms).map f =
      (p.map f).substitute (fun i => (terms i).map f) := by
  induction p <;> simp_all [substitute, map]

namespace Unrestricted

variable {Atom : Type u} [DecidableEq Atom] {B : Finset Atom ⥤ Type u}
variable {root : Finset Atom} {p q : Expr arity (List (Seed B root))}

omit [DecidableEq Atom] in
theorem EqualAt.substitute {w : Containment.Rooted root} (same : EqualAt p q w)
    (terms : Fin arity → Expr next (List (Seed B root))) :
    EqualAt (p.substitute terms) (q.substitute terms) w := by
  intro target later input
  simp only [Expr.eval_substitute]
  exact same target later _

omit [DecidableEq Atom] in
theorem EqualAt.mono {w z : Containment.Rooted root} (same : EqualAt p q w)
    (later : w.val ⊆ z.val) : EqualAt p q z := by
  intro target next input
  exact same target (later.trans next) input

/-- Coverage concerns complete native tuples, at every future root. -/
def AssignmentSurjective (terms : Fin arity → Expr next (List (Seed B root)))
    (w : Containment.Rooted root) : Prop :=
  ∀ target (later : w.val ⊆ target), Function.Surjective
    (fun input : Fin next → Behavior B target => fun i =>
      (terms i).eval (fun c => (denote c).restrict (homOfLE (w.property.trans later))) input)

omit [DecidableEq Atom] in
theorem AssignmentSurjective.vars (w : Containment.Rooted root) :
    AssignmentSurjective (B := B) (arity := arity) Expr.var w := by
  intro target later input
  exact ⟨input, rfl⟩

omit [DecidableEq Atom] in
theorem AssignmentSurjective.comp
    {first : Fin arity → Expr next (List (Seed B root))}
    {second : Fin next → Expr last (List (Seed B root))}
    {w : Containment.Rooted root} (hf : AssignmentSurjective first w)
    (hs : AssignmentSurjective second w) :
    AssignmentSurjective (fun i => (first i).substitute second) w := by
  intro target later input
  obtain ⟨middle, hm⟩ := hf target later input
  obtain ⟨assigned, ha⟩ := hs target later middle
  refine ⟨assigned, ?_⟩
  simpa only [Expr.eval_substitute, ha] using hm

omit [DecidableEq Atom] in
theorem equalAt_substitute_iff
    (terms : Fin arity → Expr next (List (Seed B root))) (w : Containment.Rooted root)
    (covers : AssignmentSurjective terms w) :
    EqualAt (p.substitute terms) (q.substitute terms) w ↔ EqualAt p q w := by
  constructor
  · intro same target later input
    obtain ⟨assigned, realizes⟩ := covers target later input
    have result := same target later assigned
    simpa only [Expr.eval_substitute, realizes] using result
  · intro same
    exact same.substitute terms

structure SoundEquality (p q : Expr arity (List (Seed B root))) where
  basis : List (Containment.Rooted root)
  sound : ∀ w, Containment.Covers basis w.val → EqualAt p q w

structure ExactEquality (p q : Expr arity (List (Seed B root))) extends SoundEquality p q where
  complete : ∀ w, EqualAt p q w → Containment.Covers basis w.val

def ExactEquality.refl (p : Expr arity (List (Seed B root))) : ExactEquality p p where
  basis := [⟨root, Finset.Subset.refl root⟩]
  sound _ _ _ _ _ := rfl
  complete w _ := ⟨⟨root, Finset.Subset.refl root⟩, List.mem_cons_self, w.property⟩

def ExactEquality.ofProviders (loci : LocusProvider B root) (totality : Totality.Provider B root)
    (p q : Expr arity (List (Seed B root))) : ExactEquality p q where
  basis := equalityBasis loci totality p q
  sound w := (equalityBasis_realizes loci totality p q w).mp
  complete w := (equalityBasis_realizes loci totality p q w).mpr

def SoundEquality.substitute (certificate : SoundEquality p q)
    (terms : Fin arity → Expr next (List (Seed B root))) :
    SoundEquality (p.substitute terms) (q.substitute terms) where
  basis := certificate.basis
  sound w covered := (certificate.sound w covered).substitute terms

omit [DecidableEq Atom] in
theorem SoundEquality.substitute_basis (certificate : SoundEquality p q)
    (terms : Fin arity → Expr next (List (Seed B root))) :
    (certificate.substitute terms).basis = certificate.basis := rfl

/-- Exactness is deliberately forgotten unless assignment coverage is supplied. -/
def ExactEquality.substituteSound (certificate : ExactEquality p q)
    (terms : Fin arity → Expr next (List (Seed B root))) :
    SoundEquality (p.substitute terms) (q.substitute terms) :=
  certificate.toSoundEquality.substitute terms

def ExactEquality.substitute (certificate : ExactEquality p q)
    (terms : Fin arity → Expr next (List (Seed B root)))
    (covers : ∀ w, AssignmentSurjective terms w) :
    ExactEquality (p.substitute terms) (q.substitute terms) where
  toSoundEquality := certificate.substituteSound terms
  complete w same := certificate.complete w ((equalAt_substitute_iff terms w (covers w)).mp same)

omit [DecidableEq Atom] in
theorem ExactEquality.substitute_basis (certificate : ExactEquality p q)
    (terms : Fin arity → Expr next (List (Seed B root)))
    (covers : ∀ w, AssignmentSurjective terms w) :
    (certificate.substitute terms covers).basis = certificate.basis := rfl

theorem equalityBasis_substitute_covers (loci : LocusProvider B root)
    (totality : Totality.Provider B root) (p q : Expr arity (List (Seed B root)))
    (terms : Fin arity → Expr next (List (Seed B root))) (w : Containment.Rooted root)
    (covered : Containment.Covers (equalityBasis loci totality p q) w.val) :
    Containment.Covers (equalityBasis loci totality (p.substitute terms) (q.substitute terms)) w.val :=
  (equalityBasis_realizes loci totality _ _ w).mpr
    (((equalityBasis_realizes loci totality p q w).mp covered).substitute terms)

def restrictBasis (basis : List (Containment.Rooted root)) (target : Containment.Rooted root) :
    List (Containment.Rooted target.val) :=
  basis.map fun w => ⟨target.val ∪ w.val, Finset.subset_union_left⟩

theorem restrictBasis_covers (basis : List (Containment.Rooted root))
    (target : Containment.Rooted root) (w : Containment.Rooted target.val) :
    Containment.Covers (restrictBasis basis target) w.val ↔ Containment.Covers basis w.val := by
  simp only [Containment.Covers, restrictBasis, List.mem_map, exists_exists_and_eq_and,
    Finset.union_subset_iff, w.property, true_and]

theorem restrictBasis_length (basis : List (Containment.Rooted root))
    (target : Containment.Rooted root) :
    (restrictBasis basis target).length = basis.length := by simp [restrictBasis]

def SoundEquality.atRoot (certificate : SoundEquality p q) (target : Containment.Rooted root) :
    SoundEquality (p.atRoot target.val) (q.atRoot target.val) where
  basis := restrictBasis certificate.basis target
  sound w covered := (equalAt_atRoot p q target w).mpr
    (certificate.sound ⟨w.val, target.property.trans w.property⟩
      ((restrictBasis_covers certificate.basis target w).mp covered))

def ExactEquality.atRoot (certificate : ExactEquality p q) (target : Containment.Rooted root) :
    ExactEquality (p.atRoot target.val) (q.atRoot target.val) where
  toSoundEquality := certificate.toSoundEquality.atRoot target
  complete w same := (restrictBasis_covers certificate.basis target w).mpr
    (certificate.complete ⟨w.val, target.property.trans w.property⟩
      ((equalAt_atRoot p q target w).mp same))

theorem atRoot_substitute (p : Expr arity (List (Seed B root)))
    (terms : Fin arity → Expr next (List (Seed B root))) (target : Containment.Rooted root) :
    (p.substitute terms).atRoot target.val =
      (p.atRoot target.val).substitute (fun i => (terms i).atRoot target.val) :=
  p.map_substitute terms (fun c => Seeds.atRoot c target.val)

theorem equalAt_substitute_atRoot (terms : Fin arity → Expr next (List (Seed B root)))
    (target : Containment.Rooted root) (w : Containment.Rooted target.val) :
    EqualAt ((p.atRoot target.val).substitute (fun i => (terms i).atRoot target.val))
        ((q.atRoot target.val).substitute (fun i => (terms i).atRoot target.val)) w ↔
      EqualAt (p.substitute terms) (q.substitute terms)
        ⟨w.val, target.property.trans w.property⟩ := by
  rw [← atRoot_substitute p terms target, ← atRoot_substitute q terms target, equalAt_atRoot]

end Unrestricted
end MinervaOrder.FutureEvidence.Polynomial

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.substitute_vars' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.substitute_vars

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.substitute_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.substitute_comp

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.map_substitute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.map_substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.EqualAt.substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.EqualAt.substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.EqualAt.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.EqualAt.mono

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.AssignmentSurjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.AssignmentSurjective

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.AssignmentSurjective.vars' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.AssignmentSurjective.vars

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.AssignmentSurjective.comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.AssignmentSurjective.comp

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalAt_substitute_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalAt_substitute_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.ExactEquality.refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.ExactEquality.refl

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.ExactEquality.ofProviders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.ExactEquality.ofProviders

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SoundEquality.substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SoundEquality.substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SoundEquality.substitute_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SoundEquality.substitute_basis

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.ExactEquality.substituteSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.ExactEquality.substituteSound

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.ExactEquality.substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.ExactEquality.substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.ExactEquality.substitute_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.ExactEquality.substitute_basis

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalityBasis_substitute_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalityBasis_substitute_covers

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.restrictBasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.restrictBasis

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.restrictBasis_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.restrictBasis_covers

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.restrictBasis_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.restrictBasis_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SoundEquality.atRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SoundEquality.atRoot

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.ExactEquality.atRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.ExactEquality.atRoot

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.atRoot_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.atRoot_substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalAt_substitute_atRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.equalAt_substitute_atRoot

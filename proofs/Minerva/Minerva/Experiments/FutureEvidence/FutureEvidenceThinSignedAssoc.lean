import Minerva.Experiments.FutureEvidence.FutureEvidenceThinSigned
import MinervaOrder.FutureEvidenceNestedExtension

/-!
# Signed associativity and the thin Kleisli map

THEOREM. Signed E2 holds on all profiles for the shipped operator: for every kernel, every
negative tail and every positive family, `NestedExtension.composition` is an equation of
sections. `signed_assoc` states it at the kernel of a thin-valued value map `k`. The thin-only
content of this module is the agreement of the full Kleisli extension with the thin Kleisli
map on thin profiles (`kleisli_square`, `lift_thinPoint`) and the bridge at the constant tail
to the thin E2 (`signed_assoc_const`, `signed_assoc_const_eq`).

Setting. The full kernel of `k` is `k` followed by the inclusion of thin profiles
(`kernel`). The signed Kleisli context has the tail `kTail`, the shipped induced negative
tail `KleisliRefinement.negativeTail`, the Kleisli family `kFamily` (the pullback along
`KleisliRefinement.lift`), and the shipped induced positive family
`KleisliRefinement.positiveFamily` (`kPositive`). The E2 body `kBody s` is the shipped
`NestedExtension.body`: the section `s` pulled back along the lift and restricted to returns.

Laws.
- `signed_assoc`, `signed_assoc_apply`: `NestedExtension.composition` at `kernel k`, as an
  equation of sections and at every point. No thinness is used.
- `kleisli_square`, `lift_thinPoint`: on thin profiles, the full Kleisli extension is the
  thin Kleisli map, so the Kleisli lift of a thin point is the thin point of the thin Kleisli
  image. `kTail_unitTail`: the Kleisli context of the constant tail has the constant tail.
- `signed_assoc_const`: at the constant tail, the signed Kleisli extension at a thin point
  is the thin E2 left side over `ThinExtension.kleisliFamily` (`signed_assoc_apply`,
  `signed_extend_eq_thin` and `ThinExtension.extend_assoc`). The two value types are fibres
  at two equal points, so the statement is a heterogeneous equality.
  `signed_assoc_const_eq` is the same statement as an equation, after the move along
  `eqToHom (lift_thinPoint k z)` (`map_eqToHom_heq`).

Non-claims.
- `UnrestrictedAssociativity.no_associative_extension` refutes witness-erasure associativity
  at the Boolean pair: extension into the exact returns, then discard. That instance needs
  discard as a positive map, which holds exactly on the safe chart
  (`SafeChart.erase_positive_iff`). It does not refute E2.
- `signed_assoc_const` does not identify `thinFamily (kFamily k P)` with
  `ThinExtension.kleisliFamily k (thinFamily P)` as families. Their carriers agree only up to
  `kleisli_square`, which is a propositional equation.
- For P87: Q363 in the S0 reading is MECHANIZED. Signed E1 is the shipped `unit_law` and signed
  E2 is the shipped `NestedExtension.composition`, both on all profiles. Signed E3 is
  `ThinSignedAgree.signed_agree_canonical` on all profiles for the canonical family and
  `ThinSignedAgree.signed_agree` at thin points for every positive family. All-map E6 is
  `ThinSigned.extend_map_thin` at thin points. Q365 for the thin operator is
  `ThinSigned.thin_extend_pull_base_const` at the constant tail over the terminal context;
  with a negative tail there is the shipped `extend_pull` at thin points
  (`ThinSigned.thin_extend_pull_tail`, `ThinSigned.thin_extend_pull_base`). Adoption is a
  foreman ruling and a register update.
- No source syntax and no Rust twin.

Placement. A research leaf of `Minerva.Experiments.FutureEvidence` after
`FutureEvidenceThinSigned` and the legacy module `MinervaOrder.FutureEvidenceNestedExtension`;
its namespace is `Minerva.Experiments.FutureEvidence.ThinSignedAssoc`.
-/

namespace Minerva.Experiments.FutureEvidence.ThinSignedAssoc

open MinervaOrder.FutureEvidence
open CategoryTheory MinervaOrder.FunctorToTypesSlice MinervaOrder.RestrictedEvidence Refinement DependentExtension
  DiscardChart ThinMonad ThinSigned

universe u

variable {C : Type u} [Category.{u} C] {A A' : C ⥤ Type u}

/-- The full kernel of a thin-valued value map. -/
abbrev kernel (k : A' ⟶ thinDiagram A) : A' ⟶ MinervaOrder.FutureEvidence.diagram A := k ≫ incl A

section Tail

variable (k : A' ⟶ thinDiagram A) {Θ : (MinervaOrder.FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

/-- The tail of the signed Kleisli context. -/
noncomputable abbrev kTail (k : A' ⟶ thinDiagram A)
    (Θ : (MinervaOrder.FutureEvidence.diagram A).Elements ⥤ Type u) :=
  reindex (Safety.kleisli (kernel k)) Θ

/-- The signed Kleisli family: the pullback of `P` along the Kleisli lift. -/
noncomputable abbrev kFamily (P : Algebra (totalFunctor Θ).Elements) :
    Algebra (totalFunctor (kTail k Θ)).Elements :=
  (Algebra.reindex (KleisliRefinement.lift (kernel k) Θ)).obj P

/-- The signed Kleisli positive family. -/
noncomputable abbrev kPositive (F : PositiveFamily N P) :
    PositiveFamily (KleisliRefinement.negativeTail (kernel k) N) (kFamily k P) :=
  KleisliRefinement.positiveFamily (kernel k) F

/-- The E2 body: the shipped `NestedExtension.body` of the kernel. -/
noncomputable abbrev kBody (s : Section P.A) : DependentExtension.Body (kFamily k P) :=
  NestedExtension.body (kernel k) s

/-- THEOREM (signed E2, shipped): for every kernel of thin profiles, every negative tail and
every positive family, the signed extension over the Kleisli family of the pulled-back
extension, restricted to returns, is the pulled-back extension. This is
`NestedExtension.composition` at `kernel k`, as an equation of sections. -/
theorem signed_assoc (F : PositiveFamily N P) (b : DependentExtension.Body P) :
    DependentExtension.extend (kPositive k F) (kBody k (DependentExtension.extend F b)) =
      NestedExtension.pulledSection (kernel k) (DependentExtension.extend F b) :=
  NestedExtension.composition (kernel k) F b

/-- Signed E2 at a point: `signed_assoc` evaluated at every point of the Kleisli context. -/
theorem signed_assoc_apply (F : PositiveFamily N P) (b : DependentExtension.Body P)
    (x : (totalFunctor (kTail k Θ)).Elements) :
    (DependentExtension.extend (kPositive k F) (kBody k (DependentExtension.extend F b))).app x
        PUnit.unit =
      (DependentExtension.extend F b).app
        ((CategoryOfElements.map (KleisliRefinement.lift (kernel k) Θ)).obj x) PUnit.unit :=
  congrArg (fun s => s.app x PUnit.unit) (signed_assoc k F b)

end Tail

/-! ## The constant tail -/

/-- The full Kleisli extension of a thin kernel is the thin Kleisli map on thin profiles. -/
theorem kleisli_square (k : A' ⟶ thinDiagram A) (c : C) (R : (thinDiagram A').obj c) :
    (Safety.kleisli (kernel k)).app c R.1 = ((ThinExtension.kleisli k).app c R).1 := by
  rw [Safety.kleisli_apply]
  change (R.1.map (k ≫ incl A)).join = ((R.1.map k).map (incl A)).join
  congr 1
  apply Behavior.ext_mem
  intro d f r
  rw [CurrentGenerated.mem_map_iff, CurrentGenerated.mem_map_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨k.app d a, (CurrentGenerated.mem_map_iff _ _ _ _).mpr ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp hw
    exact ⟨a, ha, rfl⟩

/-- The constant tail of the Kleisli context is the constant tail. The statement of
`signed_assoc_const` typechecks because this holds by definition. -/
theorem kTail_unitTail (k : A' ⟶ thinDiagram A) : kTail k (unitTail A) = unitTail A' := rfl

/-- The Kleisli lift of a thin point is the thin point of the thin Kleisli image. -/
theorem lift_thinPoint (k : A' ⟶ thinDiagram A) (z : (thinDiagram A').Elements) :
    (CategoryOfElements.map (KleisliRefinement.lift (kernel k) (unitTail A))).obj
        ((CategoryOfElements.map (thinPoint A')).obj z) =
      (CategoryOfElements.map (thinPoint A)).obj
        ((CategoryOfElements.map (ThinExtension.kleisli k)).obj z) :=
  Sigma.ext rfl (heq_of_eq (Sigma.ext (kleisli_square k z.1 z.2)
    (Subsingleton.helim (α := PUnit.{u + 1}) (β := PUnit.{u + 1}) rfl _ _)))

/-- THEOREM (signed E2 at the constant tail): at a thin point, the signed Kleisli extension is
the thin extension of the E2 template over the thin Kleisli family, up to the identification
of the two equal points. -/
theorem signed_assoc_const {P : Algebra (totalFunctor (unitTail A)).Elements}
    (k : A' ⟶ thinDiagram A) (F : PositiveFamily (NegativeTail.constant _) P)
    (b : DependentExtension.Body P) (z : (thinDiagram A').Elements) :
    (DependentExtension.extend (kPositive k F) (kBody k (DependentExtension.extend F b))).app
        ((CategoryOfElements.map (thinPoint A')).obj z) PUnit.unit ≍
      (ThinExtension.extend A' (ThinExtension.kleisliFamily k (thinFamily P))
        (Section.precompose.{u} (CategoryOfElements.map (thinUnit A'))
          (Section.precompose.{u} (CategoryOfElements.map (ThinExtension.kleisli k))
            (ThinExtension.extend A (thinFamily P) (thinBody b))))).app z PUnit.unit := by
  rw [signed_assoc_apply k F b]
  have identify := congrArg
    (fun s => s.app ((CategoryOfElements.map (ThinExtension.kleisli k)).obj z) PUnit.unit)
    (signed_extend_eq_thin F b)
  have assoc := congrArg (fun s => s.app z PUnit.unit)
    (ThinExtension.extend_assoc A A' k (thinFamily P) (thinBody b))
  exact (value_heq _ (lift_thinPoint k z)).trans (heq_of_eq (identify.trans assoc.symm))

/-- An arrow `eqToHom` of a category of elements acts as a cast. -/
theorem map_eqToHom_heq {E : Type u} [Category.{u} E] {F : E ⥤ Type u}
    (G : F.Elements ⥤ Type u) {p q : F.Elements} (same : p = q) (v : G.obj p) :
    G.map (eqToHom same) v ≍ v := by
  subst same
  exact heq_of_eq (by rw [eqToHom_refl, G.map_id_apply])

/-- THEOREM (signed E2 at the constant tail, equation form): the signed Kleisli extension at a
thin point, moved along the identification of the two equal points, is the thin E2 left
side. -/
theorem signed_assoc_const_eq {P : Algebra (totalFunctor (unitTail A)).Elements}
    (k : A' ⟶ thinDiagram A) (F : PositiveFamily (NegativeTail.constant _) P)
    (b : DependentExtension.Body P) (z : (thinDiagram A').Elements) :
    P.A.map (eqToHom (lift_thinPoint k z))
        ((DependentExtension.extend (kPositive k F) (kBody k (DependentExtension.extend F b))).app
          ((CategoryOfElements.map (thinPoint A')).obj z) PUnit.unit) =
      (ThinExtension.extend A' (ThinExtension.kleisliFamily k (thinFamily P))
        (Section.precompose.{u} (CategoryOfElements.map (thinUnit A'))
          (Section.precompose.{u} (CategoryOfElements.map (ThinExtension.kleisli k))
            (ThinExtension.extend A (thinFamily P) (thinBody b))))).app z PUnit.unit :=
  eq_of_heq ((map_eqToHom_heq P.A (lift_thinPoint k z) _).trans (signed_assoc_const k F b z))

end Minerva.Experiments.FutureEvidence.ThinSignedAssoc

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kernel

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kTail

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kFamily

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kPositive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kPositive

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kBody

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAssoc.signed_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAssoc.signed_assoc

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAssoc.signed_assoc_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAssoc.signed_assoc_apply

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kleisli_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kleisli_square

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kTail_unitTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAssoc.kTail_unitTail

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAssoc.lift_thinPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAssoc.lift_thinPoint

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAssoc.signed_assoc_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAssoc.signed_assoc_const

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAssoc.map_eqToHom_heq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAssoc.map_eqToHom_heq

/-- info: 'Minerva.Experiments.FutureEvidence.ThinSignedAssoc.signed_assoc_const_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinSignedAssoc.signed_assoc_const_eq

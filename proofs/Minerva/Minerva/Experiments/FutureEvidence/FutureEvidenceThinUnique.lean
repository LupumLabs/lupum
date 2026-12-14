import Minerva.Experiments.FutureEvidence.FutureEvidenceThinExtension

/-!
# Uniqueness of the thin dependent extension and the stack eta law

THEOREM. Every scheme with the unit law E1 and the map law E6 is the thin extension `extend`
(`eq_extend`). The proof uses E6 only along the free maps `bodyHom n`. E2 to E5 are not
used. There is no shape premise on the world category.

Setting. `Ret A` is the exact-return family over the thin profiles and `witnessBody A` returns
each value with its return witness, into the free family on `Ret A`
(`FutureEvidenceThinExtension`). A body `n` of a family `X` gives a generator map
`Ret A ⟶ X.A` (`genMap`): at a return point it is the body value. Its free extension is the
family map `bodyHom n`.

Laws.
- `sections_eq_of_returns`: two sections of the free family on `Ret A` that agree at every
  return point are equal. A value of `Ret A` at an arrow is a return witness at its target, and
  the value of a section at an arrow is its current value at the target.
- `witness_forced`: a scheme with E1 sends `witnessBody A` to the value of `extend`, at every
  thin profile, the empty and the delayed ones included. Only E1 and the naturality of a
  section (built into `Scheme`) are used.
- `witness_bodyHom`: the witness body followed by `bodyHom n` is `n`.
- `eq_extend`: E6 along `bodyHom n` reduces every extension to the extension of the witness
  body.
- `stack_eta_of`, `stack_eta`: the eta law in stack form, which reads as the printed
  form. Let `h` be a family map out of the constant free family. The extension of the body
  `a ↦ h (return a)` is `h` applied to the profile (`lower`). For every scheme this follows
  from E3 (through E4, `returnLaw_of_agreement`) and E6.

Non-claims.
- Eta for arbitrary sections fails for `extend` (`section_eta_fails`), for every nonempty
  world category: at a world `c`, the constant return section of the free family on the
  one-point values is not the extension of its restriction to returns, because at the empty
  profile the extension is the bottom (`extend_empty`). So the eta law holds in stack form
  only. For every scheme with E1 and E6 the failure follows by `eq_extend`; the module does
  not state it.
- No uniqueness under a positive-only map class. On the signed side,
  `algebraic_extend_restrict` gives uniqueness among algebraic sections instead.
- No signed variant, no context, and no tail. No comparison with the shipped extension.
- No source syntax and no Rust twin.

Placement. A research leaf of `Minerva.Experiments.FutureEvidence` after
`FutureEvidenceThinExtension`; its namespace is `Minerva.Experiments.FutureEvidence.ThinUnique`.
-/

namespace Minerva.Experiments.FutureEvidence.ThinUnique

open MinervaOrder.FutureEvidence
open CategoryTheory DiscardChart ThinMonad ThinExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

/-! ## Sections of the free family on the exact returns -/

/-- The value of a section of thin profiles at an arrow is its current value at the target. -/
theorem mem_section_iff {E : Type u} [Category.{u} E] {F : E ⥤ Type u}
    (s : Section (thinDiagram F)) {z z' : E} (g : z ⟶ z') (v : F.obj z') :
    v ∈ (s.app z PUnit.unit).1.app g ↔ v ∈ (s.app z' PUnit.unit).1.app (𝟙 z') := by
  rw [← section_map s g]
  change _ ↔ v ∈ (s.app z PUnit.unit).1.app (g ≫ 𝟙 z')
  rw [Category.comp_id]

/-- Two sections of the free family on `Ret A` that agree at every return point are equal. -/
theorem sections_eq_of_returns (s t : Section (thinDiagram (Ret A)))
    (same : ∀ (c : C) (a : A.obj c),
      s.app ⟨c, (thinUnit A).app c a⟩ PUnit.unit = t.app ⟨c, (thinUnit A).app c a⟩ PUnit.unit) :
    s = t := by
  apply NatTrans.ext
  funext z
  apply ConcreteCategory.hom_ext
  intro x
  cases x
  apply Subtype.ext
  apply Behavior.ext_mem
  intro z' g v
  rw [mem_section_iff s g, mem_section_iff t g]
  obtain ⟨c', R'⟩ := z'
  have key : s.app ⟨c', R'⟩ PUnit.unit = t.app ⟨c', R'⟩ PUnit.unit := by
    obtain ⟨a, ha⟩ := v
    have general : ∀ q : (thinDiagram A).Elements, q = ⟨c', (thinUnit A).app c' a⟩ →
        s.app q PUnit.unit = t.app q PUnit.unit := by
      rintro q rfl
      exact same c' a
    exact general _ (Sigma.ext rfl (heq_of_eq ha))
  rw [key]

/-- E1 forces the extension of the witness body, at every thin profile. -/
theorem witness_forced (ext : Scheme C) (unit : UnitLaw ext) (A : C ⥤ Type u) :
    ext A _ (witnessBody A) = extend A _ (witnessBody A) :=
  sections_eq_of_returns _ _ fun c a =>
    (unit A _ (witnessBody A) c a).trans (extend_unit A _ (witnessBody A) c a).symm

/-! ## The free family map of a body -/

/-- The generator map of a body: at a return point, the body value. -/
def genMap {X : Family A} (n : Body X) : Ret A ⟶ X.A where
  app z := ↾fun w => retValue n z w.1 w.2
  naturality z z' g := by
    apply ConcreteCategory.hom_ext
    intro w
    exact (retValue_map n g w.1 w.2 _).symm

/-- The free family map of a body: the free extension of its generator map. -/
noncomputable def bodyHom {X : Family A} (n : Body X) : (thinMonad).free.obj (Ret A) ⟶ X where
  f := (thinMonad).map (genMap n) ≫ X.a
  h := by
    simp only [Functor.map_comp, Category.assoc, ← X.assoc]
    exact (thinMonad (C := (thinDiagram A).Elements)).μ.naturality_assoc (genMap n) X.a

/-- The witness body followed by the free family map of a body is the body. -/
theorem witness_bodyHom {X : Family A} (n : Body X) :
    witnessBody A ≫ Functor.whiskerLeft (CategoryOfElements.map (thinUnit A)) (bodyHom n).f =
      n := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  let p := (CategoryOfElements.map (thinUnit A)).obj x
  let w : (Ret A).obj p := ⟨x.2, rfl⟩
  have pure : (thinMap (genMap n)).app p ((thinUnit (Ret A)).app p w) =
      (thinUnit X.A).app p ((genMap n).app p w) :=
    Subtype.ext (Behavior.map_pure (genMap n) w)
  change X.a.app p ((thinMap (genMap n)).app p ((thinUnit (Ret A)).app p w)) = n.app x PUnit.unit
  rw [pure, action_pure]
  exact retValue_self n x rfl

/-! ## Uniqueness -/

/-- THEOREM: every scheme with E1 and E6 is `extend`. E6 is used only along the free maps
`bodyHom n`. -/
theorem eq_extend (ext : Scheme C) (unit : UnitLaw ext) (maps : MapLaw ext) : ext = extend := by
  have reduce : ∀ s : Scheme C, MapLaw s → ∀ (A : C ⥤ Type u) (X : Family A) (n : Body X),
      s A X n = s A _ (witnessBody A) ≫ (bodyHom n).f := by
    intro s law A X n
    rw [law, witness_bodyHom]
  funext A X n
  rw [reduce ext maps, reduce extend extend_maps, witness_forced ext unit]

/-! ## The stack eta law -/

/-- The constant free family on the values. -/
noncomputable abbrev freeFamily (A : C ⥤ Type u) : Family A :=
  constFamily A ((thinMonad).free.obj (values A))

/-- The return body of the constant free family. -/
noncomputable abbrev retBody (A : C ⥤ Type u) : Body (freeFamily A) :=
  constBody _ (thinUnit (values A))

/-- Eta in stack form, for every scheme with E3 and E6: the extension of the return body
followed by a family map is the family map applied to the profile. -/
theorem stack_eta_of (ext : Scheme C) (agree : Agreement ext) (maps : MapLaw ext)
    {X : Family A} (h : freeFamily A ⟶ X) (c : C) (R : (thinDiagram A).obj c) :
    (ext A X (retBody A ≫ Functor.whiskerLeft (CategoryOfElements.map (thinUnit A)) h.f)).app
        ⟨c, R⟩ PUnit.unit = h.f.app ⟨c, R⟩ (lower R) := by
  rw [← maps]
  change h.f.app ⟨c, R⟩ ((ext A (freeFamily A) (retBody A)).app ⟨c, R⟩ PUnit.unit) = _
  rw [returnLaw_of_agreement ext agree A c R]

/-- THEOREM: eta in stack form for `extend`. -/
theorem stack_eta {X : Family A} (h : freeFamily A ⟶ X) (c : C) (R : (thinDiagram A).obj c) :
    (extend A X (retBody A ≫ Functor.whiskerLeft (CategoryOfElements.map (thinUnit A)) h.f)).app
        ⟨c, R⟩ PUnit.unit = h.f.app ⟨c, R⟩ (lower R) :=
  stack_eta_of extend extend_agree extend_maps h c R

/-! ## Eta for arbitrary sections fails -/

/-- The one-point values. -/
abbrev point : C ⥤ Type u := (Functor.const C).obj PUnit.{u + 1}

/-- The constant return section of the free family on the one-point values. -/
noncomputable def constReturn : Section (freeFamily (point (C := C))).A where
  app z := ↾fun _ => (thinUnit (values point)).app ⟨z.1, PUnit.unit⟩ PUnit.unit
  naturality z z' g := by
    apply ConcreteCategory.hom_ext
    intro t
    change _ = (thinDiagram (values point)).map _ ((thinUnit (values point)).app _ PUnit.unit)
    rw [← NatTrans.naturality_apply]
    rfl

/-- The extension of `constReturn` restricted to returns is empty at the empty profile. -/
theorem constReturn_extend_empty (c : C) :
    ((extend point (freeFamily point)
        (Section.precompose.{u} (CategoryOfElements.map (thinUnit point)) constReturn)).app
          ⟨c, ⟨Behavior.empty, Behavior.empty_sub⟩⟩ PUnit.unit).1.app (𝟙 _) = ∅ := by
  classical
  rw [extend_empty]
  apply Finset.eq_empty_of_forall_notMem
  intro v member
  change v ∈ (((Behavior.empty.extendContext (toBase point)).map (incl _)).join).app (𝟙 _)
    at member
  change v ∈ (_ : Finset _).biUnion _ at member
  obtain ⟨r, hr, -⟩ := Finset.mem_biUnion.mp member
  obtain ⟨w, hw, -⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp hr
  obtain ⟨w', hw', -⟩ := (mem_extendContext (toBase point) Behavior.empty _ w).mp hw
  exact Finset.notMem_empty _ hw'

/-- Non-claim pin: eta for arbitrary sections fails for `extend` at every world `c`, so for
every nonempty world category. -/
theorem section_eta_fails (c : C) :
    ∃ (A : C ⥤ Type u) (X : Family A) (t : Section X.A),
      extend A X (Section.precompose.{u} (CategoryOfElements.map (thinUnit A)) t) ≠ t := by
  refine ⟨point, freeFamily point, constReturn, fun same => ?_⟩
  have empty := constReturn_extend_empty c
  rw [same] at empty
  change (Behavior.pure (B := values point) (c := ⟨c, PUnit.unit⟩) PUnit.unit).app (𝟙 _) = ∅
    at empty
  rw [Behavior.pure_current] at empty
  exact Finset.singleton_ne_empty _ empty

end Minerva.Experiments.FutureEvidence.ThinUnique

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.mem_section_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.mem_section_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.sections_eq_of_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.sections_eq_of_returns

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.witness_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.witness_forced

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.genMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.genMap

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.bodyHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.bodyHom

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.witness_bodyHom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.witness_bodyHom

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.eq_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.eq_extend

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.freeFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.freeFamily

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.retBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.retBody

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.stack_eta_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.stack_eta_of

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.stack_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.stack_eta

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.point

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.constReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.constReturn

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.constReturn_extend_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.constReturn_extend_empty

/-- info: 'Minerva.Experiments.FutureEvidence.ThinUnique.section_eta_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinUnique.section_eta_fails

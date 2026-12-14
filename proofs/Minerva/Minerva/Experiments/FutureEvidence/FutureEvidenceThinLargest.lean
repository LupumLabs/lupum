import Minerva.Experiments.FutureEvidence.FutureEvidenceThinExtension
import MinervaOrder.FutureEvidenceSafeCertificate

/-!
# The thin chart is the largest sequencing chart

THEOREM. Let N be a chart of profiles: a restriction-closed sub-presheaf of the profiles that
contains the returns. Let a scheme give an extension for every full algebra over the elements
of N. If the scheme satisfies E3 (agreement on families pulled back from the worlds), with E3
at full algebras over the worlds, and E6 for all algebra maps, then every profile of N is
thin (`thin_largest`). The proof uses two instances only, at each profile: E3 at the constant
truth family with the constant return body, and E6 at the mask (`thin_of_instances`). So every
family class that contains the constant truth family, the mask and the constant return body is
covered: the A5 generated-family class by `thin_of_instances`, and the class of all
families by `thin_largest`. The thin chart carries such a scheme: `extend`
(`extend_chartLawful`). So the thin chart is the largest chart with such a scheme
(`thin_chart_largest`). This is Theorem M (F7, F8).

Setting. A chart (`Chart`) gives a value diagram of its profiles (`Chart.profiles`) and a unit
(`Chart.unit`). A family is a full algebra over the elements of the chart (`Family`). A body
is a natural value at every return point (`Body`). A scheme gives an extension for every family
(`Scheme`). The constant family (`constFamily`) is a full algebra over the elements of the
worlds, pulled back to the chart. `UnitLaw`, `Agreement` and `MapLaw` are E1, E3 and E6 of
`FutureEvidenceThinExtension` with the thin chart replaced by N. A scheme of the thin
extension gives a scheme on the thin chart (`ofThin`), and E1, E3 and E6 transfer
(`ofThin_unit`, `ofThin_agree`, `ofThin_maps`).

Witness. The truth family `Omega` is the free full algebra on the one-point diagram of the
worlds; an element at a world is a cosieve. The truth body sends each value to the return of
the point (`truth`). By E3 its extension at R is the support of R (`mem_truthProfile`). The
return mask of R (`returnMask`) is the cosieve of arrows f where the restriction of R along f
is a return. Intersection with the return mask is a full algebra endomorphism of the constant
truth family, natural in the world and dependent on R (`mask`, with `mask_hom`). At a return
the mask is the top cosieve, so the mask fixes the truth body (`mask_body`). E6 at the mask
then says that the mask fixes the support of R. This holds exactly when R is thin
(`mask_fixes_iff_thin`).

Display. The proof uses no display. So the result holds for every display: for each display,
the safe profiles that are not thin are outside every chart with such a scheme.

Pins. The merge profile of K13 (worlds `0 → 1`, two values at `0`, one value at `1`) is safe
for the late display and is outside every such chart (`merge_excluded`). P2 is outside every
such chart; it is safe for the empty display (`p2_excluded`). The delayed singleton P3 is in
the thin chart (`p3_kept`).

Non-claims.
- Positive-only maps. E6 here is for all algebra maps of families. The mask is not a positive
  map: along the inclusion of the empty profile into a
  return its component changes from the zero map to the identity. So this theorem does not
  decide the positive-only class (K11, the shipped `extend_map`; Q374).
- E2 and E5 are not stated for charts. The theorem does not use E1 or E2.
- Full-algebra families only. The thin case of `FutureEvidenceThinExtension` has thin-algebra
  families; `ofThin` uses only the full algebras among them, through `ofFull`.
- No uniqueness: Theorem U is not mechanized here.
- E3 alone or E6 alone is not shown to be insufficient.
- No elaborator rule and no Rust twin.

Guards. Forty-two guards cover every declaration except the private `mem_join`.

Placement. A research leaf of `Minerva.Experiments.FutureEvidence` after
`FutureEvidenceThinExtension` and the legacy module `MinervaOrder.FutureEvidenceSafeCertificate`;
its namespace is `Minerva.Experiments.FutureEvidence.ThinLargest`.
-/

namespace Minerva.Experiments.FutureEvidence.ThinLargest

open MinervaOrder.FutureEvidence
open CategoryTheory DiscardChart ThinMonad

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

/-! ## Charts -/

/-- A chart: a restriction-closed set of profiles that contains the returns. -/
structure Chart (A : C ⥤ Type u) where
  Mem : ∀ {c : C}, Behavior A c → Prop
  restrict : ∀ {c d : C} {R : Behavior A c} (f : c ⟶ d), Mem R → Mem (R.restrict f)
  pure : ∀ {c : C} (a : A.obj c), Mem (Behavior.pure a)

namespace Chart

variable (N : Chart A)

/-- The profiles of a chart, with restriction. -/
def profiles : C ⥤ Type u where
  obj c := { R : Behavior A c // N.Mem R }
  map f := ↾fun R => ⟨R.1.restrict f, N.restrict f R.2⟩
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro R
    apply Subtype.ext
    exact restrict_id R.1
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro R
    apply Subtype.ext
    exact restrict_comp R.1 f g

/-- The unit of a chart: the return of a value. -/
def unit : A ⟶ N.profiles where
  app _ := ↾fun a => ⟨Behavior.pure a, N.pure a⟩
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    exact (Behavior.restrict_pure a f).symm

/-- The map of the chart to the worlds. -/
def toBase : N.profiles ⟶ ThinExtension.base where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

end Chart

/-- The thin chart. -/
def thinChart (A : C ⥤ Type u) : Chart A where
  Mem := fun R => Thin R
  restrict := fun f h => Behavior.Sub.restrict h f
  pure := fun a => Behavior.pure_sub a

/-- The profiles of the thin chart are the thin profiles. -/
theorem thinChart_profiles : (thinChart A).profiles = thinDiagram A := rfl

/-! ## Families, bodies, schemes and laws on a chart -/

/-- A family over a chart: a full algebra over the elements of its profiles. -/
abbrev Family (N : Chart A) := Algebra N.profiles.Elements

/-- A body: a natural value of the family at every return point. -/
abbrev Body {N : Chart A} (X : Family N) := Section (CategoryOfElements.map N.unit ⋙ X.A)

/-- An extension scheme on a chart: an extension for every family. -/
abbrev Scheme (N : Chart A) := ∀ X : Family N, Body X → Section X.A

/-- A profile, read over the elements of the worlds. -/
def lower {c : C} (R : Behavior A c) :
    Behavior (ThinExtension.values A) (ThinExtension.pt c) :=
  R.precompose (CategoryOfElements.π ThinExtension.base)

/-- The family pulled back from the worlds. -/
noncomputable def constFamily (N : Chart A) (Y : Algebra (ThinExtension.base (C := C)).Elements) :
    Family N :=
  (Algebra.reindex N.toBase).obj Y

/-- The body of a constant family given by an ordinary value map. -/
def constBody (N : Chart A) (Y : Algebra (ThinExtension.base (C := C)).Elements)
    (f : ThinExtension.values A ⟶ Y.A) : Body (constFamily N Y) where
  app x := ↾fun _ => f.app ⟨x.1, PUnit.unit⟩ x.2
  naturality x y k := by
    apply ConcreteCategory.hom_ext
    intro t
    let k' := CategoryOfElements.homMk (F := ThinExtension.base (C := C)) ⟨x.1, PUnit.unit⟩
      ⟨y.1, PUnit.unit⟩ k.1 rfl
    have natural := f.naturality_apply k' x.2
    change f.app ⟨y.1, PUnit.unit⟩ (A.map k.1 x.2) = Y.A.map k' (f.app ⟨x.1, PUnit.unit⟩ x.2)
      at natural
    rw [k.property] at natural
    change f.app ⟨y.1, PUnit.unit⟩ y.2 = Y.A.map _ (f.app ⟨x.1, PUnit.unit⟩ x.2)
    rw [natural]
    exact ThinExtension.map_congr_val Y.A _ _ rfl _

/-- E1 on a chart: the extension at a return is the body. -/
def UnitLaw (N : Chart A) (ext : Scheme N) : Prop :=
  ∀ (X : Family N) (n : Body X) (c : C) (a : A.obj c),
    (ext X n).app ⟨c, N.unit.app c a⟩ PUnit.unit = n.app ⟨c, a⟩ PUnit.unit

/-- E3 on a chart: on a family pulled back from the worlds, the extension is the ordinary
Kleisli extension. -/
def Agreement (N : Chart A) (ext : Scheme N) : Prop :=
  ∀ (Y : Algebra (ThinExtension.base (C := C)).Elements) (f : ThinExtension.values A ⟶ Y.A)
    (c : C) (R : N.profiles.obj c),
    (ext (constFamily N Y) (constBody N Y f)).app ⟨c, R⟩ PUnit.unit =
      Y.a.app (ThinExtension.pt c) ((lower R.1).map f)

/-- E6 on a chart: the extension commutes with all algebra maps of families. -/
def MapLaw (N : Chart A) (ext : Scheme N) : Prop :=
  ∀ (X Y : Family N) (h : X ⟶ Y) (n : Body X),
    ext X n ≫ h.f = ext Y (n ≫ Functor.whiskerLeft (CategoryOfElements.map N.unit) h.f)

/-- E1, E3 and E6 on a chart. -/
structure Lawful (N : Chart A) (ext : Scheme N) : Prop where
  unit : UnitLaw N ext
  agree : Agreement N ext
  maps : MapLaw N ext

/-! ## The thin chart is an instance -/

/-- A scheme of the thin extension, on the full-algebra families of the thin chart. -/
noncomputable def ofThin (ext : ThinExtension.Scheme C) : Scheme (thinChart A) :=
  fun X n => ext A (ThinExtension.ofFull (A := A) X) n

theorem ofThin_unit (ext : ThinExtension.Scheme C) (unit : ThinExtension.UnitLaw ext) :
    UnitLaw (thinChart A) (ofThin ext) :=
  fun X n c a => unit A (ThinExtension.ofFull (A := A) X) n c a

theorem ofThin_maps (ext : ThinExtension.Scheme C) (maps : ThinExtension.MapLaw ext) :
    MapLaw (thinChart A) (ofThin ext) :=
  fun X Y h n => maps A (ThinExtension.ofFull (A := A) X) (ThinExtension.ofFull (A := A) Y)
    ((Monad.algebraFunctorOfMonadHom (toProfileMonad (C := (thinDiagram A).Elements))).map h) n

theorem ofThin_agree (ext : ThinExtension.Scheme C) (agree : ThinExtension.Agreement ext) :
    Agreement (thinChart A) (ofThin ext) :=
  fun Y f c R => agree A ((Monad.algebraFunctorOfMonadHom
    (toProfileMonad (C := (ThinExtension.base (C := C)).Elements))).obj Y) f c R

/-- `extend` meets E1, E3 and E6 on the thin chart, so the chart laws are not vacuous. -/
theorem extend_chartLawful : Lawful (thinChart A) (ofThin ThinExtension.extend) :=
  ⟨ofThin_unit _ ThinExtension.extend_unit, ofThin_agree _ ThinExtension.extend_agree,
    ofThin_maps _ ThinExtension.extend_maps⟩

/-! ## The truth family and the return mask -/

/-- The one-point diagram of the worlds. -/
abbrev one : (ThinExtension.base (C := C)).Elements ⥤ Type u :=
  (Functor.const _).obj PUnit.{u + 1}

/-- The truth family: the free full algebra on the one-point diagram. -/
noncomputable abbrev Omega : Algebra (ThinExtension.base (C := C)).Elements :=
  (monad (C := (ThinExtension.base (C := C)).Elements)).free.obj one

/-- The truth body: the return of the point at every value. -/
noncomputable def truth (A : C ⥤ Type u) : ThinExtension.values A ⟶ (Omega (C := C)).A :=
  ({ app := fun _ => ↾fun _ => PUnit.unit, naturality := fun _ _ _ => rfl } :
    ThinExtension.values A ⟶ one) ≫ MinervaOrder.FutureEvidence.unit one

private theorem mem_join {E : Type u} [Category.{u} E] {F : E ⥤ Type u} {x y : E}
    (R : Behavior (MinervaOrder.FutureEvidence.diagram F) x) (f : x ⟶ y) (b : F.obj y) :
    b ∈ R.join.app f ↔ ∃ r ∈ R.app f, b ∈ r.app (𝟙 y) := by
  classical
  change b ∈ (R.app f).biUnion (fun r => r.app (𝟙 y)) ↔ _
  rw [Finset.mem_biUnion]

/-- The ordinary extension of the truth body at a profile. -/
noncomputable def truthProfile {c : C} (R : Behavior A c) :
    Behavior (one (C := C)) (ThinExtension.pt c) :=
  (Omega (C := C)).a.app (ThinExtension.pt c) ((lower R).map (truth A))

/-- The ordinary extension of the truth body is the support. -/
theorem mem_truthProfile {c : C} (R : Behavior A c) {y : (ThinExtension.base (C := C)).Elements}
    (g : ThinExtension.pt c ⟶ y) (v : (one (C := C)).obj y) :
    v ∈ (truthProfile R).app g ↔ (R.app g.1).Nonempty := by
  refine (mem_join ((lower R).map (truth A)) g v).trans ?_
  constructor
  · rintro ⟨r, hr, -⟩
    obtain ⟨a, ha, -⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp hr
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, (CurrentGenerated.mem_map_iff _ _ _ _).mpr ⟨a, ha, rfl⟩,
      Finset.mem_singleton.mpr rfl⟩

/-- A cosieve of a world, read at a point of the worlds. -/
def liftCosieve {x : (ThinExtension.base (C := C)).Elements} (S : Cosieve x.1) : Cosieve x where
  arrows g := S.arrows g.1
  closed g member := S.closed g.1 member

/-- The return mask of a profile: the arrows where the restriction is a return. -/
def returnMask {c : C} (R : Behavior A c) : Cosieve (ThinExtension.pt (C := C) c) :=
  liftCosieve (x := ThinExtension.pt c) (returnCosieve (𝟙 A) R)

variable (N : Chart A)

/-- The return mask follows restriction of the profile. -/
theorem returnMask_restrict {z z' : N.profiles.Elements} (k : z ⟶ z') :
    (returnMask z.2.1).restrict ((CategoryOfElements.map N.toBase).map k) =
      returnMask z'.2.1 := by
  have same : z'.2.1 = z.2.1.restrict k.1 := (congrArg Subtype.val k.property).symm
  apply Cosieve.ext
  intro y g
  change (returnCosieve (𝟙 A) z.2.1).arrows (k.1 ≫ g.1) ↔
    (returnCosieve (𝟙 A) z'.2.1).arrows g.1
  rw [same, returnCosieve_restrict]
  rfl

/-- Intersection with the return mask, at every point of the chart. -/
noncomputable def maskNat :
    (constFamily N (Omega (C := C))).A ⟶ (constFamily N (Omega (C := C))).A where
  app z := ↾fun (Q : Behavior (one (C := C)) ((CategoryOfElements.map N.toBase).obj z)) =>
    Q.mask (returnMask z.2.1)
  naturality z z' k := by
    apply ConcreteCategory.hom_ext
    intro Q
    change (Q.restrict ((CategoryOfElements.map N.toBase).map k)).mask (returnMask z'.2.1) =
      (Q.mask (returnMask z.2.1)).restrict ((CategoryOfElements.map N.toBase).map k)
    rw [Behavior.restrict_mask]
    exact congrArg _ (returnMask_restrict N k).symm

/-- The action of the constant truth family, by members. -/
theorem mem_action {z : N.profiles.Elements}
    (Z : Behavior (constFamily N (Omega (C := C))).A z)
    {y : (ThinExtension.base (C := C)).Elements} (g : (CategoryOfElements.map N.toBase).obj z ⟶ y)
    (v : (one (C := C)).obj y) :
    v ∈ ((constFamily N (Omega (C := C))).a.app z Z).app g ↔
      ∃ w ∈ Z.app (ContextLift.arrow N.toBase g),
        v ∈ (w : Behavior (one (C := C)) _).app ((ContextLift.endpointIso N.toBase g).hom ≫ 𝟙 y) := by
  refine (mem_join (Z.extendContext N.toBase) g v).trans ?_
  constructor
  · rintro ⟨r, hr, hv⟩
    obtain ⟨w, hw, rfl⟩ := (ThinExtension.mem_extendContext N.toBase Z g r).mp hr
    exact ⟨w, hw, hv⟩
  · rintro ⟨w, hw, hv⟩
    exact ⟨_, (ThinExtension.mem_extendContext N.toBase Z g _).mpr ⟨w, hw, rfl⟩, hv⟩

/-- The return mask at the target of a context lift is the mask at its arrow. -/
theorem returnMask_target {z : N.profiles.Elements} {y : (ThinExtension.base (C := C)).Elements}
    (g : (CategoryOfElements.map N.toBase).obj z ⟶ y) :
    (returnMask (ContextLift.target N.toBase g).2.1).arrows
        ((ContextLift.endpointIso N.toBase g).hom ≫ 𝟙 y) ↔
      (returnMask z.2.1).arrows g := by
  change (returnCosieve (𝟙 A) (z.2.1.restrict g.1)).arrows (𝟙 y.1 ≫ 𝟙 y.1) ↔
    (returnCosieve (𝟙 A) z.2.1).arrows g.1
  rw [returnCosieve_restrict, Category.comp_id]
  change (returnCosieve (𝟙 A) z.2.1).arrows (g.1 ≫ 𝟙 y.1) ↔ _
  rw [Category.comp_id]

/-- The mask commutes with the action of the constant truth family. -/
theorem mask_hom :
    (monad (C := N.profiles.Elements)).map (maskNat N) ≫ (constFamily N (Omega (C := C))).a =
      (constFamily N (Omega (C := C))).a ≫ maskNat N := by
  ext z Z
  change Behavior (constFamily N (Omega (C := C))).A z at Z
  change (constFamily N (Omega (C := C))).a.app z (Behavior.map (maskNat N) Z) =
    Behavior.mask (B := one (C := C)) ((constFamily N (Omega (C := C))).a.app z Z)
      (returnMask z.2.1)
  apply Behavior.ext_mem
  intro y g v
  refine (mem_action N _ g v).trans (Iff.trans ?_ (Behavior.mem_mask _ _ g v).symm)
  refine Iff.trans ?_ (and_congr_right fun _ => (mem_action N Z g v).symm)
  constructor
  · rintro ⟨w', hw', hv⟩
    obtain ⟨w, hw, rfl⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp hw'
    have hv' := (Behavior.mem_mask _ _ _ _).mp hv
    exact ⟨(returnMask_target N g).mp hv'.1, w, hw, hv'.2⟩
  · rintro ⟨inside, w, hw, hv⟩
    exact ⟨_, (CurrentGenerated.mem_map_iff _ _ _ _).mpr ⟨w, hw, rfl⟩,
      (Behavior.mem_mask _ _ _ _).mpr ⟨(returnMask_target N g).mpr inside, hv⟩⟩

/-- The return mask: a full algebra endomorphism of the constant truth family. -/
noncomputable def mask : constFamily N (Omega (C := C)) ⟶ constFamily N (Omega (C := C)) where
  f := maskNat N
  h := mask_hom N

/-- At a return the mask is the top cosieve, so the mask fixes the truth body. -/
theorem mask_body :
    constBody N Omega (truth A) ≫
        Functor.whiskerLeft (CategoryOfElements.map N.unit) (mask N).f =
      constBody N Omega (truth A) := by
  ext x t
  change Behavior.mask (B := one (C := C)) ((truth A).app ⟨x.1, PUnit.unit⟩ x.2)
      (returnMask (Behavior.pure x.2)) =
    (truth A).app ⟨x.1, PUnit.unit⟩ x.2
  apply Behavior.ext_mem
  intro y g v
  rw [Behavior.mem_mask]
  exact ⟨fun member => member.2,
    fun member => ⟨⟨A.map g.1 x.2, Behavior.restrict_pure x.2 g.1⟩, member⟩⟩

/-- The mask fixes the support of a profile exactly when the profile is thin. -/
theorem mask_fixes_iff_thin {c : C} (R : Behavior A c) :
    (truthProfile R).mask (returnMask R) = truthProfile R ↔ Thin R := by
  rw [thin_iff_nonempty_iff_return]
  constructor
  · intro fixed d f
    constructor
    · intro nonempty
      let g : ThinExtension.pt c ⟶ ThinExtension.pt d :=
        CategoryOfElements.homMk (ThinExtension.pt c) (ThinExtension.pt d) f rfl
      have member : (PUnit.unit : (one (C := C)).obj (ThinExtension.pt d)) ∈
          ((truthProfile R).mask (returnMask R)).app g := by
        rw [fixed]
        exact (mem_truthProfile R g _).mpr nonempty
      obtain ⟨a, same⟩ := ((Behavior.mem_mask _ _ _ _).mp member).1
      exact ⟨a, same⟩
    · rintro ⟨a, same⟩
      obtain ⟨a', ha'⟩ := returnCosieve_le (𝟙 A) R f ⟨a, same⟩
      exact ⟨_, ha'⟩
  · intro thin
    apply Behavior.ext_mem
    intro y g v
    rw [Behavior.mem_mask]
    refine ⟨fun member => member.2, fun member => ⟨?_, member⟩⟩
    obtain ⟨a, same⟩ := (thin _ g.1).mp ((mem_truthProfile R g v).mp member)
    exact ⟨a, same⟩

/-! ## The thin chart is the largest -/

/-- THEOREM: at one profile of a chart, two law instances force thinness: E3 at the truth
family and the truth body, and E6 at the mask, both at that profile. -/
theorem thin_of_instances (ext : Scheme N) {c : C} {R : Behavior A c} (mem : N.Mem R)
    (agree : (ext (constFamily N Omega) (constBody N Omega (truth A))).app ⟨c, ⟨R, mem⟩⟩
        PUnit.unit = (Omega (C := C)).a.app (ThinExtension.pt c) ((lower R).map (truth A)))
    (maps : (mask N).f.app ⟨c, ⟨R, mem⟩⟩
        ((ext (constFamily N Omega) (constBody N Omega (truth A))).app ⟨c, ⟨R, mem⟩⟩
          PUnit.unit) =
      (ext (constFamily N Omega) (constBody N Omega (truth A) ≫
        Functor.whiskerLeft (CategoryOfElements.map N.unit) (mask N).f)).app ⟨c, ⟨R, mem⟩⟩
          PUnit.unit) :
    Thin R := by
  rw [mask_body] at maps
  change Behavior.mask (B := one (C := C))
      ((ext _ (constBody N Omega (truth A))).app ⟨c, ⟨R, mem⟩⟩ PUnit.unit) (returnMask R) =
    (ext _ (constBody N Omega (truth A))).app ⟨c, ⟨R, mem⟩⟩ PUnit.unit at maps
  rw [agree] at maps
  exact (mask_fixes_iff_thin R).mp maps

/-- THEOREM: on a chart with a scheme that meets E3 and all-map E6, every profile is thin. -/
theorem thin_largest (ext : Scheme N) (agree : Agreement N ext) (maps : MapLaw N ext)
    {c : C} {R : Behavior A c} (mem : N.Mem R) : Thin R :=
  thin_of_instances N ext mem (agree _ _ c ⟨R, mem⟩)
    (congrArg
      (fun s : Section (constFamily N (Omega (C := C))).A => s.app ⟨c, ⟨R, mem⟩⟩ PUnit.unit)
      (maps _ _ (mask N) (constBody N Omega (truth A))))

/-- THEOREM: the thin chart carries a scheme that meets E1, E3 and E6, and every chart with a
scheme that meets E3 and all-map E6 is inside the thin chart. -/
theorem thin_chart_largest :
    Lawful (thinChart A) (ofThin ThinExtension.extend) ∧
      ∀ N : Chart A, (∃ ext : Scheme N, Agreement N ext ∧ MapLaw N ext) →
        ∀ {c : C} (R : Behavior A c), N.Mem R → (thinChart A).Mem R :=
  ⟨extend_chartLawful, fun N ⟨ext, agree, maps⟩ _ _ mem => thin_largest N ext agree maps mem⟩

/-! ## Pins -/

open MinervaOrder.RestrictedEvidence.Examples (merging)

/-- The merge profile of K13 is safe for the late display and is outside every chart that
carries a scheme that meets E3 and all-map E6. -/
theorem merge_excluded :
    Safe SafeCertificate.lateDisplay merge ∧
      ∀ (N : Chart merging) (ext : Scheme N), Agreement N ext → MapLaw N ext → ¬ N.Mem merge :=
  ⟨SafeCertificate.merge_safe_late,
    fun N ext agree maps mem => merge_not_thin (thin_largest N ext agree maps mem)⟩

/-- P2 is safe for the empty display and is outside every chart that carries a scheme that
meets E3 and all-map E6. -/
theorem p2_excluded :
    Safe SafeCertificate.emptyDisplay p2 ∧
      ∀ (N : Chart injection) (ext : Scheme N), Agreement N ext → MapLaw N ext → ¬ N.Mem p2 :=
  ⟨SafeCertificate.p2_safe_without_cert.1,
    fun N ext agree maps mem => p2_not_thin (thin_largest N ext agree maps mem)⟩

/-- The delayed singleton P3 is in the thin chart. -/
theorem p3_kept : (thinChart injection).Mem p3 := p3_thin

end Minerva.Experiments.FutureEvidence.ThinLargest

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.Chart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.Chart

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.Chart.profiles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.Chart.profiles

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.Chart.unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.Chart.unit

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.Chart.toBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.Chart.toBase

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.thinChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.thinChart

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.Family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.Family

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.Body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.Body

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.Scheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.Scheme

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.lower

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.constFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.constFamily

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.constBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.constBody

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.UnitLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.UnitLaw

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.Agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.Agreement

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.MapLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.MapLaw

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.Lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.Lawful

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.ofThin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.ofThin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.one

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.Omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.Omega

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.truth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.truth

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.truthProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.truthProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.liftCosieve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.liftCosieve

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.returnMask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.returnMask

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.thinChart_profiles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.thinChart_profiles

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.ofThin_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.ofThin_unit

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.ofThin_maps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.ofThin_maps

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.ofThin_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.ofThin_agree

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.extend_chartLawful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.extend_chartLawful

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.mem_truthProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.mem_truthProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.returnMask_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.returnMask_restrict

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.maskNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.maskNat

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.mem_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.mem_action

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.returnMask_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.returnMask_target

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.mask_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.mask_hom

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.mask

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.mask_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.mask_body

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.mask_fixes_iff_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.mask_fixes_iff_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.thin_of_instances' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.thin_of_instances

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.thin_largest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.thin_largest

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.thin_chart_largest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.thin_chart_largest

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.merge_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.merge_excluded

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.p2_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.p2_excluded

/-- info: 'Minerva.Experiments.FutureEvidence.ThinLargest.p3_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinLargest.p3_kept

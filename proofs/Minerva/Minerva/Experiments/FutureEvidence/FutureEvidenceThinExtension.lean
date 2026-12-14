import MinervaOrder.FutureEvidenceThinMonad

/-!
# Dependent sequencing laws on thin profiles

THEOREM. On the thin submonad, the action of a family on its evidence profile (`extend`)
satisfies E1, E2, E3 and E6 of our reading A2 of the law template, with E4 and E5 as
consequences (`returnLaw_of_agreement`, `kleisli_of_value`). This holds for every small world
category, every value diagram and every thin-algebra family over the elements of the thin
profiles (`extend_lawful`). The template has no context, no Beck-Chevalley condition and no
signed variant, so it is not yet a dependent Kleisli extension in the printed sense. `extend`
is a separate operator: it has the formula shape of the shipped extension (K10), with no tail
context and no positive transport. `ThinSigned.signed_extend_eq_thin` identifies it with the
shipped extension at the constant tail over the terminal context.

Setting. A family is an algebra of the thin monad over the elements of `thinDiagram A`
(`Family`). A full algebra over the elements of the thin profiles gives a family
(`ofFull`); its action is the restriction of the full action. A body is
a natural value at every return point (`Body`). A scheme gives an extension for every value
diagram and every family (`Scheme`). `reindex` pulls a family back along a context map. Its
action rebuilds the target profile with `Behavior.extendContext`.

Candidate (`extend`). Let R be thin and let R have the value a at a future arrow f. Then the
restriction of R along f is the return of a (`restrict_eq_unit`). The evidence profile holds
the body value at a at f, with no transport (`evidence`). The extension is the family action
on the evidence profile. At the empty profile the extension is the
bottom of the algebra (`extend_empty`).

Laws.
- E1, `extend_unit`: the extension at a return is the body.
- E2, `extend_assoc`: after a Kleisli map `k`, the extension equals the extension, over the
  family pulled back along `μ ∘ T k`, of its own restriction to returns. That restriction is
  the pointwise body `a' ↦ n*(k a')` (`kleisli_unit`). The proof uses the algebra
  associativity once.
- E3, `extend_agree`: on a family pulled back from the worlds, the extension is the ordinary
  Kleisli extension `α ∘ T n`.
- E4, `extend_ret`: the generic return body extends to the identity. For every scheme, E4
  follows from E3 and the right unit law of the monad (`returnLaw_of_agreement`).
- E5, `extend_stable`: the extension commutes with substitution along a value map. This is E2
  at `k = σ ≫ η`, up to `reindex` (`kleisli_of_value`). World
  restriction is the naturality of a section; every scheme has it (`world_restriction`).
- E6, `extend_maps`: the extension commutes with algebra maps of families.

Obstruction. `UnrestrictedAssociativity.no_associative_extension` refutes the witness-erasure
instance for all profiles at the Boolean pair, which is not thin. On thin profiles this
instance holds for `extend`: discard after the extension of the witness body is the ordinary
bind of the constant unit body (`witness_erasure`, from `witness_current`). This is a direct
computation for `extend` (E6 with E3 in content), not a consequence of `Lawful` for an
arbitrary scheme. One world: each thin profile is empty or a return, as in the maybe monad
(`one_world_cases`). `one_world_lawful` is the corollary of `extend_lawful` at one world.

Non-claims.
- The template is the A2 reading prompt as Lean predicates. compared the
  template with the printed definitions (verdict (b): a preceding context and a dependent
  tail are the two omissions the packet names; the printed eta law is the stack form). E2
  writes the body `a' ↦ n*(k a')` as the restriction to returns of `n* ∘ (μ ∘ T k)`; the two
  agree by the unit law of the monad (`kleisli_unit`). E5 covers value maps only, not a separate
  context with Beck-Chevalley squares.
- No uniqueness: the module does not show that `extend` is the only lawful scheme; see
  `ThinUnique.eq_extend`.
- The printed eta law is the stack form; `ThinUnique.stack_eta` proves it and
  `ThinUnique.section_eta_fails` refutes the arbitrary-section form.
- The signed variant (A3: negative tail, positive result) is not addressed here. Families here
  have no positive transport; the signed side is in `FutureEvidenceThinSigned`.
- Question (ii) is answered in `FutureEvidenceThinLargest` for the all-map class.
- No source syntax, no elaborator rule, and no Rust twin.

Placement. A research leaf of `Minerva.Experiments.FutureEvidence` after the legacy module
`MinervaOrder.FutureEvidenceThinMonad`; its namespace is
`Minerva.Experiments.FutureEvidence.ThinExtension`.
-/

namespace Minerva.Experiments.FutureEvidence.ThinExtension

open MinervaOrder.FutureEvidence
open CategoryTheory DiscardChart ThinMonad

universe u

variable {C : Type u} [Category.{u} C]

/-! ## Thin algebras and their laws -/

section Algebras

variable {E : Type u} [Category.{u} E]

/-- An algebra of the thin monad. -/
abbrev ThinAlgebra (E : Type u) [Category.{u} E] := Monad.Algebra (thinMonad (C := E))

theorem action_pure (X : ThinAlgebra E) (x : E) (b : X.A.obj x) :
    X.a.app x ((thinUnit X.A).app x b) = b :=
  congrArg (fun α => α.app x b) X.unit

theorem action_join (X : ThinAlgebra E) (x : E) (R : (thinDiagram (thinDiagram X.A)).obj x) :
    X.a.app x ((thinMult X.A).app x R) = X.a.app x ((thinMap X.a).app x R) :=
  congrArg (fun α => α.app x R) X.assoc

theorem hom_action {X Y : ThinAlgebra E} (h : X ⟶ Y) (x : E) (R : (thinDiagram X.A).obj x) :
    h.f.app x (X.a.app x R) = Y.a.app x ((thinMap h.f).app x R) :=
  (congrArg (fun α => α.app x R) h.h).symm

theorem action_congr (X : ThinAlgebra E) {x : E} {R S : (thinDiagram X.A).obj x}
    (same : R.1 = S.1) : X.a.app x R = X.a.app x S :=
  congrArg (X.a.app x) (Subtype.ext same)

end Algebras

private theorem map_map {E : Type u} [Category.{u} E] {F G H : E ⥤ Type u} {x : E}
    (R : Behavior F x) (θ : F ⟶ G) (ρ : G ⟶ H) : (R.map θ).map ρ = R.map (θ ≫ ρ) := by
  apply Behavior.ext_mem
  intro d f b
  simp only [CurrentGenerated.mem_map_iff]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨θ.app d a, ⟨a, ha, rfl⟩, rfl⟩

/-- Two arrows of a category of elements with the same underlying arrow act equally. -/
theorem map_congr_val {F : C ⥤ Type u} (G : F.Elements ⥤ Type u) {x y : F.Elements}
    (f g : x ⟶ y) (same : f.1 = g.1) (v : G.obj x) : G.map f v = G.map g v :=
  congrArg (fun h => G.map h v) (CategoryOfElements.ext _ f g same)

/-- Two composable arrows act as any arrow with the composite underlying arrow. -/
theorem map_map_val {F : C ⥤ Type u} (G : F.Elements ⥤ Type u) {x y z : F.Elements}
    (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z) (same : f.1 ≫ g.1 = h.1) (v : G.obj x) :
    G.map g (G.map f v) = G.map h v := by
  rw [← Functor.map_comp_apply]
  exact map_congr_val G _ _ same v

/-- A global section is transported by every arrow. -/
theorem section_map {E : Type u} [Category.{u} E] {G : E ⥤ Type u} (s : Section G)
    {x y : E} (f : x ⟶ y) : G.map f (s.app x PUnit.unit) = s.app y PUnit.unit :=
  (s.naturality_apply f PUnit.unit).symm

/-! ## Reindexing thin algebras along a context map -/

section Reindex

variable {D E : C ⥤ Type u} (θ : D ⟶ E)

open scoped Classical in
theorem mem_extendContext {B : E.Elements ⥤ Type u} {x : D.Elements}
    (R : Behavior (CategoryOfElements.map θ ⋙ B) x) {y : E.Elements}
    (f : (CategoryOfElements.map θ).obj x ⟶ y) (v : B.obj y) :
    v ∈ (R.extendContext θ).app f ↔
      ∃ w ∈ R.app (ContextLift.arrow θ f), B.map (ContextLift.endpointIso θ f).hom w = v := by
  change v ∈ (R.app (ContextLift.arrow θ f)).image _ ↔ _
  rw [Finset.mem_image]

theorem thin_extendContext {B : E.Elements ⥤ Type u} {x : D.Elements}
    (R : Behavior (CategoryOfElements.map θ ⋙ B) x) (thin : Thin R) :
    Thin (R.extendContext θ) := by
  intro y f
  apply Finset.card_le_one.mpr
  intro v hv w hw
  obtain ⟨v', hv', rfl⟩ := (mem_extendContext θ R f v).mp hv
  obtain ⟨w', hw', rfl⟩ := (mem_extendContext θ R f w).mp hw
  rw [thin_unique thin hv' hw']

/-- The thin part of the context comparison. -/
noncomputable def thinContext (B : E.Elements ⥤ Type u) :
    thinDiagram (CategoryOfElements.map θ ⋙ B) ⟶ CategoryOfElements.map θ ⋙ thinDiagram B where
  app _ := ↾fun R => ⟨R.1.extendContext θ, thin_extendContext θ R.1 R.2⟩
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro R
    apply Subtype.ext
    exact (contextIso θ B).inv.naturality_apply f R.1

/-- A thin algebra over `E.Elements`, pulled back along `θ`. -/
noncomputable def reindex (X : ThinAlgebra E.Elements) : ThinAlgebra D.Elements where
  A := CategoryOfElements.map θ ⋙ X.A
  a := thinContext θ X.A ≫ Functor.whiskerLeft (CategoryOfElements.map θ) X.a
  unit := by
    ext x b
    change X.a.app _ ⟨(Behavior.pure (B := CategoryOfElements.map θ ⋙ X.A) b).extendContext θ, _⟩ = b
    exact (action_congr X (Behavior.extendContext_pure θ x b)).trans (action_pure X _ b)
  assoc := by
    ext x R
    let tc := thinContext θ X.A
    let Z : (thinDiagram (thinDiagram X.A)).obj ((CategoryOfElements.map θ).obj x) :=
      ⟨(R.1.map tc).extendContext θ, thin_extendContext θ _ (Behavior.Sub.map tc R.2)⟩
    change X.a.app _ ⟨((R.1.map (incl _)).join).extendContext θ, _⟩ =
      X.a.app _ ⟨(R.1.map (tc ≫ Functor.whiskerLeft (CategoryOfElements.map θ) X.a)).extendContext θ, _⟩
    have first : ((R.1.map (incl _)).join).extendContext θ = (Z.1.map (incl X.A)).join := by
      change _ = (((R.1.map tc).extendContext θ).map (incl X.A)).join
      rw [Behavior.extendContext_join, map_map, ← Behavior.extendContext_map, map_map]
      rfl
    have second : (R.1.map (tc ≫ Functor.whiskerLeft (CategoryOfElements.map θ) X.a)).extendContext θ =
        Z.1.map X.a := by
      change _ = ((R.1.map tc).extendContext θ).map (X.a : thinDiagram X.A ⟶ X.A)
      rw [← map_map]
      exact Behavior.extendContext_map θ (X.a : thinDiagram X.A ⟶ X.A) (R.1.map tc)
    exact (action_congr X first).trans ((action_join X _ Z).trans (action_congr X second.symm))

theorem reindex_action (X : ThinAlgebra E.Elements) (x : D.Elements)
    (R : (thinDiagram (CategoryOfElements.map θ ⋙ X.A)).obj x) :
    ((reindex θ X).a.app x R) =
      X.a.app ((CategoryOfElements.map θ).obj x) ⟨R.1.extendContext θ, thin_extendContext θ R.1 R.2⟩ :=
  rfl

end Reindex

/-! ## Families, bodies, and extension schemes -/

variable {A : C ⥤ Type u}

/-- A computation family over thin profiles: a thin algebra over their elements. -/
abbrev Family (A : C ⥤ Type u) := ThinAlgebra (thinDiagram A).Elements

/-- A full algebra over the elements of the thin profiles is a family, through the inclusion
of the thin monad into the profile monad. -/
noncomputable def ofFull (X : Algebra (thinDiagram A).Elements) : Family A :=
  (Monad.algebraFunctorOfMonadHom (toProfileMonad (C := (thinDiagram A).Elements))).obj X

/-- A body: a natural value of the family at every return point. -/
abbrev Body (X : Family A) := Section (CategoryOfElements.map (thinUnit A) ⋙ X.A)

/-- An extension scheme: an extension operator for every value diagram and family. -/
abbrev Scheme (C : Type u) [Category.{u} C] :=
  ∀ (A : C ⥤ Type u) (X : Family A), Body X → Section X.A

/-- The Kleisli map of a thin-valued value map. -/
noncomputable def kleisli {A' : C ⥤ Type u} (k : A' ⟶ thinDiagram A) :
    thinDiagram A' ⟶ thinDiagram A :=
  thinMap k ≫ thinMult A

/-- The pullback of a family along a Kleisli map. -/
noncomputable def kleisliFamily {A' : C ⥤ Type u} (k : A' ⟶ thinDiagram A) (X : Family A) :
    Family A' :=
  reindex (kleisli k) X

/-- The pullback of a family along a value map. -/
noncomputable def substFamily {A' : C ⥤ Type u} (σ : A' ⟶ A) (X : Family A) : Family A' :=
  reindex (thinMap σ) X

/-- The worlds as a context. -/
abbrev base : C ⥤ Type u := (Functor.const C).obj PUnit.{u + 1}

/-- The value diagram over the elements of the worlds. -/
abbrev values (A : C ⥤ Type u) : (base (C := C)).Elements ⥤ Type u :=
  CategoryOfElements.π base ⋙ A

/-- The point of the worlds at a world. -/
def pt (c : C) : (base (C := C)).Elements := ⟨c, PUnit.unit⟩

/-- The map of thin profiles to the worlds. -/
def toBase (A : C ⥤ Type u) : thinDiagram A ⟶ base where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

/-- A thin profile, read over the elements of the worlds. -/
def lower {c : C} (R : (thinDiagram A).obj c) :
    (thinDiagram (values A)).obj (pt c) :=
  ⟨R.1.precompose (CategoryOfElements.π base), by
    intro d f
    exact R.2 _ f.1⟩

/-- The family pulled back from the worlds. -/
noncomputable def constFamily (A : C ⥤ Type u) (Y : ThinAlgebra (base (C := C)).Elements) : Family A :=
  reindex (toBase A) Y

/-- The body of a constant family given by an ordinary value map. -/
def constBody (Y : ThinAlgebra (base (C := C)).Elements) (f : values A ⟶ Y.A) :
    Body (constFamily A Y) where
  app x := ↾fun _ => f.app ⟨x.1, PUnit.unit⟩ x.2
  naturality x y k := by
    apply ConcreteCategory.hom_ext
    intro t
    let k' := CategoryOfElements.homMk (F := base (C := C)) ⟨x.1, PUnit.unit⟩ ⟨y.1, PUnit.unit⟩
      k.1 rfl
    have natural := f.naturality_apply k' x.2
    change f.app ⟨y.1, PUnit.unit⟩ (A.map k.1 x.2) = Y.A.map k' (f.app ⟨x.1, PUnit.unit⟩ x.2)
      at natural
    rw [k.property] at natural
    change f.app ⟨y.1, PUnit.unit⟩ y.2 = Y.A.map _ (f.app ⟨x.1, PUnit.unit⟩ x.2)
    rw [natural]
    exact map_congr_val Y.A _ _ rfl _

/-- The body of a substitution instance. -/
noncomputable def substBody {A' : C ⥤ Type u} (σ : A' ⟶ A) {X : Family A} (n : Body X) :
    Body (substFamily σ X) where
  app x := ↾fun _ => X.A.map
    (CategoryOfElements.homMk ⟨x.1, (thinUnit A).app x.1 (σ.app x.1 x.2)⟩
      ⟨x.1, (thinMap σ).app x.1 ((thinUnit A').app x.1 x.2)⟩ (𝟙 x.1) (by
        rw [Functor.map_id_apply]
        exact Subtype.ext (Behavior.map_pure σ x.2).symm))
    (n.app ⟨x.1, σ.app x.1 x.2⟩ PUnit.unit)
  naturality x y k := by
    apply ConcreteCategory.hom_ext
    intro t
    let k' := CategoryOfElements.homMk (F := A) ⟨x.1, σ.app x.1 x.2⟩ ⟨y.1, σ.app y.1 y.2⟩
      k.1 (by
        change A.map k.1 (σ.app x.1 x.2) = σ.app y.1 y.2
        rw [← σ.naturality_apply, k.property])
    change X.A.map _ (n.app ⟨y.1, σ.app y.1 y.2⟩ PUnit.unit) =
      X.A.map _ (X.A.map _ (n.app ⟨x.1, σ.app x.1 x.2⟩ PUnit.unit))
    rw [← section_map n k']
    refine (map_map_val X.A ((CategoryOfElements.map (thinUnit A)).map k') _
      (((CategoryOfElements.map (thinUnit A)).map k') ≫ _) rfl _).trans
      (map_map_val X.A _ _ _ ?_ _).symm
    change 𝟙 x.1 ≫ k.1 = k.1 ≫ 𝟙 y.1
    rw [Category.comp_id, Category.id_comp]

/-! ## The law template E1 to E6 -/

/-- E1: the extension at a return is the body. -/
def UnitLaw (ext : Scheme C) : Prop :=
  ∀ (A : C ⥤ Type u) (X : Family A) (n : Body X) (c : C) (a : A.obj c),
    (ext A X n).app ⟨c, (thinUnit A).app c a⟩ PUnit.unit = n.app ⟨c, a⟩ PUnit.unit

/-- E2 at one Kleisli map, family, and body: the extension after the Kleisli map is the
extension, over the pulled-back family, of its restriction to returns. -/
def AssociativeAt (ext : Scheme C) (A A' : C ⥤ Type u) (k : A' ⟶ thinDiagram A)
    (X : Family A) (n : Body X) : Prop :=
  ext A' (kleisliFamily k X)
      (Section.precompose.{u} (CategoryOfElements.map (thinUnit A'))
        (Section.precompose.{u} (CategoryOfElements.map (kleisli k)) (ext A X n))) =
    Section.precompose.{u} (CategoryOfElements.map (kleisli k)) (ext A X n)

/-- E2 at every Kleisli map, family, and body. -/
def Associative (ext : Scheme C) : Prop :=
  ∀ A A' k X n, AssociativeAt ext A A' k X n

/-- E3: on a family pulled back from the worlds, the extension is the ordinary Kleisli
extension. -/
def Agreement (ext : Scheme C) : Prop :=
  ∀ (A : C ⥤ Type u) (Y : ThinAlgebra (base (C := C)).Elements) (f : values A ⟶ Y.A)
    (c : C) (R : (thinDiagram A).obj c),
    (ext A (constFamily A Y) (constBody Y f)).app ⟨c, R⟩ PUnit.unit =
      Y.a.app (pt c) ((thinMap f).app (pt c) (lower R))

/-- E4: the extension of the generic return body is the identity. -/
def ReturnLaw (ext : Scheme C) : Prop :=
  ∀ (A : C ⥤ Type u) (c : C) (R : (thinDiagram A).obj c),
    (ext A (constFamily A ((thinMonad).free.obj (values A)))
        (constBody _ (thinUnit (values A)))).app ⟨c, R⟩ PUnit.unit = lower R

/-- E5 at one value map, family, and body: the extension commutes with substitution. -/
def StableAt (ext : Scheme C) (A A' : C ⥤ Type u) (σ : A' ⟶ A) (X : Family A) (n : Body X) :
    Prop :=
  ext A' (substFamily σ X) (substBody σ n) =
    Section.precompose.{u} (CategoryOfElements.map (thinMap σ)) (ext A X n)

/-- E5 at every value map, family, and body. World restriction is the naturality of a
`Section`, so every scheme has it (`world_restriction`). -/
def Stable (ext : Scheme C) : Prop :=
  ∀ A A' σ X n, StableAt ext A A' σ X n

/-- E6: the extension commutes with algebra maps of families. -/
def MapLaw (ext : Scheme C) : Prop :=
  ∀ (A : C ⥤ Type u) (X Y : Family A) (h : X ⟶ Y) (n : Body X),
    ext A X n ≫ h.f = ext A Y (n ≫ Functor.whiskerLeft (CategoryOfElements.map (thinUnit A)) h.f)

/-- The template E1 to E6. -/
structure Lawful (ext : Scheme C) : Prop where
  unit : UnitLaw ext
  assoc : Associative ext
  agree : Agreement ext
  ret : ReturnLaw ext
  stable : Stable ext
  maps : MapLaw ext

/-- At a return, the Kleisli map gives the thin value of the map: the restriction to returns
in E2 is the pointwise body. -/
theorem kleisli_unit {A' : C ⥤ Type u} (k : A' ⟶ thinDiagram A) (c : C) (a : A'.obj c) :
    (kleisli k).app c ((thinUnit A').app c a) = k.app c a := by
  have nat := congrArg (fun α => α.app c a) ((thinMonad (C := C)).η.naturality k)
  have lu := congrArg (fun α => α.app c (k.app c a)) ((thinMonad (C := C)).left_unit A)
  simp only [NatTrans.comp_app] at nat lu
  change (thinMult A).app c ((thinMap k).app c ((thinUnit A').app c a)) = _
  exact (congrArg _ nat.symm).trans lu

/-- The Kleisli map of a value map followed by the unit is the value transport, so E5 is E2 at
`k = σ ≫ η`, up to `reindex`. -/
theorem kleisli_of_value {A' : C ⥤ Type u} (σ : A' ⟶ A) :
    kleisli (σ ≫ thinUnit A) = thinMap σ := by
  ext c R
  have m := congrArg (fun α => α.app c R) ((thinMonad (C := C)).map_comp σ (thinUnit A))
  have lu := congrArg (fun α => α.app c ((thinMap σ).app c R)) ((thinMonad (C := C)).right_unit A)
  simp only [NatTrans.comp_app] at m lu
  change (thinMult A).app c ((thinMap (σ ≫ thinUnit A)).app c R) = _
  exact (congrArg _ m).trans lu

/-- For every scheme, E4 follows from E3 and the right unit law of the thin monad. -/
theorem returnLaw_of_agreement (ext : Scheme C) (agree : Agreement ext) : ReturnLaw ext := by
  intro A c R
  rw [agree]
  exact congrArg (fun α => α.app (pt c) (lower R))
    ((thinMonad (C := (base (C := C)).Elements)).right_unit (values A))

/-- World restriction holds for every scheme: an extension is a natural section. -/
theorem world_restriction (ext : Scheme C) (A : C ⥤ Type u) (X : Family A) (n : Body X)
    {z z' : (thinDiagram A).Elements} (g : z ⟶ z') :
    X.A.map g ((ext A X n).app z PUnit.unit) = (ext A X n).app z' PUnit.unit :=
  section_map _ g

/-! ## The candidate: the action on the evidence profile -/

/-- A thin profile with a value at an arrow restricts to the return of that value. -/
theorem restrict_eq_unit {z z' : (thinDiagram A).Elements} (g : z ⟶ z') {a : A.obj z'.1}
    (ha : a ∈ z.2.1.app g.1) : z'.2 = (thinUnit A).app z'.1 a := by
  rw [← g.property]
  apply Subtype.ext
  apply thin_current_eq_pure _ (Behavior.Sub.restrict z.2.2 g.1) a
  change a ∈ z.2.1.app (g.1 ≫ 𝟙 _)
  rwa [Category.comp_id]

/-- The arrow from a return point to an equal point. -/
def retArrow (z : (thinDiagram A).Elements) (a : A.obj z.1)
    (same : z.2 = (thinUnit A).app z.1 a) :
    (CategoryOfElements.map (thinUnit A)).obj ⟨z.1, a⟩ ⟶ z :=
  CategoryOfElements.homMk _ _ (𝟙 z.1) (by
    change (thinDiagram A).map (𝟙 z.1) ((thinUnit A).app z.1 a) = z.2
    rw [Functor.map_id_apply]
    exact same.symm)

/-- The body value at a point equal to a return. -/
def retValue {X : Family A} (n : Body X) (z : (thinDiagram A).Elements) (a : A.obj z.1)
    (same : z.2 = (thinUnit A).app z.1 a) : X.A.obj z :=
  X.A.map (retArrow z a same) (n.app ⟨z.1, a⟩ PUnit.unit)

theorem retValue_self {X : Family A} (n : Body X) (x : A.Elements)
    (same : ((CategoryOfElements.map (thinUnit A)).obj x).2 = (thinUnit A).app x.1 x.2) :
    retValue n ((CategoryOfElements.map (thinUnit A)).obj x) x.2 same = n.app x PUnit.unit := by
  unfold retValue
  refine (map_congr_val X.A _ (𝟙 _) ?_ _).trans (Functor.map_id_apply _ _ _)
  rfl

theorem retValue_map {X : Family A} (n : Body X) {z z' : (thinDiagram A).Elements}
    (g : z ⟶ z') (a : A.obj z.1) (same : z.2 = (thinUnit A).app z.1 a)
    (same' : z'.2 = (thinUnit A).app z'.1 (A.map g.1 a)) :
    X.A.map g (retValue n z a same) = retValue n z' (A.map g.1 a) same' := by
  let k := CategoryOfElements.homMk (F := A) ⟨z.1, a⟩ ⟨z'.1, A.map g.1 a⟩ g.1 rfl
  unfold retValue
  rw [← section_map n k]
  refine (map_map_val X.A _ _ (retArrow z a same ≫ g) rfl _).trans
    (map_map_val X.A ((CategoryOfElements.map (thinUnit A)).map k) _ _ ?_ _).symm
  change g.1 ≫ 𝟙 z'.1 = 𝟙 z.1 ≫ g.1
  rw [Category.comp_id, Category.id_comp]

open scoped Classical in
/-- The evidence profile: at each future arrow, the body value at the unique current value. -/
noncomputable def evidence {X : Family A} (n : Body X) (z : (thinDiagram A).Elements) :
    Behavior X.A z where
  app {z'} g := (z.2.1.app g.1).attach.image fun a => retValue n z' a.1 (restrict_eq_unit g a.2)
  transport := by
    intro z' z'' g h v member
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp member
    refine Finset.mem_image.mpr ⟨⟨A.map h.1 a.1, z.2.1.transport g.1 h.1 a.2⟩,
      Finset.mem_attach _ _, ?_⟩
    exact (retValue_map n h a.1 _ _).symm

theorem mem_evidence {X : Family A} (n : Body X) (z : (thinDiagram A).Elements)
    {z' : (thinDiagram A).Elements} (g : z ⟶ z') (v : X.A.obj z') :
    v ∈ (evidence n z).app g ↔
      ∃ a, ∃ ha : a ∈ z.2.1.app g.1, retValue n z' a (restrict_eq_unit g ha) = v := by
  classical
  change v ∈ (z.2.1.app g.1).attach.image _ ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, -, same⟩
    exact ⟨a.1, a.2, same⟩
  · rintro ⟨a, ha, same⟩
    exact ⟨⟨a, ha⟩, Finset.mem_attach _ _, same⟩

theorem evidence_thin {X : Family A} (n : Body X) (z : (thinDiagram A).Elements) :
    Thin (evidence n z) := by
  intro z' g
  apply Finset.card_le_one.mpr
  intro v hv w hw
  obtain ⟨a, ha, rfl⟩ := (mem_evidence n z g v).mp hv
  obtain ⟨b, hb, rfl⟩ := (mem_evidence n z g w).mp hw
  obtain rfl := thin_unique z.2.2 ha hb
  rfl

/-- The evidence profile restricts to the evidence profile of the target. -/
theorem evidence_restrict {X : Family A} (n : Body X) {z z' : (thinDiagram A).Elements}
    (g : z ⟶ z') : (evidence n z).restrict g = evidence n z' := by
  have values : ∀ {d : C} (f : z'.1 ⟶ d), z'.2.1.app f = z.2.1.app (g.1 ≫ f) := by
    intro d f
    exact (congrArg (fun R : (thinDiagram A).obj z'.1 => R.1.app f) g.property).symm
  apply Behavior.ext_mem
  intro z'' h v
  change v ∈ (evidence n z).app (g ≫ h) ↔ _
  rw [mem_evidence, mem_evidence]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, (values h.1).symm ▸ ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, (values h.1) ▸ ha, rfl⟩

/-- The candidate: the action of the family on the evidence profile. -/
noncomputable def extend : Scheme C := fun _ X n => {
  app z := ↾fun _ => X.a.app z ⟨evidence n z, evidence_thin n z⟩
  naturality z z' g := by
    apply ConcreteCategory.hom_ext
    intro t
    change X.a.app z' ⟨evidence n z', _⟩ = X.A.map g (X.a.app z ⟨evidence n z, _⟩)
    rw [← X.a.naturality_apply]
    exact action_congr X (evidence_restrict n g).symm }

theorem extend_app (X : Family A) (n : Body X) (z : (thinDiagram A).Elements) :
    (extend A X n).app z PUnit.unit = X.a.app z ⟨evidence n z, evidence_thin n z⟩ := rfl

/-- At the empty profile the extension is the bottom of the algebra. -/
theorem extend_empty (X : Family A) (n : Body X) (c : C) :
    (extend A X n).app ⟨c, ⟨Behavior.empty, Behavior.empty_sub⟩⟩ PUnit.unit =
      X.a.app _ ⟨Behavior.empty, Behavior.empty_sub⟩ := by
  rw [extend_app]
  apply action_congr
  apply Behavior.ext_mem
  intro z' g v
  rw [mem_evidence]
  exact ⟨fun ⟨_, ha, _⟩ => absurd ha (Finset.notMem_empty _),
    fun member => absurd member (Finset.notMem_empty _)⟩

/-! ## The laws for the candidate -/

private theorem mem_join {E : Type u} [Category.{u} E] {F : E ⥤ Type u} {x y : E}
    (R : Behavior (MinervaOrder.FutureEvidence.diagram F) x) (f : x ⟶ y) (b : F.obj y) :
    b ∈ R.join.app f ↔ ∃ r ∈ R.app f, b ∈ r.app (𝟙 y) := by
  classical
  change b ∈ (R.app f).biUnion (fun r => r.app (𝟙 y)) ↔ _
  rw [Finset.mem_biUnion]

/-- Three arrows act as any arrow with the composite underlying arrow. -/
theorem map_map_map_val {F : C ⥤ Type u} (G : F.Elements ⥤ Type u) {w x y z : F.Elements}
    (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) (k : w ⟶ z) (same : f.1 ≫ g.1 ≫ h.1 = k.1)
    (v : G.obj w) : G.map h (G.map g (G.map f v)) = G.map k v := by
  rw [map_map_val G f g (f ≫ g) rfl]
  exact map_map_val G _ _ _ ((Category.assoc _ _ _).trans same) v

theorem extend_unit : UnitLaw (C := C) extend := by
  intro A X n c a
  rw [extend_app, ← action_pure X _ (n.app ⟨c, a⟩ PUnit.unit)]
  apply action_congr
  apply Behavior.ext_mem
  intro z' g v
  rw [mem_evidence]
  change _ ↔ v ∈ ({X.A.map g (n.app ⟨c, a⟩ PUnit.unit)} : Finset _)
  rw [Finset.mem_singleton]
  have key : ∀ same, X.A.map g (n.app ⟨c, a⟩ PUnit.unit) = retValue n z' (A.map g.1 a) same :=
    fun same => (congrArg (X.A.map g) (retValue_self n ⟨c, a⟩ rfl)).symm.trans
      (retValue_map n g a rfl same)
  constructor
  · rintro ⟨b, hb, rfl⟩
    change b ∈ ({A.map g.1 a} : Finset _) at hb
    obtain rfl := Finset.mem_singleton.mp hb
    exact (key _).symm
  · rintro rfl
    exact ⟨A.map g.1 a, Finset.mem_singleton_self _, (key _).symm⟩

theorem extend_maps : MapLaw (C := C) extend := by
  intro A X Y h n
  ext z t
  change h.f.app z (X.a.app z _) = Y.a.app z _
  rw [hom_action]
  apply action_congr
  apply Behavior.ext_mem
  intro z' g v
  change v ∈ ((evidence n z).map h.f).app g ↔ v ∈ (evidence _ z).app g
  rw [CurrentGenerated.mem_map_iff, mem_evidence]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_evidence n z g w).mp hw
    exact ⟨a, ha, (h.f.naturality_apply _ _).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, (mem_evidence n z g _).mpr ⟨a, ha, rfl⟩, h.f.naturality_apply _ _⟩

section Associativity

variable {A' : C ⥤ Type u} (k : A' ⟶ thinDiagram A) {X : Family A} (n : Body X)

open scoped Classical in
/-- The inner profile of the associativity proof: the evidence profile of the target at
every arrow where the outer profile has a value. -/
noncomputable def inner (z : (thinDiagram A').Elements) :
    Behavior (thinDiagram X.A) ((CategoryOfElements.map (kleisli k)).obj z) where
  app {y} g := if (z.2.1.app g.1).Nonempty then
    ({⟨evidence n y, evidence_thin n y⟩} : Finset ((thinDiagram X.A).obj y)) else ∅
  transport := by
    intro y y' g h w member
    by_cases inside : (z.2.1.app g.1).Nonempty
    · rw [if_pos inside, Finset.mem_singleton] at member
      obtain ⟨a, ha⟩ := inside
      have next : (z.2.1.app (g ≫ h).1).Nonempty := ⟨_, z.2.1.transport g.1 h.1 ha⟩
      rw [if_pos next, Finset.mem_singleton, member]
      exact Subtype.ext (evidence_restrict n h)
    · rw [if_neg inside] at member
      exact absurd member (Finset.notMem_empty _)

theorem mem_inner (z : (thinDiagram A').Elements) {y : (thinDiagram A).Elements}
    (g : (CategoryOfElements.map (kleisli k)).obj z ⟶ y) (w : (thinDiagram X.A).obj y) :
    w ∈ (inner k n z).app g ↔
      (z.2.1.app g.1).Nonempty ∧ w = ⟨evidence n y, evidence_thin n y⟩ := by
  classical
  change w ∈ (if (z.2.1.app g.1).Nonempty then
    ({⟨evidence n y, evidence_thin n y⟩} : Finset ((thinDiagram X.A).obj y)) else ∅) ↔ _
  by_cases inside : (z.2.1.app g.1).Nonempty
  · rw [if_pos inside, Finset.mem_singleton]
    exact ⟨fun same => ⟨inside, same⟩, fun h => h.2⟩
  · rw [if_neg inside]
    exact ⟨fun member => absurd member (Finset.notMem_empty _), fun h => absurd h.1 inside⟩

theorem inner_thin (z : (thinDiagram A').Elements) : Thin (inner k n z) := by
  intro y g
  apply Finset.card_le_one.mpr
  intro v hv w hw
  rw [((mem_inner k n z g v).mp hv).2, ((mem_inner k n z g w).mp hw).2]

end Associativity

theorem extend_assoc : Associative (C := C) extend := by
  intro A A' k X n
  ext z t
  let κz := (CategoryOfElements.map (kleisli k)).obj z
  let Z : (thinDiagram (thinDiagram X.A)).obj κz := ⟨inner k n z, inner_thin k n z⟩
  let m : Body (kleisliFamily k X) := Section.precompose.{u} (CategoryOfElements.map (thinUnit A'))
    (Section.precompose.{u} (CategoryOfElements.map (kleisli k)) (extend A X n))
  change X.a.app κz ⟨(evidence m z).extendContext (kleisli k), _⟩ = X.a.app κz ⟨evidence n κz, _⟩
  have left : (evidence m z).extendContext (kleisli k) = Z.1.map (X.a : thinDiagram X.A ⟶ X.A) := by
    apply Behavior.ext_mem
    intro y g v
    rw [mem_extendContext, CurrentGenerated.mem_map_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a', ha', rfl⟩ := (mem_evidence m z _ w).mp hw
      refine ⟨⟨evidence n y, evidence_thin n y⟩, (mem_inner k n z g _).mpr ⟨⟨a', ha'⟩, rfl⟩, ?_⟩
      change X.a.app y _ = X.A.map _ (X.A.map _ ((extend A X n).app _ PUnit.unit))
      rw [section_map, section_map]
      rfl
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨⟨a', ha'⟩, rfl⟩ := (mem_inner k n z g w).mp hw
      refine ⟨_, (mem_evidence m z _ _).mpr ⟨a', ha', rfl⟩, ?_⟩
      change X.A.map _ (X.A.map _ ((extend A X n).app _ PUnit.unit)) = X.a.app y _
      rw [section_map, section_map]
      rfl
  have right : (Z.1.map (incl X.A)).join = evidence n κz := by
    apply Behavior.ext_mem
    intro y g v
    rw [mem_join, mem_evidence]
    have current : y.2.1.app (𝟙 y.1) = κz.2.1.app g.1 := by
      have same := congrArg (fun R : (thinDiagram A).obj y.1 => R.1.app (𝟙 y.1)) g.property
      change κz.2.1.app (g.1 ≫ 𝟙 y.1) = y.2.1.app (𝟙 y.1) at same
      rw [Category.comp_id] at same
      exact same.symm
    constructor
    · rintro ⟨r, hr, hv⟩
      obtain ⟨w, hw, rfl⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp hr
      obtain ⟨-, rfl⟩ := (mem_inner k n z g w).mp hw
      obtain ⟨a, ha, rfl⟩ := (mem_evidence n y (𝟙 y) v).mp hv
      exact ⟨a, current ▸ ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have nonempty : (z.2.1.app g.1).Nonempty := by
        obtain ⟨r, hr, -⟩ := (mem_join ((z.2.1.map k).map (incl A)) g.1 a).mp ha
        obtain ⟨s, hs, -⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp hr
        obtain ⟨a', ha', -⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp hs
        exact ⟨a', ha'⟩
      refine ⟨evidence n y, (CurrentGenerated.mem_map_iff _ _ _ _).mpr
        ⟨_, (mem_inner k n z g _).mpr ⟨nonempty, rfl⟩, rfl⟩, ?_⟩
      exact (mem_evidence n y (𝟙 y) _).mpr ⟨a, current.symm ▸ ha, rfl⟩
  exact (action_congr X left).trans ((action_join X κz Z).symm.trans (action_congr X right))

/-- A constant body is transported by an arrow over the identity world arrow. -/
theorem const_value (Y : ThinAlgebra (base (C := C)).Elements) (f : values A ⟶ Y.A)
    {y : (base (C := C)).Elements} (t : pt y.1 ⟶ y) (ht : t.1 = 𝟙 y.1) (a : A.obj y.1) :
    Y.A.map t (f.app (pt y.1) a) = f.app y a := by
  have natural := f.naturality_apply t a
  have fixed : (values A).map t a = a := by
    change A.map t.1 a = a
    rw [ht]
    exact Functor.map_id_apply A y.1 a
  rw [← natural, fixed]

theorem extend_agree : Agreement (C := C) extend := by
  intro A Y f c R
  change Y.a.app ((CategoryOfElements.map (toBase A)).obj ⟨c, R⟩)
      ⟨(evidence (constBody Y f) ⟨c, R⟩).extendContext (toBase A), _⟩ =
    Y.a.app ((CategoryOfElements.map (toBase A)).obj ⟨c, R⟩)
      ⟨(R.1.precompose (CategoryOfElements.π base)).map f, _⟩
  apply action_congr
  apply Behavior.ext_mem
  intro y g v
  rw [mem_extendContext, CurrentGenerated.mem_map_iff]
  have key : ∀ (a : A.obj y.1) (ha : a ∈ R.1.app g.1),
      Y.A.map (ContextLift.endpointIso (toBase A) g).hom
      (retValue (constBody Y f) (ContextLift.target (toBase A) g) a
        (restrict_eq_unit (ContextLift.arrow (toBase A) g) ha)) = f.app y a := by
    intro a ha
    refine (map_map_val Y.A _ _ (CategoryOfElements.homMk (pt y.1) y (𝟙 y.1) rfl) ?_ _).trans
      (const_value Y f _ rfl a)
    change 𝟙 y.1 ≫ 𝟙 y.1 = 𝟙 y.1
    exact Category.comp_id _
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_evidence (constBody Y f) _ _ w).mp hw
    exact ⟨a, ha, (key a ha).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, (mem_evidence (constBody Y f) _ _ _).mpr ⟨a, ha, rfl⟩, key a ha⟩

theorem extend_ret : ReturnLaw (C := C) extend :=
  returnLaw_of_agreement _ extend_agree

theorem extend_stable : Stable (C := C) extend := by
  intro A A' σ X n
  ext z t
  change X.a.app _ ⟨(evidence (substBody σ n) z).extendContext (thinMap σ), _⟩ =
    X.a.app _ ⟨evidence n ((CategoryOfElements.map (thinMap σ)).obj z), _⟩
  apply action_congr
  apply Behavior.ext_mem
  intro y g v
  rw [mem_extendContext, mem_evidence]
  have key : ∀ (a' : A'.obj y.1) (ha' : a' ∈ z.2.1.app g.1) same,
      X.A.map (ContextLift.endpointIso (thinMap σ) g).hom
        (retValue (substBody σ n) (ContextLift.target (thinMap σ) g) a'
          (restrict_eq_unit (ContextLift.arrow (thinMap σ) g) ha')) =
      retValue n y (σ.app y.1 a') same := by
    intro a' ha' same
    refine map_map_map_val X.A _ _ _ _ ?_ _
    change 𝟙 y.1 ≫ 𝟙 y.1 ≫ 𝟙 y.1 = 𝟙 y.1
    rw [Category.comp_id, Category.comp_id]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a', ha', rfl⟩ := (mem_evidence (substBody σ n) z _ w).mp hw
    exact ⟨σ.app y.1 a', (CurrentGenerated.mem_map_iff σ z.2.1 g.1 _).mpr ⟨a', ha', rfl⟩,
      (key a' ha' _).symm⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨a', ha', rfl⟩ := (CurrentGenerated.mem_map_iff σ z.2.1 g.1 a).mp ha
    exact ⟨_, (mem_evidence (substBody σ n) z _ _).mpr ⟨a', ha', rfl⟩, key a' ha' _⟩

/-- THEOREM: `extend` satisfies our reading A2 of the template E1 to E6. -/
theorem extend_lawful : Lawful (C := C) extend :=
  ⟨extend_unit, extend_assoc, extend_agree, extend_ret, extend_stable, extend_maps⟩

/-! ## The obstruction instance on thin profiles -/

/-- The exact-return family over thin profiles. -/
def Ret (A : C ⥤ Type u) : (thinDiagram A).Elements ⥤ Type u where
  obj z := {a : A.obj z.1 // z.2 = (thinUnit A).app z.1 a}
  map {z z'} g := ↾fun w => ⟨A.map g.1 w.1, g.property.symm.trans
    ((congrArg ((thinDiagram A).map g.1) w.2).trans ((thinUnit A).naturality_apply g.1 w.1).symm)⟩
  map_id z := by
    apply ConcreteCategory.hom_ext
    intro w
    exact Subtype.ext (Functor.map_id_apply A _ w.1)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro w
    exact Subtype.ext (Functor.map_comp_apply A f.1 g.1 w.1)

/-- The witness body: return each value with its return witness. -/
def witnessBody (A : C ⥤ Type u) : Body ((thinMonad).free.obj (Ret A)) where
  app x := ↾fun _ => (thinUnit (Ret A)).app _
    (⟨x.2, rfl⟩ : (Ret A).obj ((CategoryOfElements.map (thinUnit A)).obj x))
  naturality x y k := by
    apply ConcreteCategory.hom_ext
    intro t
    change (thinUnit (Ret A)).app _
        (⟨y.2, rfl⟩ : (Ret A).obj ((CategoryOfElements.map (thinUnit A)).obj y)) =
      (thinDiagram (Ret A)).map _ ((thinUnit (Ret A)).app _
        (⟨x.2, rfl⟩ : (Ret A).obj ((CategoryOfElements.map (thinUnit A)).obj x)))
    rw [← NatTrans.naturality_apply]
    exact congrArg _ (Subtype.ext k.property.symm)

open scoped Classical in
/-- The current witnesses of the extended witness body are the current values. -/
theorem witness_current (z : (thinDiagram A).Elements) :
    (((extend A _ (witnessBody A)).app z PUnit.unit).1.app (𝟙 z)).image Subtype.val =
      z.2.1.app (𝟙 z.1) := by
  classical
  have value : ∀ b same, (retValue (witnessBody A) z b same).1.app (𝟙 z) = {⟨b, same⟩} := by
    intro b same
    change ((Behavior.pure (B := Ret A) (c := (CategoryOfElements.map (thinUnit A)).obj ⟨z.1, b⟩)
      ⟨b, rfl⟩).restrict (retArrow z b same)).app (𝟙 z) = _
    rw [Behavior.restrict_pure, Behavior.pure_current]
    congr 1
    apply Subtype.ext
    exact Functor.map_id_apply A z.1 b
  ext a
  rw [Finset.mem_image]
  change (∃ w ∈ ((evidence (witnessBody A) z).map (incl _)).join.app (𝟙 z), w.1 = a) ↔ _
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨r, hr, hw⟩ := (mem_join _ _ _).mp hw
    obtain ⟨s, hs, rfl⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp hr
    obtain ⟨b, hb, rfl⟩ := (mem_evidence (witnessBody A) z _ s).mp hs
    change w ∈ (retValue (witnessBody A) z b _).1.app (𝟙 z) at hw
    rw [value, Finset.mem_singleton] at hw
    rw [hw]
    exact hb
  · intro ha
    refine ⟨⟨a, restrict_eq_unit (𝟙 z) ha⟩, (mem_join _ _ _).mpr ⟨_,
      (CurrentGenerated.mem_map_iff _ _ _ _).mpr
        ⟨_, (mem_evidence (witnessBody A) z _ _).mpr ⟨a, ha, rfl⟩, rfl⟩,
      ?_⟩, rfl⟩
    change _ ∈ (retValue (witnessBody A) z a _).1.app (𝟙 z)
    rw [value]
    exact Finset.mem_singleton_self _

open scoped Classical in
/-- The witness-erasure instance of associativity holds for `extend` on thin profiles:
discarding the witnesses of the extension gives the ordinary bind of the constant unit body.
This is a direct computation for `extend`, not a consequence of `Lawful`. Its analogue
for all profiles fails at the Boolean pair (`UnrestrictedAssociativity.parenthesizations_differ`). -/
theorem witness_erasure (z : (thinDiagram A).Elements) :
    (((extend A _ (witnessBody A)).app z PUnit.unit).1.app (𝟙 z)).image
        (fun _ => (PUnit.unit : PUnit.{u + 1})) =
      (z.2.1.app (𝟙 z.1)).image (fun _ => PUnit.unit) := by
  classical
  rw [← witness_current z, Finset.image_image]
  rfl

/-! ## One world -/

/-- At one world, each thin profile is empty or a return, as in the maybe monad. -/
theorem one_world_cases (A : Discrete PUnit.{u + 1} ⥤ Type u) {c : Discrete PUnit.{u + 1}}
    (R : (thinDiagram A).obj c) : R.1 = Behavior.empty ∨ ∃ a, R.1 = Behavior.pure a := by
  by_cases h : (R.1.app (𝟙 c)).Nonempty
  · obtain ⟨a, ha⟩ := h
    exact Or.inr ⟨a, thin_current_eq_pure R.1 R.2 a ha⟩
  · left
    apply Behavior.ext
    intro d f
    obtain rfl : d = c := by
      rcases d with ⟨⟨⟩⟩
      rcases c with ⟨⟨⟩⟩
      rfl
    obtain rfl : f = 𝟙 d := Subsingleton.elim _ _
    exact Finset.not_nonempty_iff_eq_empty.mp h

/-- The laws at one world: the corollary of `extend_lawful`. -/
theorem one_world_lawful : Lawful (C := Discrete PUnit.{u + 1}) extend := extend_lawful

end Minerva.Experiments.FutureEvidence.ThinExtension

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.ThinAlgebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.ThinAlgebra

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.action_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.action_pure

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.action_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.action_join

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.hom_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.hom_action

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.action_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.action_congr

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.map_congr_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.map_congr_val

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.map_map_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.map_map_val

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.section_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.section_map

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.mem_extendContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.mem_extendContext

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.thin_extendContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.thin_extendContext

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.thinContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.thinContext

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.reindex

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.reindex_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.reindex_action

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.Family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.Family

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.ofFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.ofFull

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.Body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.Body

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.Scheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.Scheme

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.kleisli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.kleisli

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.kleisliFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.kleisliFamily

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.substFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.substFamily

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.base

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.values

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.pt

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.toBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.toBase

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.lower

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.constFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.constFamily

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.constBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.constBody

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.substBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.substBody

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.UnitLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.UnitLaw

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.AssociativeAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.AssociativeAt

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.Associative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.Associative

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.Agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.Agreement

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.ReturnLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.ReturnLaw

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.StableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.StableAt

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.Stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.Stable

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.MapLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.MapLaw

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.Lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.Lawful

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.world_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.world_restriction

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.restrict_eq_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.restrict_eq_unit

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.retArrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.retArrow

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.retValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.retValue

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.retValue_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.retValue_self

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.retValue_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.retValue_map

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.evidence

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.mem_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.mem_evidence

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.evidence_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.evidence_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.evidence_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.evidence_restrict

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.extend

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.extend_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.extend_app

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.extend_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.extend_empty

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.map_map_map_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.map_map_map_val

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.extend_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.extend_unit

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.extend_maps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.extend_maps

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.inner

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.mem_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.mem_inner

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.inner_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.inner_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.extend_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.extend_assoc

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.const_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.const_value

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.extend_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.extend_agree

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.extend_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.extend_ret

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.extend_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.extend_stable

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.extend_lawful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.extend_lawful

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.Ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.Ret

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.witnessBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.witnessBody

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.witness_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.witness_current

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.witness_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.witness_erasure

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.one_world_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.one_world_cases

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.one_world_lawful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.one_world_lawful

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.kleisli_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.kleisli_unit

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.kleisli_of_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.kleisli_of_value

/-- info: 'Minerva.Experiments.FutureEvidence.ThinExtension.returnLaw_of_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinExtension.returnLaw_of_agreement

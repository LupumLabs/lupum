import Minerva.Affect.OwnedOnce
import MinervaOrder.FunctorToTypesSigma

/-!
# Canonical Beck-Chevalley for dependent one-shot suspensions

This module adds pure substitution and the dependent form to `OwnedOnce`. A pure substitution is
a natural map `σ : Δ ⟶ Γ`; it acts on owned families by `reindexOwned`, footprint by footprint.
A dependent input family is `S : Γ.Elements ⥤ Type u`, with display
`totalProjection S : totalFunctor S ⟶ Γ`. `pull S` reindexes along the display and `sigmaP S` is
the dependent sum `FunctorToTypesSigma.sigma`, footprint by footprint.

Results.
* `bc_sigmaP`: reindexing commutes with `sigmaP` along the canonical extension
  `extensionMap σ S`, by `rfl` (`FunctorToTypesSigma.sigma_reindex`). The identity and composite
  comparisons agree (`bc_sigmaP_id`, `bc_sigmaP_comp`, from `extensionMap_comp`).
* `frobenius`: `Σp (p*E ⊗ X) ≅ E ⊗ Σp X`.
* `OnceDep R S Q M N` is `U₁((Π_p (Q ⊸ M)) & C)` with `C = N`. `up6Dep`: owned maps into it are
  pairs of a command over the extended context, with input `p*E ⊗ (Q ⊗ M)` and answers
  `p*R`, and a command `Cmd R E N`. Discard stays outside the dependent product. When every
  fibre of `S` is empty, only the discard part remains (`onceDep_empty`).
* `ihom_reindex`: reindexing commutes with the internal hom over future arrows. The components
  transport by `CategoryOfElements.homMk` on `𝟙 d`, from `σ.naturality_apply`; no `eqToHom`
  occurs.
* `bcOnce`: an isomorphism `σ* OnceDep[S] ≅ OnceDep[σ*S]` for every pure substitution `σ`.
  No injectivity premise occurs. Under `up6Dep` it sends the force and discard parts of a map
  to their reindexings (`bcOnce_force`, `bcOnce_discard`), so it is the canonical
  Beck-Chevalley comparison. `control_bcOnce` is the control: one world, `Γ` one point, `Δ`
  two points, `σ` constant and not injective.

Scope. The dependent product here is `Πᶜ = (Σp)^op` of the command layer, so this Beck-Chevalley
is Σ-Beck-Chevalley in presheaf slices. Nothing here concerns the right Kan product of dCBPV±.
The monad of `F₁ ⊣ U₁` is not the profile monad `L`. The model does not enforce linearity.

Placement. This leaf belongs to the `Minerva.Affect` subject. It imports `OwnedOnce` and
`MinervaOrder.FunctorToTypesSigma`, and builds through the Affect library glob, outside the
public `Minerva.Affect` aggregate.
-/

namespace Minerva.Affect.OwnedOnce

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence FunctorToTypesSigma

universe u

variable {L : Type u} [DecidableEq L]
variable {C : Type u} [Category.{u} C] {Γ Δ : C ⥤ Type u}

/-- Reindexing of owned families along a pure substitution. -/
def reindexOwned (σ : Δ ⟶ Γ) (E : Owned Γ L) : Owned Δ L := fun H => reindex σ (E H)

/-- Reindexing of owned maps along a pure substitution. -/
def reindexHom (σ : Δ ⟶ Γ) {E F : Owned Γ L} (t : E ⟶ F) :
    reindexOwned σ E ⟶ reindexOwned σ F :=
  fun H => Functor.whiskerLeft (CategoryOfElements.map σ) (t H)

/-- Pullback along the display of a dependent family. -/
abbrev pull (S : Γ.Elements ⥤ Type u) (E : Owned Γ L) : Owned (totalFunctor S) L :=
  reindexOwned (totalProjection S) E

/-- The dependent sum along the display, footprint by footprint. -/
def sigmaP (S : Γ.Elements ⥤ Type u) (X : Owned (totalFunctor S) L) : Owned Γ L :=
  fun H => sigma S (X H)

omit [DecidableEq L] in
/-- Σ-Beck-Chevalley: reindexing commutes with the dependent sum, definitionally. -/
theorem bc_sigmaP (σ : Δ ⟶ Γ) (S : Γ.Elements ⥤ Type u) (X : Owned (totalFunctor S) L) :
    reindexOwned σ (sigmaP S X) =
      sigmaP (reindex σ S) (reindexOwned (extensionMap σ S) X) := rfl

omit [DecidableEq L] in
/-- The comparison for the identity substitution is the identity. -/
theorem bc_sigmaP_id (S : Γ.Elements ⥤ Type u) (X : Owned (totalFunctor S) L) :
    sigmaP (reindex (𝟙 Γ) S) (reindexOwned (extensionMap (𝟙 Γ) S) X) = sigmaP S X := rfl

omit [DecidableEq L] in
/-- The comparison for a composite is the composite of the comparisons. -/
theorem bc_sigmaP_comp {Θ : C ⥤ Type u} (ρ : Θ ⟶ Δ) (σ : Δ ⟶ Γ)
    (S : Γ.Elements ⥤ Type u) (X : Owned (totalFunctor S) L) :
    sigmaP (reindex (ρ ≫ σ) S) (reindexOwned (extensionMap (ρ ≫ σ) S) X) =
      sigmaP (reindex ρ (reindex σ S))
        (reindexOwned (extensionMap ρ (reindex σ S)) (reindexOwned (extensionMap σ S) X)) := by
  rw [extensionMap_comp]
  rfl

/-- Frobenius reciprocity: `Σp (p*E ⊗ X) ≅ E ⊗ Σp X`. -/
def frobenius (S : Γ.Elements ⥤ Type u) (E : Owned Γ L) (X : Owned (totalFunctor S) L) :
    sigmaP S (tensor (pull S E) X) ≅ tensor E (sigmaP S X) :=
  Pi.isoMk fun H => NatIso.ofComponents (fun _ => Equiv.toIso {
    toFun := fun p => ⟨p.2.1, p.2.2.1, ⟨p.1, p.2.2.2⟩⟩
    invFun := fun p => ⟨p.2.2.1, p.1, p.2.1, p.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }) (by
      intro x y k
      ext p
      rfl)

/-- Commands against a dependent sum are commands over the extended context. -/
def sigmaCmd (R E : Owned Γ L) (S : Γ.Elements ⥤ Type u) (T : Owned (totalFunctor S) L) :
    Cmd R E (sigmaP S T) ≃ (tensor (pull S E) T ⟶ pull S R) :=
  ((frobenius S E T).symm.homCongr (Iso.refl R)).trans
    (Equiv.piCongrRight fun H => homEquiv S (tensor (pull S E) T H) (R H))

/-- The dependent one-shot suspension `U₁((Π_p (Q ⊸ M)) & C)`, with `C = N`. -/
abbrev OnceDep (R : Owned Γ L) (S : Γ.Elements ⥤ Type u) (Q M : Owned (totalFunctor S) L)
    (N : Owned Γ L) : Owned Γ L :=
  Once R (sigmaP S (tensor Q M)) N

/-- The dependent representing property: owned maps into `OnceDep` are a command over the
extended context and a discard command over `Γ`. -/
def up6Dep (R E : Owned Γ L) (S : Γ.Elements ⥤ Type u) (Q M : Owned (totalFunctor S) L)
    (N : Owned Γ L) :
    (E ⟶ OnceDep R S Q M N) ≃ (tensor (pull S E) (tensor Q M) ⟶ pull S R) × Cmd R E N :=
  (up6 R E (sigmaP S (tensor Q M)) N).trans
    (Equiv.prodCongr (sigmaCmd R E S (tensor Q M)) (Equiv.refl _))

/-- Owned maps out of a family on an empty extended context are unique. -/
@[reducible] def emptyUnique {S : Γ.Elements ⥤ Type u} (hS : ∀ x, IsEmpty (S.obj x))
    (F G : Owned (totalFunctor S) L) : Unique (F ⟶ G) where
  default := fun _ => {
    app := fun x => ((hS ⟨x.1, x.2.1⟩).false x.2.2).elim
    naturality := fun x => ((hS ⟨x.1, x.2.1⟩).false x.2.2).elim }
  uniq := fun _ => by
    funext H
    ext x
    exact ((hS ⟨x.1, x.2.1⟩).false x.2.2).elim

/-- With every fibre of `S` empty, only the discard command remains. -/
def onceDep_empty (R E : Owned Γ L) {S : Γ.Elements ⥤ Type u} (hS : ∀ x, IsEmpty (S.obj x))
    (Q M : Owned (totalFunctor S) L) (N : Owned Γ L) :
    (E ⟶ OnceDep R S Q M N) ≃ Cmd R E N :=
  letI := emptyUnique hS (tensor (pull S E) (tensor Q M)) (pull S R)
  (up6Dep R E S Q M N).trans (Equiv.uniqueProd _ _)

/-- The context value at the end of `f` commutes with the substitution. -/
theorem subst_reach (σ : Δ ⟶ Γ) (x : Δ.Elements) {d : C} (f : x.1 ⟶ d) :
    σ.app d (Δ.map f x.2) = Γ.map f (σ.app x.1 x.2) :=
  σ.naturality_apply f x.2

/-- `HomAt.run_congr` with two maps on each side. -/
theorem HomAt.run_congr₂ {E : C ⥤ Type u} {M R : Owned E L} {H : Finset L}
    {x : E.Elements} (φ : HomAt M R H x) {d : C} (f g : x.1 ⟶ d) (h : f = g)
    {K : Finset L} (hK : Disjoint H K) {a a' a'' b b' b'' : E.Elements}
    (w₁ : E.elementsMk d (E.map f x.2) ⟶ a') (w₂ : a' ⟶ a)
    (w₁' : E.elementsMk d (E.map g x.2) ⟶ a'') (w₂' : a'' ⟶ a)
    (hw : w₁.val ≫ w₂.val = w₁'.val ≫ w₂'.val)
    (v₁ : b ⟶ b') (v₂ : b' ⟶ E.elementsMk d (E.map f x.2))
    (v₁' : b ⟶ b'') (v₂' : b'' ⟶ E.elementsMk d (E.map g x.2))
    (hv : v₁.val ≫ v₂.val = v₁'.val ≫ v₂'.val) (p : (M K).obj b) :
    (R (H ∪ K)).map w₂ ((R (H ∪ K)).map w₁ (φ.run f K hK ((M K).map v₂ ((M K).map v₁ p)))) =
      (R (H ∪ K)).map w₂' ((R (H ∪ K)).map w₁'
        (φ.run g K hK ((M K).map v₂' ((M K).map v₁' p)))) := by
  subst h
  rw [map_map_val (M K) v₁ v₂ v₁' v₂' hv, map_map_val (R (H ∪ K)) w₁ w₂ w₁' w₂' hw]

/-- `HomAt.run_congr` with two maps on the left side and one on the right. -/
theorem HomAt.run_congr₂₁ {E : C ⥤ Type u} {M R : Owned E L} {H : Finset L}
    {x : E.Elements} (φ : HomAt M R H x) {d : C} (f g : x.1 ⟶ d) (h : f = g)
    {K : Finset L} (hK : Disjoint H K) {a a' b b' : E.Elements}
    (w₁ : E.elementsMk d (E.map f x.2) ⟶ a') (w₂ : a' ⟶ a)
    (w' : E.elementsMk d (E.map g x.2) ⟶ a) (hw : w₁.val ≫ w₂.val = w'.val)
    (v₁ : b ⟶ b') (v₂ : b' ⟶ E.elementsMk d (E.map f x.2))
    (v' : b ⟶ E.elementsMk d (E.map g x.2)) (hv : v₁.val ≫ v₂.val = v'.val)
    (p : (M K).obj b) :
    (R (H ∪ K)).map w₂ ((R (H ∪ K)).map w₁ (φ.run f K hK ((M K).map v₂ ((M K).map v₁ p)))) =
      (R (H ∪ K)).map w' (φ.run g K hK ((M K).map v' p)) := by
  subst h
  rw [map_map_eq (M K) v₁ v₂ v' hv, map_map_eq (R (H ∪ K)) w₁ w₂ w' hw]

/-- An element of the internal hom at `σ x` as an element over `Δ`. -/
def HomAt.pullback (σ : Δ ⟶ Γ) {M R : Owned Γ L} {H : Finset L} {x : Δ.Elements}
    (φ : HomAt M R H ((CategoryOfElements.map σ).obj x)) :
    HomAt (reindexOwned σ M) (reindexOwned σ R) H x where
  run f K hK m := (R (H ∪ K)).map (transport (subst_reach σ x f).symm)
    (φ.run f K hK ((M K).map (transport (subst_reach σ x f)) m))
  natural f g u hu K hK m := by
    change (R (H ∪ K)).map ((CategoryOfElements.map σ).map u)
        ((R (H ∪ K)).map _ (φ.run f K hK ((M K).map _ m))) =
      (R (H ∪ K)).map _ (φ.run g K hK ((M K).map _
        ((M K).map ((CategoryOfElements.map σ).map u) m)))
    simp only [← Functor.map_comp_apply]
    refine φ.run_along f g u.val hu hK _ _ ?_ _ _ ?_ m
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- An element of the internal hom over `Δ` as an element at `σ x`. -/
def HomAt.pushforward (σ : Δ ⟶ Γ) {M R : Owned Γ L} {H : Finset L} {x : Δ.Elements}
    (ψ : HomAt (reindexOwned σ M) (reindexOwned σ R) H x) :
    HomAt M R H ((CategoryOfElements.map σ).obj x) where
  run f K hK m := (R (H ∪ K)).map (transport (subst_reach σ x f))
    (ψ.run f K hK ((M K).map (transport (subst_reach σ x f).symm) m))
  natural f g u hu K hK m := by
    let u' : Δ.elementsMk _ (Δ.map f x.2) ⟶ Δ.elementsMk _ (Δ.map g x.2) :=
      CategoryOfElements.homMk _ _ u.val (by
        change Δ.map u.val (Δ.map f x.2) = Δ.map g x.2
        rw [← Functor.map_comp_apply, hu])
    refine (map_map_val (R (H ∪ K)) (transport (subst_reach σ x f)) u
      ((CategoryOfElements.map σ).map u') (transport (subst_reach σ x g)) ?_ _).trans
      (congrArg (fun z => (R (H ∪ K)).map (transport (subst_reach σ x g)) z)
        ((ψ.natural f g u' hu K hK _).trans (congrArg (ψ.run g K hK)
          (map_map_val (M K) (transport (subst_reach σ x f).symm)
            ((CategoryOfElements.map σ).map u') u (transport (subst_reach σ x g).symm) ?_ m))))
    all_goals (simp [transport, u']; try exact (Category.comp_id _).symm)

/-- Pulling back commutes with restriction along arrows of `∫Δ`. -/
theorem HomAt.pullback_restrict (σ : Δ ⟶ Γ) {M R : Owned Γ L} {H : Finset L}
    {x y : Δ.Elements} (k : x ⟶ y) (φ : HomAt M R H ((CategoryOfElements.map σ).obj x)) :
    HomAt.pullback σ (φ.restrict ((CategoryOfElements.map σ).map k)) =
      (HomAt.pullback σ φ).restrict k := by
  ext d f K hK m
  simp only [HomAt.pullback, HomAt.restrict, reindexOwned, reindex, Functor.comp_map]
  refine φ.run_congr₂ _ _ rfl hK _ _ _ _ ?_ _ _ _ _ ?_ m
  all_goals (simp [transport]; try exact (Category.comp_id _).symm)

/-- Closed reindexing of the internal hom, footprint by footprint. -/
def ihomReindexAt (σ : Δ ⟶ Γ) (M R : Owned Γ L) (H : Finset L) :
    reindexOwned σ (ihom M R) H ≅ ihom (reindexOwned σ M) (reindexOwned σ R) H :=
  NatIso.ofComponents (fun x => Equiv.toIso {
    toFun := fun φ => HomAt.pullback σ φ
    invFun := fun ψ => HomAt.pushforward σ ψ
    left_inv := fun φ => by
      refine HomAt.ext (fun f K hK m => ?_)
      refine (map_map_id (R (H ∪ K)) _ _ ?_ _).trans
        (congrArg (φ.run f K hK) (map_map_id (M K) _ _ ?_ m))
      all_goals (simp [transport]; try exact Category.comp_id _)
    right_inv := fun ψ => by
      refine HomAt.ext (fun f K hK m => ?_)
      refine (map_map_id (R (H ∪ K)) _ _ ?_ _).trans
        (congrArg (ψ.run f K hK) (map_map_id (M K) _ _ ?_ m))
      all_goals (simp [transport]; try exact Category.comp_id _) }) (by
    intro x y k
    ext φ
    apply HomAt.ext
    intro d f K hK m
    exact congrArg (fun ψ : HomAt (reindexOwned σ M) (reindexOwned σ R) H y => ψ.run f K hK m)
      (HomAt.pullback_restrict σ k φ))

/-- Closed reindexing of the internal hom over future arrows. The components transport by
`CategoryOfElements.homMk` on identities. -/
def ihom_reindex (σ : Δ ⟶ Γ) (M R : Owned Γ L) :
    reindexOwned σ (ihom M R) ≅ ihom (reindexOwned σ M) (reindexOwned σ R) :=
  Pi.isoMk (ihomReindexAt σ M R)

/-- Canonical Beck-Chevalley for the dependent one-shot suspension: the comparison is an
isomorphism for every pure substitution `σ`, injective or not. -/
def bcOnce (σ : Δ ⟶ Γ) (R : Owned Γ L) (S : Γ.Elements ⥤ Type u)
    (Q M : Owned (totalFunctor S) L) (N : Owned Γ L) :
    reindexOwned σ (OnceDep R S Q M N) ≅
      OnceDep (reindexOwned σ R) (reindex σ S) (reindexOwned (extensionMap σ S) Q)
        (reindexOwned (extensionMap σ S) M) (reindexOwned σ N) :=
  ihom_reindex σ (sum (sigmaP S (tensor Q M)) N) R

/-- Uncurrying commutes with reindexing through `ihom_reindex`. -/
theorem uncurry_reindex (σ : Δ ⟶ Γ) (R E A : Owned Γ L) (g : E ⟶ ihom A R) :
    uncurry (reindexOwned σ R) (reindexOwned σ E) (reindexOwned σ A)
        (reindexHom σ g ≫ (ihom_reindex σ A R).hom) =
      reindexHom σ (uncurry R E A g) := by
  funext H
  ext x p
  rcases p with ⟨⟨H₁, H₂, hd, hu⟩, e, m⟩
  subst hu
  refine ((g H₁).app ((CategoryOfElements.map σ).obj x) e).run_congr₂₁ _ _ rfl hd
    _ _ _ ?_ _ _ _ ?_ m
  all_goals exact Category.comp_id _

/-- The comparison `bcOnce` commutes with the force part of `up6Dep`. -/
theorem bcOnce_force (σ : Δ ⟶ Γ) (R E : Owned Γ L) (S : Γ.Elements ⥤ Type u)
    (Q M : Owned (totalFunctor S) L) (N : Owned Γ L) (t : E ⟶ OnceDep R S Q M N) :
    (up6Dep (reindexOwned σ R) (reindexOwned σ E) (reindex σ S)
        (reindexOwned (extensionMap σ S) Q) (reindexOwned (extensionMap σ S) M)
        (reindexOwned σ N) (reindexHom σ t ≫ (bcOnce σ R S Q M N).hom)).1 =
      reindexHom (extensionMap σ S) (up6Dep R E S Q M N t).1 := by
  funext H
  ext ⟨c, δ, a⟩ p
  rcases p with ⟨⟨H₁, H₂, hd, hu⟩, e, s', q, m⟩
  subst hu
  refine ((t H₁).app ((CategoryOfElements.map σ).obj ⟨c, δ⟩) e).run_congr₂₁ _ _ rfl hd
    _ _ _ ?_ _ _ _ ?_ (Sum.inl ⟨a, s', q, m⟩)
  all_goals exact Category.comp_id _

/-- The comparison `bcOnce` commutes with the discard part of `up6Dep`. -/
theorem bcOnce_discard (σ : Δ ⟶ Γ) (R E : Owned Γ L) (S : Γ.Elements ⥤ Type u)
    (Q M : Owned (totalFunctor S) L) (N : Owned Γ L) (t : E ⟶ OnceDep R S Q M N) :
    (up6Dep (reindexOwned σ R) (reindexOwned σ E) (reindex σ S)
        (reindexOwned (extensionMap σ S) Q) (reindexOwned (extensionMap σ S) M)
        (reindexOwned σ N) (reindexHom σ t ≫ (bcOnce σ R S Q M N).hom)).2 =
      reindexHom σ (up6Dep R E S Q M N t).2 := by
  funext H
  ext x p
  rcases p with ⟨⟨H₁, H₂, hd, hu⟩, e, n⟩
  subst hu
  refine ((t H₁).app ((CategoryOfElements.map σ).obj x) e).run_congr₂₁ _ _ rfl hd
    _ _ _ ?_ _ _ _ ?_ (Sum.inr n)
  all_goals exact Category.comp_id _

/-! ## The non-injective control -/

/-- One world. -/
abbrev World : Type := Discrete PUnit.{1}

/-- The one-point context. -/
def controlΓ : World ⥤ Type := (Functor.const World).obj PUnit

/-- The two-point context. -/
def controlΔ : World ⥤ Type := (Functor.const World).obj Bool

/-- The constant substitution from two points to one point. -/
def controlσ : controlΔ ⟶ controlΓ where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

/-- The control substitution is not injective. -/
theorem controlσ_not_injective : ¬ Function.Injective (controlσ.app ⟨PUnit.unit⟩) := by
  intro h
  exact Bool.noConfusion (h (a₁ := true) (a₂ := false) rfl)

/-- The control: `bcOnce` applies to a constant, non-injective substitution. -/
theorem control_bcOnce {L : Type} [DecidableEq L] (R : Owned controlΓ L)
    (S : controlΓ.Elements ⥤ Type) (Q M : Owned (totalFunctor S) L) (N : Owned controlΓ L) :
    ¬ Function.Injective (controlσ.app ⟨PUnit.unit⟩) ∧
      Nonempty (reindexOwned controlσ (OnceDep R S Q M N) ≅
        OnceDep (reindexOwned controlσ R) (reindex controlσ S)
          (reindexOwned (extensionMap controlσ S) Q) (reindexOwned (extensionMap controlσ S) M)
          (reindexOwned controlσ N)) :=
  ⟨controlσ_not_injective, ⟨bcOnce controlσ R S Q M N⟩⟩

end Minerva.Affect.OwnedOnce

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.OwnedOnce.reindexOwned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.reindexOwned

/-- info: 'Minerva.Affect.OwnedOnce.reindexHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.reindexHom

/-- info: 'Minerva.Affect.OwnedOnce.pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.pull

/-- info: 'Minerva.Affect.OwnedOnce.sigmaP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.sigmaP

/-- info: 'Minerva.Affect.OwnedOnce.bc_sigmaP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.bc_sigmaP

/-- info: 'Minerva.Affect.OwnedOnce.bc_sigmaP_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.bc_sigmaP_id

/-- info: 'Minerva.Affect.OwnedOnce.bc_sigmaP_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.bc_sigmaP_comp

/-- info: 'Minerva.Affect.OwnedOnce.frobenius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.frobenius

/-- info: 'Minerva.Affect.OwnedOnce.sigmaCmd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.sigmaCmd

/-- info: 'Minerva.Affect.OwnedOnce.OnceDep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.OnceDep

/-- info: 'Minerva.Affect.OwnedOnce.up6Dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.up6Dep

/-- info: 'Minerva.Affect.OwnedOnce.emptyUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.emptyUnique

/-- info: 'Minerva.Affect.OwnedOnce.onceDep_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.onceDep_empty

/-- info: 'Minerva.Affect.OwnedOnce.subst_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.subst_reach

/-- info: 'Minerva.Affect.OwnedOnce.HomAt.run_congr₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.HomAt.run_congr₂

/-- info: 'Minerva.Affect.OwnedOnce.HomAt.run_congr₂₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.HomAt.run_congr₂₁

/-- info: 'Minerva.Affect.OwnedOnce.HomAt.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.HomAt.pullback

/-- info: 'Minerva.Affect.OwnedOnce.HomAt.pushforward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.HomAt.pushforward

/-- info: 'Minerva.Affect.OwnedOnce.HomAt.pullback_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.HomAt.pullback_restrict

/-- info: 'Minerva.Affect.OwnedOnce.ihomReindexAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.ihomReindexAt

/-- info: 'Minerva.Affect.OwnedOnce.ihom_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.ihom_reindex

/-- info: 'Minerva.Affect.OwnedOnce.bcOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.bcOnce

/-- info: 'Minerva.Affect.OwnedOnce.uncurry_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.uncurry_reindex

/-- info: 'Minerva.Affect.OwnedOnce.bcOnce_force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.bcOnce_force

/-- info: 'Minerva.Affect.OwnedOnce.bcOnce_discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.bcOnce_discard

/-- info: 'Minerva.Affect.OwnedOnce.World' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.World

/-- info: 'Minerva.Affect.OwnedOnce.controlΓ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.controlΓ

/-- info: 'Minerva.Affect.OwnedOnce.controlΔ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.controlΔ

/-- info: 'Minerva.Affect.OwnedOnce.controlσ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.controlσ

/-- info: 'Minerva.Affect.OwnedOnce.controlσ_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.controlσ_not_injective

/-- info: 'Minerva.Affect.OwnedOnce.control_bcOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.control_bcOnce

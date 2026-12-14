import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Owned one-shot suspensions in the indexed Day continuation model

This module models `Once(M;C) = U₁(M & C)`. Fix a pure context `Γ: C ⥤ Type u` and a
label type `L`. An owned family (`Owned Γ L`) is a family of presheaves on `∫Γ`, indexed by
footprints `H : Finset L`. Its morphisms are footprintwise natural maps.

* `tensor` is the Day tensor: an element of `(Q ⊗ R)(H)` at a world is a split `H = H₁ ⊎ H₂`
  (`Split`) with an element of `Q H₁` and an element of `R H₂` at that world.
* `sum` is the coproduct of owned tests; it carries the additive product `M & C`.
* `ihom M R` is the owned internal hom over future arrows. An element at footprint `H` and at
  `x` is a family of maps `M K → R (H ∪ K)` at the end of every arrow `f : x.1 ⟶ d` of `C`,
  for every footprint `K` disjoint from `H`, natural in the coslice of `C` under `x.1`. The
  endpoint of `f` is `⟨d, Γ.map f x.2⟩`. So reindexing along a pure substitution transports by
  `CategoryOfElements.homMk` on `𝟙 d`, not by `eqToHom`.
* The answer object `R` is a parameter. `Cmd R E M` is a command from `E` against interface `M`,
  and `Once R M N` is `ihom (sum M N) R`.

Results. `up4`: commands on `M & C` are pairs of commands. `up5`: owned maps into `ihom M R`
are commands (currying over future arrows). `up6` composes them: owned maps into
`Once R M N` are pairs of commands. Force and discard beta hold by `rfl` at the command level
(`force_beta_command`, `discard_beta_command`). Additive eta (`additive_eta`) follows from the
definition of `Once` alone (audit E3): `up6` is an equivalence, and eta is its round trip
`Equiv.symm_apply_apply`. In Lean it is a propositional equality, not a definitional one; the
round trip uses `curry_uncurry`. It is not a result about private cells or about operational
eta.

Countermodels. `ce2_image_tensor` and `ce2_tensor_image` are CE2 at one world: the
direct image `image q` along a relabeling of footprint labels that identifies two owners is not
strong monoidal (one element against zero). `mate_not_surjective` is the finite non-pullback
square: its mate misses `id`, and its image has 2 of 4 elements (`mate_image_card`).

Non-claims. The monad of the adjunction `F₁ ⊣ U₁` of this model is not the profile monad `L`
of the `MinervaOrder.FutureEvidence` modules; this module has no `L`-algebra content. The model
does not enforce linearity: for a constant answer object `R`, a command may drop its argument.
No coherence (associator, symmetry, `MonoidalCategory` instance) is stated. The dependent form
and substitution are not in this module.

Placement. This leaf belongs to the `Minerva.Affect` subject. It imports only Mathlib and builds
through the Affect library glob, outside the public `Minerva.Affect` aggregate.
-/

namespace Minerva.Affect.OwnedOnce

open CategoryTheory

universe u

variable {L : Type u} [DecidableEq L]

/-- A split of a footprint into two disjoint parts. -/
structure Split (H : Finset L) : Type u where
  left : Finset L
  right : Finset L
  disjoint : Disjoint left right
  union : left ∪ right = H

/-! ## One-world footprint families and the CE2 countermodel -/

/-- Footprint families at one world. -/
abbrev Fam (L : Type u) := Finset L → Type u

/-- The Day tensor of one-world footprint families. -/
def tensor₀ (Q R : Fam L) : Fam L := fun H => Σ s : Split H, Q s.left × R s.right

/-- Direct image along a relabeling of footprint labels. -/
def image {M : Type u} [DecidableEq M] (q : L → M) (Q : Fam L) : Fam M :=
  fun K => Σ H : {H : Finset L // H.image q = K}, Q H.1

/-- The owner `a` of CE2, as the label `true`. -/
def ownerA : Fam Bool := fun H => PLift (H = {true})

/-- The owner `b` of CE2, as the label `false`. -/
def ownerB : Fam Bool := fun H => PLift (H = {false})

/-- The relabeling that identifies the two owners with one owner `r`. -/
def toOne : Bool → Unit := fun _ => ()

/-- CE2, first half: the image of the tensor of the two owners is inhabited at `{r}`. -/
theorem ce2_image_tensor : Nonempty (image toOne (tensor₀ ownerA ownerB) {()}) :=
  ⟨⟨⟨{true, false}, by decide⟩, ⟨{true}, {false}, by decide, by decide⟩, ⟨rfl⟩, ⟨rfl⟩⟩⟩

/-- CE2, second half: the tensor of the two images is empty at `{r}`. -/
theorem ce2_tensor_image : IsEmpty (tensor₀ (image toOne ownerA) (image toOne ownerB) {()}) := by
  constructor
  rintro ⟨⟨H₁, H₂, hd, hu⟩, ⟨⟨K₁, hK₁⟩, ⟨e₁⟩⟩, ⟨⟨K₂, hK₂⟩, ⟨e₂⟩⟩⟩
  subst e₁
  subst e₂
  have h₁ : H₁ = {()} := by simpa using hK₁.symm
  have h₂ : H₂ = {()} := by simpa using hK₂.symm
  subst h₁
  subst h₂
  exact absurd hd (by decide)

/-- The mate of the finite non-pullback square: fibre `Bool` over one point, pulled back to the
two-point fibre. -/
def mate : (Unit → Bool) → (Bool → Bool) := fun φ _ => φ ()

/-- The mate of the non-pullback square is not surjective: it misses `id`. -/
theorem mate_not_surjective : ¬ Function.Surjective mate := by
  intro h
  obtain ⟨φ, hφ⟩ := h id
  have ht := congrFun hφ true
  have hf := congrFun hφ false
  simp only [mate, id] at ht hf
  rw [ht] at hf
  exact Bool.noConfusion hf

/-- The mate hits 2 of the 4 maps `Bool → Bool`. -/
theorem mate_image_card :
    (Finset.univ.image mate).card = 2 ∧ Fintype.card (Bool → Bool) = 4 := by
  decide

/-! ## Owned families over a pure context -/

variable {C : Type u} [Category.{u} C]

/-- Owned families over `Γ`: footprint-indexed presheaves on `∫Γ`. -/
abbrev Owned (Γ : C ⥤ Type u) (L : Type u) := Finset L → (Γ.Elements ⥤ Type u)

variable {Γ : C ⥤ Type u}

/-- An arrow of `∫Γ` acts only through its arrow of `C`. -/
theorem map_map_val (P : Γ.Elements ⥤ Type u) {a b b' c : Γ.Elements}
    (v : a ⟶ b) (w : b ⟶ c) (v' : a ⟶ b') (w' : b' ⟶ c)
    (h : v.val ≫ w.val = v'.val ≫ w'.val) (p : P.obj a) :
    P.map w (P.map v p) = P.map w' (P.map v' p) := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  have : v ≫ w = v' ≫ w' := CategoryOfElements.ext Γ _ _ (by simpa using h)
  rw [this]

/-- Two composites over the same arrow of `C` act alike. -/
theorem map_map_eq (P : Γ.Elements ⥤ Type u) {a b c : Γ.Elements}
    (v : a ⟶ b) (w : b ⟶ c) (u : a ⟶ c) (h : v.val ≫ w.val = u.val) (p : P.obj a) :
    P.map w (P.map v p) = P.map u p := by
  rw [← Functor.map_comp_apply]
  have : v ≫ w = u := CategoryOfElements.ext Γ _ _ (by simpa using h)
  rw [this]

/-- A composite over an identity of `C` acts as the identity. -/
theorem map_map_id (P : Γ.Elements ⥤ Type u) {a b : Γ.Elements}
    (v : a ⟶ b) (w : b ⟶ a) (h : v.val ≫ w.val = 𝟙 a.1) (p : P.obj a) :
    P.map w (P.map v p) = p := by
  rw [map_map_eq P v w (𝟙 a) (by simpa using h), Functor.map_id_apply]

/-- Transport between two points of one world along an equality of their context values. -/
def transport {d : C} {a b : Γ.obj d} (h : a = b) : Γ.elementsMk d a ⟶ Γ.elementsMk d b :=
  CategoryOfElements.homMk _ _ (𝟙 d) (by rw [Functor.map_id_apply]; exact h)

/-- The arrow of `∫Γ` from `x` to the endpoint of `f`. -/
def toward (x : Γ.Elements) {d : C} (f : x.1 ⟶ d) : x ⟶ Γ.elementsMk d (Γ.map f x.2) :=
  CategoryOfElements.homMk _ _ f rfl

/-- The Day tensor of owned families, pointwise in worlds. -/
def tensor (Q R : Owned Γ L) : Owned Γ L := fun H => {
  obj := fun x => Σ s : Split H, (Q s.left).obj x × (R s.right).obj x
  map := fun f => ↾fun p => ⟨p.1, (Q p.1.left).map f p.2.1, (R p.1.right).map f p.2.2⟩
  map_id := fun x => by ext p <;> simp
  map_comp := fun f g => by ext p <;> simp }

/-- The coproduct of owned tests. -/
def sum (M N : Owned Γ L) : Owned Γ L := fun H => {
  obj := fun x => (M H).obj x ⊕ (N H).obj x
  map := fun f => ↾Sum.map ((M H).map f) ((N H).map f)
  map_id := fun x => by ext p; cases p <;> simp
  map_comp := fun f g => by ext p; cases p <;> simp }

/-- Commands from `E` against interface `M` with answers in `R`. -/
abbrev Cmd (R E M : Owned Γ L) := tensor E M ⟶ R

/-- The command on the left test. -/
def restrictL (R E M N : Owned Γ L) (f : Cmd R E (sum M N)) : Cmd R E M := fun H => {
  app := fun x => ↾fun p => (f H).app x ⟨p.1, p.2.1, Sum.inl p.2.2⟩
  naturality := fun x y g => by
    ext p
    exact (f H).naturality_apply g ⟨p.1, p.2.1, Sum.inl p.2.2⟩ }

/-- The command on the right test. -/
def restrictR (R E M N : Owned Γ L) (f : Cmd R E (sum M N)) : Cmd R E N := fun H => {
  app := fun x => ↾fun p => (f H).app x ⟨p.1, p.2.1, Sum.inr p.2.2⟩
  naturality := fun x y g => by
    ext p
    exact (f H).naturality_apply g ⟨p.1, p.2.1, Sum.inr p.2.2⟩ }

/-- The command on the sum of tests from one command per test. -/
def copair (R E M N : Owned Γ L) (c : Cmd R E M) (d : Cmd R E N) : Cmd R E (sum M N) :=
  fun H => {
  app := fun x => ↾fun p => match p with
    | ⟨s, e, Sum.inl m⟩ => (c H).app x ⟨s, e, m⟩
    | ⟨s, e, Sum.inr n⟩ => (d H).app x ⟨s, e, n⟩
  naturality := fun x y g => by
    ext p
    rcases p with ⟨s, e, m | n⟩
    · exact (c H).naturality_apply g ⟨s, e, m⟩
    · exact (d H).naturality_apply g ⟨s, e, n⟩ }

/-- UP4: commands on a coproduct of tests are pairs of commands. -/
def up4 (R E M N : Owned Γ L) : Cmd R E (sum M N) ≃ Cmd R E M × Cmd R E N where
  toFun f := (restrictL R E M N f, restrictR R E M N f)
  invFun c := copair R E M N c.1 c.2
  left_inv f := by
    funext H
    ext x p
    rcases p with ⟨s, e, m | n⟩ <;> rfl
  right_inv _ := rfl

/-- Transport of an owned family along an equality of footprints. -/
def recast (R : Owned Γ L) {H H' : Finset L} (h : H = H') (x : Γ.Elements) :
    (R H).obj x → (R H').obj x := fun r => h ▸ r

omit [DecidableEq L] in
/-- Footprint transport commutes with the action of `∫Γ`. -/
theorem recast_natural (R : Owned Γ L) {H H' : Finset L} (h : H = H') {x y : Γ.Elements}
    (g : x ⟶ y) (r : (R H).obj x) :
    (R H').map g (recast R h x r) = recast R h y ((R H).map g r) := by
  subst h
  rfl

/-- The owned internal hom at footprint `H` and point `x`: maps `M K → R (H ∪ K)` at the end of
every arrow of `C` out of `x.1`, for `K` disjoint from `H`, natural in the coslice under `x.1`. -/
structure HomAt (M R : Owned Γ L) (H : Finset L) (x : Γ.Elements) : Type u where
  /-- The map at the end of `f`. -/
  run : ∀ {d : C} (f : x.1 ⟶ d) (K : Finset L), Disjoint H K →
    (M K).obj ⟨d, Γ.map f x.2⟩ → (R (H ∪ K)).obj ⟨d, Γ.map f x.2⟩
  /-- Naturality along every arrow `u` of the coslice under `x.1`. -/
  natural : ∀ {d e : C} (f : x.1 ⟶ d) (g : x.1 ⟶ e)
    (u : Γ.elementsMk d (Γ.map f x.2) ⟶ Γ.elementsMk e (Γ.map g x.2)), f ≫ u.val = g →
    ∀ (K : Finset L) (hK : Disjoint H K) (m : (M K).obj ⟨d, Γ.map f x.2⟩),
      (R (H ∪ K)).map u (run f K hK m) = run g K hK ((M K).map u m)

/-- Elements of the internal hom are determined by their maps. -/
@[ext] theorem HomAt.ext {M R : Owned Γ L} {H : Finset L} {x : Γ.Elements}
    {φ ψ : HomAt M R H x}
    (h : ∀ {d : C} (f : x.1 ⟶ d) K hK m, φ.run f K hK m = ψ.run f K hK m) : φ = ψ := by
  cases φ
  cases ψ
  congr
  funext d f K hK m
  exact h f K hK m

/-- The context value at the end of `k ≫ f` is the value at the end of `f` from `y`. -/
theorem reach_comp {x y : Γ.Elements} (k : x ⟶ y) {d : C} (f : y.1 ⟶ d) :
    Γ.map (k.val ≫ f) x.2 = Γ.map f y.2 := by
  rw [Functor.map_comp_apply, k.property]

/-- Two arrows of `C` that are equal give the same map, up to the transports around it. -/
theorem HomAt.run_congr {M R : Owned Γ L} {H : Finset L} {x : Γ.Elements}
    (φ : HomAt M R H x) {d : C} (f g : x.1 ⟶ d) (h : f = g) {K : Finset L}
    (hK : Disjoint H K) {a b : Γ.Elements}
    (w : Γ.elementsMk d (Γ.map f x.2) ⟶ a) (w' : Γ.elementsMk d (Γ.map g x.2) ⟶ a)
    (hw : w.val = w'.val)
    (v : b ⟶ Γ.elementsMk d (Γ.map f x.2)) (v' : b ⟶ Γ.elementsMk d (Γ.map g x.2))
    (hv : v.val = v'.val) (p : (M K).obj b) :
    (R (H ∪ K)).map w (φ.run f K hK ((M K).map v p)) =
      (R (H ∪ K)).map w' (φ.run g K hK ((M K).map v' p)) := by
  subst h
  have hw' : w = w' := CategoryOfElements.ext Γ _ _ hw
  have hv' : v = v' := CategoryOfElements.ext Γ _ _ hv
  subst hw'
  subst hv'
  rfl

/-- Moving a map along an arrow `uv` of the coslice under `x.1`. -/
theorem HomAt.run_along {M R : Owned Γ L} {H : Finset L} {x : Γ.Elements}
    (φ : HomAt M R H x) {d e : C} (f : x.1 ⟶ d) (g : x.1 ⟶ e) (uv : d ⟶ e)
    (hu : f ≫ uv = g) {K : Finset L} (hK : Disjoint H K) {a b : Γ.Elements}
    (w : Γ.elementsMk d (Γ.map f x.2) ⟶ a) (w' : Γ.elementsMk e (Γ.map g x.2) ⟶ a)
    (hw : uv ≫ w'.val = w.val)
    (v : b ⟶ Γ.elementsMk d (Γ.map f x.2)) (v' : b ⟶ Γ.elementsMk e (Γ.map g x.2))
    (hv : v.val ≫ uv = v'.val) (p : (M K).obj b) :
    (R (H ∪ K)).map w (φ.run f K hK ((M K).map v p)) =
      (R (H ∪ K)).map w' (φ.run g K hK ((M K).map v' p)) := by
  let u : Γ.elementsMk d (Γ.map f x.2) ⟶ Γ.elementsMk e (Γ.map g x.2) :=
    CategoryOfElements.homMk _ _ uv (by
      change Γ.map uv (Γ.map f x.2) = Γ.map g x.2
      rw [← Functor.map_comp_apply, hu])
  rw [← map_map_eq (R (H ∪ K)) u w' w hw, φ.natural f g u hu,
    map_map_eq (M K) v u v' hv]

/-- Restriction of an element of the internal hom along an arrow of `∫Γ`. -/
def HomAt.restrict {M R : Owned Γ L} {H : Finset L} {x y : Γ.Elements} (k : x ⟶ y)
    (φ : HomAt M R H x) : HomAt M R H y where
  run f K hK m := (R (H ∪ K)).map (transport (reach_comp k f))
    (φ.run (k.val ≫ f) K hK ((M K).map (transport (reach_comp k f).symm) m))
  natural f g u hu K hK m := by
    let u' : Γ.elementsMk _ (Γ.map (k.val ≫ f) x.2) ⟶ Γ.elementsMk _ (Γ.map (k.val ≫ g) x.2) :=
      CategoryOfElements.homMk _ _ u.val (by
        rw [reach_comp, reach_comp]
        exact u.property)
    rw [map_map_val (R (H ∪ K)) _ u u' (transport (reach_comp k g)) (by simp [transport, u']),
      φ.natural (k.val ≫ f) (k.val ≫ g) u' (by simp [u', ← hu]),
      map_map_val (M K) (transport (reach_comp k f).symm) u' u (transport (reach_comp k g).symm)
        (by simp [transport, u'])]

theorem HomAt.restrict_id {M R : Owned Γ L} {H : Finset L} {x : Γ.Elements}
    (φ : HomAt M R H x) : φ.restrict (𝟙 x) = φ := by
  ext d f K hK m
  change (R (H ∪ K)).map _ (φ.run ((𝟙 x : x ⟶ x).val ≫ f) K hK ((M K).map _ m)) = _
  refine (φ.run_congr _ f (by simp) hK _ (𝟙 _) (by simp [transport]) _ (𝟙 _)
    (by simp [transport]) m).trans ?_
  rw [Functor.map_id_apply, Functor.map_id_apply]

theorem HomAt.restrict_comp {M R : Owned Γ L} {H : Finset L} {x y z : Γ.Elements}
    (k : x ⟶ y) (l : y ⟶ z) (φ : HomAt M R H x) :
    φ.restrict (k ≫ l) = (φ.restrict k).restrict l := by
  ext d f K hK m
  change (R (H ∪ K)).map _ (φ.run ((k ≫ l).val ≫ f) K hK ((M K).map _ m)) =
    (R (H ∪ K)).map _ ((R (H ∪ K)).map _
      (φ.run (k.val ≫ l.val ≫ f) K hK ((M K).map _ ((M K).map _ m))))
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact φ.run_congr _ _ (by simp) hK _ _ (by simp [transport]) _ _ (by simp [transport]) m

/-- The owned internal hom over future arrows. -/
def ihom (M R : Owned Γ L) : Owned Γ L := fun H => {
  obj := fun x => HomAt M R H x
  map := fun k => ↾fun φ => φ.restrict k
  map_id := fun x => by
    ext φ d f K hK m
    exact congrArg (fun ψ : HomAt M R H x => ψ.run f K hK m) φ.restrict_id
  map_comp := fun {x y z} k l => by
    ext φ d f K hK m
    exact congrArg (fun ψ : HomAt M R H z => ψ.run f K hK m) (φ.restrict_comp k l) }

/-- Currying over future arrows. -/
def curry (R E M : Owned Γ L) (c : Cmd R E M) : E ⟶ ihom M R := fun H => {
  app := fun x => ↾fun e => {
    run := fun {d} f K hK m =>
      (c (H ∪ K)).app ⟨d, Γ.map f x.2⟩ ⟨⟨H, K, hK, rfl⟩, (E H).map (toward x f) e, m⟩
    natural := fun f g u hu K hK m => by
      have := (c (H ∪ K)).naturality_apply u ⟨⟨H, K, hK, rfl⟩, (E H).map (toward x f) e, m⟩
      rw [← this]
      change (c (H ∪ K)).app _ ⟨⟨H, K, hK, rfl⟩, (E H).map u ((E H).map (toward x f) e),
        (M K).map u m⟩ = _
      rw [map_map_eq (E H) _ _ (toward x g) hu] }
  naturality := fun x y k => by
    ext e
    apply HomAt.ext
    intro d f K hK m
    change (c (H ∪ K)).app _ ⟨⟨H, K, hK, rfl⟩, (E H).map (toward y f) ((E H).map k e), m⟩ =
      (R (H ∪ K)).map (transport (reach_comp k f)) ((c (H ∪ K)).app _ ⟨⟨H, K, hK, rfl⟩,
        (E H).map (toward x (k.val ≫ f)) e, (M K).map (transport (reach_comp k f).symm) m⟩)
    rw [← (c (H ∪ K)).naturality_apply]
    refine congrArg _ (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_)))
    · refine map_map_val (E H) k (toward y f) _ _ ?_ e
      simp [toward, transport]
    · exact (map_map_id (M K) _ _ (by simp [transport]) m).symm }

/-- Uncurrying: apply the internal hom at the identity arrow. -/
def uncurry (R E M : Owned Γ L) (g : E ⟶ ihom M R) : Cmd R E M := fun H => {
  app := fun x => ↾fun p => recast R p.1.union x
    ((R _).map (transport (Functor.map_id_apply Γ x.1 x.2))
      (((g p.1.left).app x p.2.1).run (𝟙 x.1) p.1.right p.1.disjoint
        ((M _).map (transport (Functor.map_id_apply Γ x.1 x.2).symm) p.2.2)))
  naturality := fun x y k => by
    ext ⟨⟨H₁, H₂, hd, hu⟩, e, m⟩
    apply Eq.symm
    change (R H).map k (recast R hu x _) = recast R hu y _
    rw [recast_natural]
    congr 1
    have hg := (g H₁).naturality_apply k e
    change _ = (R (H₁ ∪ H₂)).map _ (((g H₁).app y ((E H₁).map k e)).run (𝟙 y.1) H₂ hd
      ((M H₂).map _ ((M H₂).map k m)))
    rw [hg]
    change _ = (R (H₁ ∪ H₂)).map _ ((R (H₁ ∪ H₂)).map _
      (((g H₁).app x e).run (k.val ≫ 𝟙 y.1) H₂ hd
        ((M H₂).map _ ((M H₂).map _ ((M H₂).map k m)))))
    simp only [← Functor.map_comp_apply]
    refine (map_map_eq (R (H₁ ∪ H₂)) _ k (_ ≫ k) rfl _).trans ?_
    refine ((g H₁).app x e).run_along (𝟙 x.1) (k.val ≫ 𝟙 y.1) k.val (by simp) hd _ _
      ?_ _ _ ?_ m
    · simp [transport]
    · simp [transport] }

theorem uncurry_curry (R E M : Owned Γ L) (c : Cmd R E M) :
    uncurry R E M (curry R E M c) = c := by
  funext H
  ext x ⟨⟨H₁, H₂, hd, hu⟩, e, m⟩
  subst hu
  change (R (H₁ ∪ H₂)).map _ ((c (H₁ ∪ H₂)).app _ ⟨⟨H₁, H₂, hd, rfl⟩,
    (E H₁).map (toward x (𝟙 x.1)) e, (M H₂).map _ m⟩) = _
  rw [← (c (H₁ ∪ H₂)).naturality_apply]
  refine congrArg _ (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_)))
  · exact map_map_id (E H₁) _ _ (by simp [toward, transport]) e
  · exact map_map_id (M H₂) _ _ (by simp [transport]) m

theorem curry_uncurry (R E M : Owned Γ L) (g : E ⟶ ihom M R) :
    curry R E M (uncurry R E M g) = g := by
  funext H
  ext x e
  apply HomAt.ext
  intro d f K hK m
  have hg := (g H).naturality_apply (toward x f) e
  change (R (H ∪ K)).map _ (((g H).app _ ((E H).map (toward x f) e)).run (𝟙 d) K hK
    ((M K).map _ m)) = _
  rw [hg]
  change (R (H ∪ K)).map _ ((R (H ∪ K)).map _ (((g H).app x e).run (f ≫ 𝟙 d) K hK
    ((M K).map _ ((M K).map _ m)))) = _
  simp only [← Functor.map_comp_apply]
  refine (((g H).app x e).run_along (f ≫ 𝟙 d) f (𝟙 d) (by simp) hK _ (𝟙 _)
    (by simp [transport]) _ (𝟙 _) (by simp [transport]) m).trans ?_
  rw [Functor.map_id_apply, Functor.map_id_apply]
  rfl

/-- UP5: owned maps into the internal hom are commands. -/
def up5 (R E M : Owned Γ L) : (E ⟶ ihom M R) ≃ Cmd R E M where
  toFun := uncurry R E M
  invFun := curry R E M
  left_inv := curry_uncurry R E M
  right_inv := uncurry_curry R E M

/-- The owned one-shot suspension `U₁(M & C)`. -/
abbrev Once (R M N : Owned Γ L) : Owned Γ L := ihom (sum M N) R

/-- UP6: owned maps into `Once R M N` are pairs of commands, one per test. -/
def up6 (R E M N : Owned Γ L) : (E ⟶ Once R M N) ≃ Cmd R E M × Cmd R E N :=
  (up5 R E (sum M N)).trans (up4 R E M N)

/-- Force beta at the command level, by definition. -/
theorem force_beta_command (R E M N : Owned Γ L) (c : Cmd R E M) (d : Cmd R E N) :
    restrictL R E M N (copair R E M N c d) = c := rfl

/-- Discard beta at the command level, by definition. -/
theorem discard_beta_command (R E M N : Owned Γ L) (c : Cmd R E M) (d : Cmd R E N) :
    restrictR R E M N (copair R E M N c d) = d := rfl

/-- Force beta: forcing the suspension of `c` and `d` gives `c`. -/
theorem force_beta (R E M N : Owned Γ L) (c : Cmd R E M) (d : Cmd R E N) :
    (up6 R E M N ((up6 R E M N).symm (c, d))).1 = c := by
  rw [Equiv.apply_symm_apply]

/-- Discard beta: discarding the suspension of `c` and `d` gives `d`. -/
theorem discard_beta (R E M N : Owned Γ L) (c : Cmd R E M) (d : Cmd R E N) :
    (up6 R E M N ((up6 R E M N).symm (c, d))).2 = d := by
  rw [Equiv.apply_symm_apply]

/-- Additive eta: the suspension of the force and discard parts of `t` is `t`. It follows from
the definition of `Once` alone, as the round trip of the equivalence `up6`; in Lean it is a
propositional equality. -/
theorem additive_eta (R E M N : Owned Γ L) (t : E ⟶ Once R M N) :
    (up6 R E M N).symm (up6 R E M N t) = t :=
  Equiv.symm_apply_apply _ _

end Minerva.Affect.OwnedOnce

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.OwnedOnce.Split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.Split

/-- info: 'Minerva.Affect.OwnedOnce.Fam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.Fam

/-- info: 'Minerva.Affect.OwnedOnce.tensor₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.tensor₀

/-- info: 'Minerva.Affect.OwnedOnce.image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.image

/-- info: 'Minerva.Affect.OwnedOnce.ownerA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.ownerA

/-- info: 'Minerva.Affect.OwnedOnce.ownerB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.ownerB

/-- info: 'Minerva.Affect.OwnedOnce.toOne' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.toOne

/-- info: 'Minerva.Affect.OwnedOnce.ce2_image_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.ce2_image_tensor

/-- info: 'Minerva.Affect.OwnedOnce.ce2_tensor_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.ce2_tensor_image

/-- info: 'Minerva.Affect.OwnedOnce.mate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.mate

/-- info: 'Minerva.Affect.OwnedOnce.mate_not_surjective' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.mate_not_surjective

/-- info: 'Minerva.Affect.OwnedOnce.mate_image_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.mate_image_card

/-- info: 'Minerva.Affect.OwnedOnce.Owned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.Owned

/-- info: 'Minerva.Affect.OwnedOnce.map_map_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.map_map_val

/-- info: 'Minerva.Affect.OwnedOnce.map_map_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.map_map_eq

/-- info: 'Minerva.Affect.OwnedOnce.map_map_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.map_map_id

/-- info: 'Minerva.Affect.OwnedOnce.transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.transport

/-- info: 'Minerva.Affect.OwnedOnce.toward' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.toward

/-- info: 'Minerva.Affect.OwnedOnce.tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.tensor

/-- info: 'Minerva.Affect.OwnedOnce.sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.sum

/-- info: 'Minerva.Affect.OwnedOnce.Cmd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.Cmd

/-- info: 'Minerva.Affect.OwnedOnce.restrictL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.restrictL

/-- info: 'Minerva.Affect.OwnedOnce.restrictR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.restrictR

/-- info: 'Minerva.Affect.OwnedOnce.copair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.copair

/-- info: 'Minerva.Affect.OwnedOnce.up4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.up4

/-- info: 'Minerva.Affect.OwnedOnce.recast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.recast

/-- info: 'Minerva.Affect.OwnedOnce.recast_natural' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.recast_natural

/-- info: 'Minerva.Affect.OwnedOnce.HomAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.HomAt

/-- info: 'Minerva.Affect.OwnedOnce.HomAt.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.HomAt.ext

/-- info: 'Minerva.Affect.OwnedOnce.reach_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.reach_comp

/-- info: 'Minerva.Affect.OwnedOnce.HomAt.run_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.HomAt.run_congr

/-- info: 'Minerva.Affect.OwnedOnce.HomAt.run_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.HomAt.run_along

/-- info: 'Minerva.Affect.OwnedOnce.HomAt.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.HomAt.restrict

/-- info: 'Minerva.Affect.OwnedOnce.HomAt.restrict_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.HomAt.restrict_id

/-- info: 'Minerva.Affect.OwnedOnce.HomAt.restrict_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.HomAt.restrict_comp

/-- info: 'Minerva.Affect.OwnedOnce.ihom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.ihom

/-- info: 'Minerva.Affect.OwnedOnce.curry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.curry

/-- info: 'Minerva.Affect.OwnedOnce.uncurry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.uncurry

/-- info: 'Minerva.Affect.OwnedOnce.uncurry_curry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.uncurry_curry

/-- info: 'Minerva.Affect.OwnedOnce.curry_uncurry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.curry_uncurry

/-- info: 'Minerva.Affect.OwnedOnce.up5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.up5

/-- info: 'Minerva.Affect.OwnedOnce.Once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.Once

/-- info: 'Minerva.Affect.OwnedOnce.up6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.up6

/-- info: 'Minerva.Affect.OwnedOnce.force_beta_command' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.force_beta_command

/-- info: 'Minerva.Affect.OwnedOnce.discard_beta_command' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.discard_beta_command

/-- info: 'Minerva.Affect.OwnedOnce.force_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.force_beta

/-- info: 'Minerva.Affect.OwnedOnce.discard_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.discard_beta

/-- info: 'Minerva.Affect.OwnedOnce.additive_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OwnedOnce.additive_eta

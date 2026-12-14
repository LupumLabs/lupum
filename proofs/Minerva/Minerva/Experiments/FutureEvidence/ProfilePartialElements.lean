import MinervaOrder.FutureEvidenceSubsingleton

/-!
# Thin profiles and compatible partial values

The carrier is the subtype of the existing `Behavior` satisfying `Behavior.Sub`.
The existing `subDiagram` also requires current inhabitation, so cannot carry
the empty or genuinely delayed partial values needed by this monad.
Multiplication forgets the inner subtypes and uses `Behavior.join` unchanged.
No finite-world, pushout, or internal-choice hypothesis is added.
-/

namespace Minerva.Experiments.FutureEvidence.ProfilePartialElements

open CategoryTheory
open MinervaOrder.FutureEvidence

universe u

variable {C : Type u} [Category.{u} C] {A B : C ⥤ Type u}

/-- All thin profiles, including those with no current value. -/
abbrev ThinProfile (A : C ⥤ Type u) (c : C) := { R : Behavior A c // R.Sub }

/-- Restriction uses exactly the inherited complete future profile. -/
def diagram (A : C ⥤ Type u) : C ⥤ Type u where
  obj := ThinProfile A
  map f := ↾fun R => ⟨R.1.restrict f, R.2.restrict f⟩
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro R
    exact Subtype.ext R.1.restrict_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro R
    exact Subtype.ext (R.1.restrict_comp f g).symm

/-- Forget only the proof of thinness. -/
def inclusion (A : C ⥤ Type u) : diagram A ⟶ MinervaOrder.FutureEvidence.diagram A where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

noncomputable def map (θ : A ⟶ B) : diagram A ⟶ diagram B where
  app _ := ↾fun R => ⟨R.1.map θ, R.2.map θ⟩
  naturality _ _ _ := rfl

theorem mem_map (θ : A ⟶ B) {c d : C} (R : ThinProfile A c) (f : c ⟶ d) (b : B.obj d) :
    b ∈ ((map θ).app c R).1.app f ↔ ∃ a ∈ R.1.app f, θ.app d a = b := by
  classical
  exact Finset.mem_image

noncomputable def functor : (C ⥤ Type u) ⥤ (C ⥤ Type u) where
  obj := diagram
  map := map
  map_id A := by
    ext c R
    apply Subtype.ext
    exact congrArg (fun θ => θ.app c R.1) (MinervaOrder.FutureEvidence.functor.map_id A)
  map_comp θ ρ := by
    ext c R
    apply Subtype.ext
    exact congrArg (fun τ => τ.app c R.1)
      (MinervaOrder.FutureEvidence.functor.map_comp θ ρ)

def pure {c : C} (a : A.obj c) : ThinProfile A c := ⟨Behavior.pure a, Behavior.pure_sub a⟩

def unit (A : C ⥤ Type u) : A ⟶ diagram A where
  app _ := ↾pure
  naturality c d f := by
    ext a
    apply Subtype.ext
    exact (Behavior.restrict_pure a f).symm

/-- Forget current inhabitation from the existing total-thin carrier. -/
def forgetTotal (A : C ⥤ Type u) : subDiagram A ⟶ diagram A where
  app _ := ↾fun R => ⟨R.1, R.2.1⟩
  naturality _ _ _ := rfl

/-- The old total-thin isomorphism supplies exactly this monad's total-element map. -/
theorem subIso_unit (A : C ⥤ Type u) : (subIso A).hom ≫ forgetTotal A = unit A := rfl

/-- This is the old endpoint-current union after erasing the inner thinness proof. -/
noncomputable def join {c : C} (Z : ThinProfile (diagram A) c) : ThinProfile A c := by
  classical
  exact ⟨(Z.1.map (inclusion A)).join,
    (Z.2.map (inclusion A)).join (by
      intro d f R member
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp member
      exact r.2)⟩

theorem mem_join {c d : C} (Z : ThinProfile (diagram A) c) (f : c ⟶ d) (a : A.obj d) :
    a ∈ (join Z).1.app f ↔ ∃ r ∈ Z.1.app f, a ∈ r.1.app (𝟙 d) := by
  classical
  simp [join, Behavior.join, Behavior.map, inclusion]

noncomputable def multiplication (A : C ⥤ Type u) : diagram (diagram A) ⟶ diagram A where
  app _ := ↾join
  naturality _ _ _ := rfl

theorem unit_natural (θ : A ⟶ B) : θ ≫ unit B = unit A ≫ map θ := by
  ext c a
  apply Subtype.ext
  exact congrArg (fun τ => τ.app c a) (MinervaOrder.FutureEvidence.unit_natural θ)

theorem multiplication_natural (θ : A ⟶ B) :
    map (map θ) ≫ multiplication B = multiplication A ≫ map θ := by
  classical
  ext c Z
  apply Subtype.ext
  apply Behavior.ext_mem
  intro d f b
  change b ∈ (join ((map (map θ)).app c Z)).1.app f ↔
    b ∈ ((map θ).app c (join Z)).1.app f
  rw [mem_join, mem_map]
  constructor
  · rintro ⟨r, hr, hb⟩
    obtain ⟨s, hs, rfl⟩ := (mem_map (map θ) Z f r).mp hr
    obtain ⟨a, ha, same⟩ := (mem_map θ s (𝟙 d) b).mp hb
    exact ⟨a, (mem_join Z f a).mpr ⟨s, hs, ha⟩, same⟩
  · rintro ⟨a, ha, same⟩
    obtain ⟨s, hs, member⟩ := (mem_join Z f a).mp ha
    exact ⟨(map θ).app d s, (mem_map (map θ) Z f _).mpr ⟨s, hs, rfl⟩,
      (mem_map θ s (𝟙 d) b).mpr ⟨a, member, same⟩⟩

theorem join_pure {c : C} (R : ThinProfile A c) : join (pure R) = R := by
  apply Subtype.ext
  change ((Behavior.pure R).map (inclusion A)).join = R.1
  rw [Behavior.map_pure]
  exact MinervaOrder.FutureEvidence.join_pure R.1

theorem join_map_unit {c : C} (R : ThinProfile A c) :
    join ((map (unit A)).app c R) = R := by
  classical
  apply Subtype.ext
  apply Behavior.ext_mem
  intro d f a
  rw [mem_join]
  constructor
  · rintro ⟨r, hr, ha⟩
    obtain ⟨b, hb, rfl⟩ := (mem_map (unit A) R f r).mp hr
    have same : a = b := by simpa [unit, pure, Behavior.pure] using ha
    simpa [same] using hb
  · intro ha
    exact ⟨pure a, (mem_map (unit A) R f _).mpr ⟨a, ha, rfl⟩,
      Behavior.mem_pure_current a⟩

theorem join_associative {c : C} (Z : ThinProfile (diagram (diagram A)) c) :
    join ((map (multiplication A)).app c Z) = join (join Z) := by
  classical
  apply Subtype.ext
  apply Behavior.ext_mem
  intro d f a
  rw [mem_join, mem_join]
  constructor
  · rintro ⟨r, hr, ha⟩
    obtain ⟨s, hs, rfl⟩ := (mem_map (multiplication A) Z f r).mp hr
    obtain ⟨t, ht, member⟩ := (mem_join s (𝟙 d) a).mp ha
    exact ⟨t, (mem_join Z f t).mpr ⟨s, hs, ht⟩, member⟩
  · rintro ⟨t, ht, ha⟩
    obtain ⟨s, hs, member⟩ := (mem_join Z f t).mp ht
    exact ⟨join s, (mem_map (multiplication A) Z f _).mpr ⟨s, hs, rfl⟩,
      (mem_join s (𝟙 d) a).mpr ⟨t, member, ha⟩⟩

/-- The thin submonad retains the old singleton and endpoint-current union. -/
noncomputable def monad : Monad (C ⥤ Type u) where
  toFunctor := functor
  η := { app := unit, naturality := fun _ _ θ => unit_natural θ }
  μ := { app := multiplication, naturality := fun _ _ θ => multiplication_natural θ }
  assoc A := by ext c R; exact join_associative R
  left_unit A := by ext c R; exact join_pure R
  right_unit A := by ext c R; exact join_map_unit R

/-- Inclusion preserves precisely the fixed full-profile unit and multiplication. -/
noncomputable def inclusionMonadHom : monad (C := C) ⟶ MinervaOrder.FutureEvidence.monad where
  app := inclusion
  naturality _ _ _ := rfl
  app_η _ := rfl
  app_μ _ := rfl

/-- The existing displayed-value cosieve for the identity display. -/
abbrev support {c : C} (R : Behavior A c) : Cosieve c :=
  DiscardChart.valueCosieve (𝟙 A) R

theorem support_arrows {c d : C} (R : Behavior A c) (f : c ⟶ d) :
    (support R).arrows f ↔ (R.app f).Nonempty := Iff.rfl

/-- A partial value is defined on an arrow-level cosieve, with coherent values there. -/
structure PartialValue (A : C ⥤ Type u) (c : C) where
  domain : Cosieve c
  value : ∀ {d} (f : c ⟶ d), domain.arrows f → A.obj d
  naturality : ∀ {d e} (f : c ⟶ d) (g : d ⟶ e) (h : domain.arrows f),
    A.map g (value f h) = value (f ≫ g) (domain.closed g h)

namespace PartialValue

@[ext]
theorem ext {c : C} {p q : PartialValue A c} (domains : p.domain = q.domain)
    (values : ∀ d (f : c ⟶ d) (hp : p.domain.arrows f) (hq : q.domain.arrows f),
      p.value f hp = q.value f hq) : p = q := by
  cases p with
  | mk S x hx =>
    cases q with
    | mk T y hy =>
      dsimp at domains values
      subst T
      have same : @x = @y := by
        funext d f h
        exact values d f h h
      subst y
      rfl

/-- Convert compatible values to singleton-or-empty future components. -/
noncomputable def toProfile {c : C} (p : PartialValue A c) : ThinProfile A c := by
  classical
  refine ⟨⟨fun {d} f => if h : p.domain.arrows f then {p.value f h} else ∅, ?_⟩, ?_⟩
  · intro d e f g a member
    split_ifs at member with h
    · have same := Finset.mem_singleton.mp member
      subst a
      rw [dif_pos (p.domain.closed g h), p.naturality]
      exact Finset.mem_singleton_self _
    · exact absurd member (Finset.notMem_empty _)
  · intro d f
    dsimp
    split_ifs <;> simp

theorem mem_toProfile {c d : C} (p : PartialValue A c) (f : c ⟶ d) (a : A.obj d) :
    a ∈ p.toProfile.1.app f ↔ ∃ h : p.domain.arrows f, p.value f h = a := by
  classical
  change a ∈ (if h : p.domain.arrows f then {p.value f h} else ∅) ↔ _
  split_ifs with h
  · simp only [Finset.mem_singleton]
    exact ⟨fun same => ⟨h, same.symm⟩, fun ⟨_, same⟩ => same.symm⟩
  · exact ⟨fun member => absurd member (Finset.notMem_empty _), fun ⟨h', _⟩ => (h h').elim⟩

end PartialValue

/-- Thinness makes the selected partial value unique; this is mathematical data only. -/
noncomputable def toPartial {c : C} (R : ThinProfile A c) : PartialValue A c where
  domain := support R.1
  value _ h := h.choose
  naturality f g h :=
    Finset.card_le_one.mp (R.2 _ (f ≫ g)) _ (R.1.transport f g h.choose_spec) _
      ((support R.1).closed g h).choose_spec

theorem toProfile_toPartial {c : C} (R : ThinProfile A c) : (toPartial R).toProfile = R := by
  apply Subtype.ext
  apply Behavior.ext_mem
  intro d f a
  rw [PartialValue.mem_toProfile]
  constructor
  · rintro ⟨h, same⟩
    exact same ▸ h.choose_spec
  · intro member
    let h : (support R.1).arrows f := ⟨a, member⟩
    exact ⟨h, Finset.card_le_one.mp (R.2 d f) _ h.choose_spec a member⟩

theorem toPartial_toProfile {c : C} (p : PartialValue A c) : toPartial p.toProfile = p := by
  apply PartialValue.ext
  · apply Cosieve.ext
    intro d f
    constructor
    · rintro ⟨a, member⟩
      exact ((p.mem_toProfile f a).mp member).choose
    · intro h
      exact ⟨p.value f h, (p.mem_toProfile f _).mpr ⟨h, rfl⟩⟩
  · intro d f hp hq
    have member : (toPartial p.toProfile).value f hp ∈ p.toProfile.1.app f := hp.choose_spec
    obtain ⟨h, same⟩ := (p.mem_toProfile f _).mp member
    exact same.symm

/-- Complete thin profiles are exactly compatible partial values on cosieves. -/
noncomputable def partialEquiv (A : C ⥤ Type u) (c : C) :
    ThinProfile A c ≃ PartialValue A c where
  toFun := toPartial
  invFun := PartialValue.toProfile
  left_inv := toProfile_toPartial
  right_inv := toPartial_toProfile

theorem support_pure {c : C} (a : A.obj c) : support (Behavior.pure a) = Cosieve.top c := by
  apply Cosieve.ext
  intro d f
  exact ⟨fun _ => trivial, fun _ => ⟨A.map f a, (Behavior.pure_app_mem a f _).mpr rfl⟩⟩

/-- A thin partial value is total precisely when it is a return now. -/
theorem support_eq_top_iff {c : C} (R : ThinProfile A c) :
    support R.1 = Cosieve.top c ↔ ∃ a, R = pure a := by
  constructor
  · intro total
    have h : (support R.1).arrows (𝟙 c) := by rw [total]; trivial
    obtain ⟨a, member⟩ := h
    exact ⟨a, Subtype.ext (Behavior.eq_pure_of_sub R.2 member)⟩
  · rintro ⟨a, rfl⟩
    exact support_pure a

/-- The algebra action supplies a total extension of every thin partial value. -/
theorem mask_action (X : Algebra C) {c : C} (R : ThinProfile X.A c) :
    R.1 = (Behavior.pure (X.a.app c R.1)).mask (support R.1) := by
  apply Behavior.ext_mem
  intro d f a
  rw [Behavior.mem_mask]
  constructor
  · intro member
    refine ⟨⟨a, member⟩, ?_⟩
    rw [Behavior.pure_app_mem]
    have atEndpoint := X.a.naturality_apply f R.1
    change X.a.app d (R.1.restrict f) = X.A.map f (X.a.app c R.1) at atEndpoint
    rw [Behavior.restrict_eq_pure_of_sub R.2 f member, Algebra.action_pure] at atEndpoint
    exact atEndpoint
  · rintro ⟨h, member⟩
    obtain ⟨b, hb⟩ := h
    have value : X.A.map f (X.a.app c R.1) = b := by
      have natural := X.a.naturality_apply f R.1
      change X.a.app d (R.1.restrict f) = X.A.map f (X.a.app c R.1) at natural
      rw [Behavior.restrict_eq_pure_of_sub R.2 f hb, Algebra.action_pure] at natural
      exact natural.symm
    rw [Behavior.pure_app_mem] at member
    exact (member.trans value).symm ▸ hb

end Minerva.Experiments.FutureEvidence.ProfilePartialElements

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.ThinProfile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.ThinProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.diagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.diagram

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.inclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.inclusion

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.map

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.mem_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.mem_map

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.functor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.functor

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.pure

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.unit

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.join

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.mem_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.mem_join

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.multiplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.multiplication

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.unit_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.unit_natural

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.multiplication_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.multiplication_natural

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.join_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.join_pure

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.join_map_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.join_map_unit

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.join_associative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.join_associative

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.monad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.monad

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.inclusionMonadHom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.inclusionMonadHom

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.support

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.support_arrows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.support_arrows

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.PartialValue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.PartialValue

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.PartialValue.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.PartialValue.ext

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.PartialValue.toProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.PartialValue.toProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.PartialValue.mem_toProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.PartialValue.mem_toProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.toPartial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.toPartial

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.toProfile_toPartial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.toProfile_toPartial

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.toPartial_toProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.toPartial_toProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.partialEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.partialEquiv

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.support_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.support_pure

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.support_eq_top_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.support_eq_top_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.mask_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.mask_action

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.forgetTotal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.forgetTotal

/-- info: 'Minerva.Experiments.FutureEvidence.ProfilePartialElements.subIso_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfilePartialElements.subIso_unit

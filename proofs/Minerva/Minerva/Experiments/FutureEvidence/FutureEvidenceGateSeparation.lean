import Minerva.Experiments.FutureEvidence.FutureEvidencePrincipal
import MinervaOrder.FutureEvidenceDiscardChart

/-!
# Future separation for a fixed display

 Theorem C characterizes when thinness at a set of gate worlds suffices
for safety for one display. If a competitor has no separating gate future,
adjoining its principal profile to the whole displayed return witnesses the
failure of safety. Finite outgoing arrows suffice to form that principal
profile, including when there are parallel arrows.

Same-gate closure uses the ordinary profile operations. The closure and the
separation arguments work for arbitrary sets of gate worlds, including
the upward-closed gates in the report.
-/

namespace Minerva.Experiments.FutureEvidence.GateSeparation

open CategoryTheory
open MinervaOrder.FutureEvidence
open DiscardChart

universe u

variable {C : Type u} [Category.{u} C] {A B X : C ⥤ Type u} {U V : Set C}

/-- Only rows at targets in the gate are required to be thin. -/
def GateThin (U : Set C) {c : C} (R : Behavior A c) : Prop :=
  ∀ (d : C) (f : c ⟶ d), d ∈ U → (R.app f).card ≤ 1

theorem GateThin.of_thin {c : C} {R : Behavior A c} (hR : Thin R) : GateThin U R :=
  fun d f _ => hR d f

theorem GateThin.mono {c : C} {R : Behavior A c} (hR : GateThin U R) (hVU : V ⊆ U) :
    GateThin V R :=
  fun d f hd => hR d f (hVU hd)

theorem GateThin.of_included {c : C} {R S : Behavior A c} (hR : GateThin U R)
    (hSR : S.Included R) : GateThin U S :=
  fun d f hd => (Finset.card_le_card (hSR d f)).trans (hR d f hd)

theorem GateThin.restrict {c d : C} {R : Behavior A c} (hR : GateThin U R) (f : c ⟶ d) :
    GateThin U (R.restrict f) :=
  fun e g he => hR e (f ≫ g) he

theorem GateThin.pure {c : C} (a : A.obj c) : GateThin U (Behavior.pure a) :=
  GateThin.of_thin (thin_pure a)

theorem GateThin.map {c : C} {R : Behavior A c} (hR : GateThin U R) (k : A ⟶ B) :
    GateThin U (R.map k) := by
  intro d f hd
  rw [Finset.card_le_one]
  have unique := Finset.card_le_one.mp (hR d f hd)
  intro b hb b' hb'
  obtain ⟨a, ha, rfl⟩ := (CurrentGenerated.mem_map_iff k R f b).mp hb
  obtain ⟨a', ha', rfl⟩ := (CurrentGenerated.mem_map_iff k R f b').mp hb'
  exact congrArg (k.app d) (unique a ha a' ha')

theorem GateThin.join {c : C} {Z : Behavior (diagram A) c} (hZ : GateThin U Z)
    (inner : ∀ (d : C) (f : c ⟶ d) (R : Behavior A d), R ∈ Z.app f → GateThin U R) :
    GateThin U Z.join := by
  intro d f hd
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨R, hR, ha⟩ := (CurrentGenerated.mem_join_iff Z f a).mp ha
  obtain ⟨S, hS, hb⟩ := (CurrentGenerated.mem_join_iff Z f b).mp hb
  have same := Finset.card_le_one.mp (hZ d f hd) R hR S hS
  subst S
  exact Finset.card_le_one.mp (inner d f R hR d (𝟙 d) hd) a ha b hb

/-- Every natural kernel with same-gate-thin values preserves the gate under ordinary bind. -/
theorem GateThin.bind {c : C} {R : Behavior A c} (hR : GateThin U R) (k : A ⟶ diagram B)
    (hk : ∀ (d : C) (a : A.obj d), GateThin U (k.app d a)) :
    GateThin U ((Safety.kleisli k).app c R) := by
  rw [Safety.kleisli_apply]
  apply (hR.map k).join
  intro d f S hS
  obtain ⟨a, _, rfl⟩ := (CurrentGenerated.mem_map_iff k R f S).mp hS
  exact hk d a

/-- A gate separates displayed values when every unequal competitor remains unequal at
some gate future of the comparison. -/
def Separates (U : Set C) (π : X ⟶ A) : Prop :=
  ∀ (c : C) (x : X.obj c) (d : C) (f : c ⟶ d) (a : A.obj d),
    a ≠ A.map f (π.app c x) →
    ∃ (e : C) (g : d ⟶ e), e ∈ U ∧ A.map g a ≠ A.map (f ≫ g) (π.app c x)

/-- The visible worlds are exactly the worlds where the display has a witness. -/
def visibility (X : C ⥤ Type u) : Set C :=
  { c | Nonempty (X.obj c) }

theorem visibility_upward (X : C ⥤ Type u) {c d : C} (f : c ⟶ d)
    (hc : c ∈ visibility X) : d ∈ visibility X := by
  obtain ⟨x⟩ := hc
  exact ⟨X.map f x⟩

theorem separates_visibility (π : X ⟶ A) : Separates (visibility X) π := by
  intro c x d f a different
  refine ⟨d, 𝟙 d, ⟨X.map f x⟩, ?_⟩
  simpa only [Functor.map_id_apply, Category.comp_id] using different

/-- Persistence carries both the displayed value and any competitor to the separating
gate future, where a thin row forces equality. -/
theorem safe_of_separates {π : X ⟶ A} (hsep : Separates U π)
    {c : C} {R : Behavior A c} (hR : GateThin U R) : Safe π R := by
  intro d f x hx
  apply Behavior.ext_mem
  intro e g a
  rw [Behavior.pure_app_mem]
  constructor
  · intro ha
    by_contra different
    obtain ⟨t, k, ht, separated⟩ := hsep d x e g a different
    have unique := Finset.card_le_one.mp (hR t ((f ≫ g) ≫ k) ht)
    have displayed := R.transport f (g ≫ k) hx
    rw [← Category.assoc] at displayed
    exact separated (unique _ (R.transport (f ≫ g) k ha) _ displayed)
  · rintro rfl
    exact R.transport f g hx

/-- When separation fails, adjoining the competitor's entire future cone to the
displayed return preserves gate thinness and changes that return. -/
theorem separates_of_all_safe [FiniteFutures C] {π : X ⟶ A}
    (safe : ∀ (c : C) (R : Behavior A c), GateThin U R → Safe π R) : Separates U π := by
  intro c x d f a different
  by_contra noSeparator
  let ret : Behavior A c := Behavior.pure (π.app c x)
  let extra : Behavior A c := Behavior.principal f a
  let R := ret.union extra
  have gateRows (e : C) (g : c ⟶ e) (he : e ∈ U) : R.app g = ret.app g := by
    ext b
    rw [CurrentGenerated.mem_union_iff]
    refine ⟨?_, Or.inl⟩
    rintro (hb | hb)
    · exact hb
    · obtain ⟨k, rfl, rfl⟩ := (Behavior.mem_principal f a g b).mp hb
      apply (Behavior.pure_app_mem _ _ _).mpr
      by_contra separated
      exact noSeparator ⟨e, k, he, separated⟩
  have hThin : GateThin U R := by
    intro e g he
    rw [gateRows e g he]
    exact thin_pure (π.app c x) e g
  have hx : π.app c x ∈ R.app (𝟙 c) :=
    (CurrentGenerated.mem_union_iff ret extra _ _).mpr
      (Or.inl ((Behavior.pure_app_mem _ _ _).mpr (A.map_id_apply c _).symm))
  have ha : a ∈ R.app f :=
    (CurrentGenerated.mem_union_iff ret extra f a).mpr
      (Or.inr ((Behavior.mem_principal f a f a).mpr
        ⟨𝟙 d, Category.comp_id f, A.map_id_apply d a⟩))
  rw [(safe c R hThin).eq_pure x hx] at ha
  exact different ((Behavior.pure_app_mem _ _ _).mp ha)

theorem all_gateThin_safe_iff_separates [FiniteFutures C] (π : X ⟶ A) :
    (∀ (c : C) (R : Behavior A c), GateThin U R → Safe π R) ↔ Separates U π :=
  ⟨separates_of_all_safe, fun h _ _ hR => safe_of_separates h hR⟩

end Minerva.Experiments.FutureEvidence.GateSeparation

/-- info: 'Minerva.Experiments.FutureEvidence.GateSeparation.GateThin.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSeparation.GateThin.restrict

/-- info: 'Minerva.Experiments.FutureEvidence.GateSeparation.GateThin.pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSeparation.GateThin.pure

/-- info: 'Minerva.Experiments.FutureEvidence.GateSeparation.GateThin.map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSeparation.GateThin.map

/-- info: 'Minerva.Experiments.FutureEvidence.GateSeparation.GateThin.join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSeparation.GateThin.join

/-- info: 'Minerva.Experiments.FutureEvidence.GateSeparation.GateThin.bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSeparation.GateThin.bind

/-- info: 'Minerva.Experiments.FutureEvidence.GateSeparation.safe_of_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSeparation.safe_of_separates

/-- info: 'Minerva.Experiments.FutureEvidence.GateSeparation.separates_of_all_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSeparation.separates_of_all_safe

/-- info: 'Minerva.Experiments.FutureEvidence.GateSeparation.all_gateThin_safe_iff_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSeparation.all_gateThin_safe_iff_separates

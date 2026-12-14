import MinervaOrder.FutureEvidenceSubsingleton
import MinervaOrder.FutureEvidenceLateAggregate

/-!
# Delayed singletons

A value can be born after the current world. Let `fe : c ⟶ d` be an epimorphism and `v` a
value at `d`. The delayed singleton `delayed fe v` holds, at an arrow `f` out of `c`, the
transport `B.map k v` for the unique `k` with `fe ≫ k = f`, and nothing when no such `k`
exists (`mem_delayed`). It has subsingleton support (`delayed_sub`) and restricts to the unit
profile of `v` along `fe` (`delayed_restrict`). Its current component is empty unless `fe` is
an isomorphism (`isIso_of_delayed_inhabited`, `delayed_current_empty`). So before an
isomorphism it is thin with an empty current component: a delayed thin profile in the sense of
`FutureEvidenceDiscardChart`. Value
transport moves the born value (`delayed_map`). With `fe` the arrow into a late world, it is
the late profile of `FutureEvidenceLateAggregate` (`LateWorld.late_eq_delayed`). Thinness after
the late world makes that arrow epi (`LateWorld.epi_from`).

The union of two delayed singletons has subsingleton support exactly when the two values agree
on every common future of the two birth arrows (`union_delayed_sub_iff`). Two births with no
common future meet this condition (`union_delayed_sub_of_disjoint`).

Cutting a delayed singleton to a cosieve leaves it unchanged exactly when the cosieve holds the
birth arrow (`delayed_mask_eq_iff`, D11 intake).

This module states the delayed singleton: the birth of a value along a restoration
arrow.

Boundary: `delayed` requires `[Epi fe]`. Without the premise, two factorizations of one arrow
can carry two different values; the module defines no profile in that case. The component
`delayedSet` uses a classical choice of the factorization, and the premise makes the choice
irrelevant (`mem_delayedSet`). The union criterion concerns denotations; no restoration
protocol is stated.

Placement. This module extends the existing FutureEvidence family and adds no new family to
the flat `MinervaOrder` tree. It is a leaf after `FutureEvidenceSubsingleton` and
`FutureEvidenceLateAggregate`. Its declarations extend the shared namespace
`MinervaOrder.FutureEvidence` and its `LateWorld` namespace.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {B D : C ⥤ Type u}

open Classical in
/-- The component at `f`: the transported value when `f` factors through `fe`, and nothing
otherwise. -/
noncomputable def delayedSet {c d : C} (fe : c ⟶ d) (v : B.obj d) {e : C} (f : c ⟶ e) :
    Finset (B.obj e) :=
  if factor : ∃ k : d ⟶ e, fe ≫ k = f then {B.map factor.choose v} else ∅

/-- Membership is a factorization through the birth arrow. -/
theorem mem_delayedSet {c d : C} (fe : c ⟶ d) [Epi fe] (v : B.obj d) {e : C} (f : c ⟶ e)
    (b : B.obj e) : b ∈ delayedSet fe v f ↔ ∃ k : d ⟶ e, fe ≫ k = f ∧ B.map k v = b := by
  unfold delayedSet
  split
  · rename_i factor
    rw [Finset.mem_singleton]
    constructor
    · intro same
      exact ⟨factor.choose, factor.choose_spec, same.symm⟩
    · rintro ⟨k, fac, rfl⟩
      rw [(cancel_epi fe).mp (fac.trans factor.choose_spec.symm)]
  · rename_i unfactored
    constructor
    · intro member
      exact absurd member (Finset.notMem_empty b)
    · rintro ⟨k, fac, -⟩
      exact absurd ⟨k, fac⟩ unfactored

/-- The delayed singleton of `v` born along the epimorphism `fe`. -/
noncomputable def delayed {c d : C} (fe : c ⟶ d) [Epi fe] (v : B.obj d) : Behavior B c where
  app f := delayedSet fe v f
  transport := by
    intro e e' f g b member
    obtain ⟨k, fac, rfl⟩ := (mem_delayedSet fe v f b).mp member
    exact (mem_delayedSet fe v (f ≫ g) _).mpr
      ⟨k ≫ g, by rw [← Category.assoc, fac], B.map_comp_apply k g v⟩

variable {c d : C} (fe : c ⟶ d) [Epi fe]

theorem mem_delayed (v : B.obj d) {e : C} (f : c ⟶ e) (b : B.obj e) :
    b ∈ (delayed fe v).app f ↔ ∃ k : d ⟶ e, fe ≫ k = f ∧ B.map k v = b :=
  mem_delayedSet fe v f b

/-- At an arrow that factors through the birth arrow the component is the transported value. -/
theorem delayed_app_comp (v : B.obj d) {e : C} (k : d ⟶ e) :
    (delayed fe v).app (fe ≫ k) = {B.map k v} := by
  ext b
  rw [mem_delayed, Finset.mem_singleton]
  constructor
  · rintro ⟨k', fac, rfl⟩
    rw [(cancel_epi fe).mp fac]
  · rintro rfl
    exact ⟨k, rfl, rfl⟩

/-- At an arrow that does not factor through the birth arrow the component is empty. -/
theorem delayed_app_of_not_factor (v : B.obj d) {e : C} (f : c ⟶ e)
    (unfactored : ¬ ∃ k : d ⟶ e, fe ≫ k = f) : (delayed fe v).app f = ∅ := by
  ext b
  rw [mem_delayed]
  constructor
  · rintro ⟨k, fac, -⟩
    exact absurd ⟨k, fac⟩ unfactored
  · intro member
    exact absurd member (Finset.notMem_empty b)

/-- Along the birth arrow the delayed singleton restricts to the unit profile. -/
theorem delayed_restrict (v : B.obj d) : (delayed fe v).restrict fe = Behavior.pure v :=
  Behavior.ext fun _ k => delayed_app_comp fe v k

/-- Each factorization of the birth arrow restricts to the unit profile of the transport. -/
theorem delayed_restrict_comp (v : B.obj d) {e : C} (k : d ⟶ e) :
    (delayed fe v).restrict (fe ≫ k) = Behavior.pure (B.map k v) := by
  rw [← Behavior.restrict_comp, delayed_restrict, Behavior.restrict_pure]

/-- A delayed singleton has subsingleton support. -/
theorem delayed_sub (v : B.obj d) : (delayed fe v).Sub := by
  intro e f
  by_cases factor : ∃ k : d ⟶ e, fe ≫ k = f
  · obtain ⟨k, rfl⟩ := factor
    rw [delayed_app_comp, Finset.card_singleton]
  · rw [delayed_app_of_not_factor fe v f factor, Finset.card_empty]
    exact Nat.zero_le 1

/-- A current value forces the birth arrow to be an isomorphism: a factorization of the
identity makes the epimorphism split mono. -/
theorem isIso_of_delayed_inhabited (v : B.obj d) (inhabited : (delayed fe v).Inhabited) :
    IsIso fe := by
  obtain ⟨b, member⟩ := inhabited
  obtain ⟨k, fac, -⟩ := (mem_delayed fe v (𝟙 c) b).mp member
  haveI : IsSplitMono fe := IsSplitMono.mk' ⟨k, fac⟩
  exact isIso_of_epi_of_isSplitMono fe

/-- Before an isomorphism the current component is empty. -/
theorem delayed_current_empty (v : B.obj d) (late : ¬ IsIso fe) :
    (delayed fe v).app (𝟙 c) = ∅ := by
  by_contra nonempty
  exact late (isIso_of_delayed_inhabited fe v (Finset.nonempty_iff_ne_empty.mpr nonempty))

/-- Along an isomorphism the delayed singleton is the unit profile of the transported value. -/
theorem delayed_of_isIso [IsIso fe] (v : B.obj d) :
    delayed fe v = Behavior.pure (B.map (inv fe) v) := by
  apply Behavior.eq_pure_of_sub (delayed_sub fe v)
  rw [mem_delayed]
  exact ⟨inv fe, IsIso.hom_inv_id fe, rfl⟩

/-- A birth along the identity is the unit profile. -/
theorem delayed_id (v : B.obj c) : delayed (𝟙 c) v = Behavior.pure v := by
  rw [delayed_of_isIso, IsIso.inv_id, B.map_id_apply]

/-- Value transport moves the born value. -/
theorem delayed_map (θ : B ⟶ D) (v : B.obj d) :
    (delayed fe v).map θ = delayed fe (θ.app d v) := by
  classical
  apply Behavior.ext
  intro e f
  ext y
  change y ∈ ((delayed fe v).app f).image (θ.app e) ↔ _
  rw [Finset.mem_image, mem_delayed]
  constructor
  · rintro ⟨b, member, rfl⟩
    obtain ⟨k, fac, rfl⟩ := (mem_delayed fe v f b).mp member
    exact ⟨k, fac, (θ.naturality_apply k v).symm⟩
  · rintro ⟨k, fac, rfl⟩
    exact ⟨B.map k v, (mem_delayed fe v f _).mpr ⟨k, fac, rfl⟩, θ.naturality_apply k v⟩

/-- The two values of two delayed singletons agree on every common future of the two birth
arrows. -/
def BirthsAgree {d₁ d₂ : C} (f₁ : c ⟶ d₁) (f₂ : c ⟶ d₂) (v₁ : B.obj d₁) (v₂ : B.obj d₂) : Prop :=
  ∀ (e : C) (k₁ : d₁ ⟶ e) (k₂ : d₂ ⟶ e), f₁ ≫ k₁ = f₂ ≫ k₂ → B.map k₁ v₁ = B.map k₂ v₂

/-- The union criterion: two delayed singletons have a subsingleton union exactly when their
values agree on every common future. -/
theorem union_delayed_sub_iff {d₁ d₂ : C} (f₁ : c ⟶ d₁) [Epi f₁] (f₂ : c ⟶ d₂) [Epi f₂]
    (v₁ : B.obj d₁) (v₂ : B.obj d₂) :
    ((delayed f₁ v₁).union (delayed f₂ v₂)).Sub ↔ BirthsAgree f₁ f₂ v₁ v₂ := by
  classical
  constructor
  · intro sub e k₁ k₂ same
    have first : B.map k₁ v₁ ∈ ((delayed f₁ v₁).union (delayed f₂ v₂)).app (f₁ ≫ k₁) :=
      Finset.mem_union_left _ ((mem_delayed f₁ v₁ _ _).mpr ⟨k₁, rfl, rfl⟩)
    have second : B.map k₂ v₂ ∈ ((delayed f₁ v₁).union (delayed f₂ v₂)).app (f₁ ≫ k₁) :=
      Finset.mem_union_right _ ((mem_delayed f₂ v₂ _ _).mpr ⟨k₂, same.symm, rfl⟩)
    exact Finset.card_le_one.mp (sub e (f₁ ≫ k₁)) _ first _ second
  · intro agree e f
    apply Finset.card_le_one.mpr
    intro a ha b hb
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact Finset.card_le_one.mp (delayed_sub f₁ v₁ e f) a ha b hb
    · obtain ⟨k₁, fac₁, rfl⟩ := (mem_delayed f₁ v₁ f a).mp ha
      obtain ⟨k₂, fac₂, rfl⟩ := (mem_delayed f₂ v₂ f b).mp hb
      exact agree e k₁ k₂ (fac₁.trans fac₂.symm)
    · obtain ⟨k₂, fac₂, rfl⟩ := (mem_delayed f₂ v₂ f a).mp ha
      obtain ⟨k₁, fac₁, rfl⟩ := (mem_delayed f₁ v₁ f b).mp hb
      exact (agree e k₁ k₂ (fac₁.trans fac₂.symm)).symm
    · exact Finset.card_le_one.mp (delayed_sub f₂ v₂ e f) a ha b hb

/-- Two births with no common future have a subsingleton union. -/
theorem union_delayed_sub_of_disjoint {d₁ d₂ : C} (f₁ : c ⟶ d₁) [Epi f₁] (f₂ : c ⟶ d₂)
    [Epi f₂] (v₁ : B.obj d₁) (v₂ : B.obj d₂)
    (disjoint : ∀ (e : C) (k₁ : d₁ ⟶ e) (k₂ : d₂ ⟶ e), f₁ ≫ k₁ ≠ f₂ ≫ k₂) :
    ((delayed f₁ v₁).union (delayed f₂ v₂)).Sub :=
  (union_delayed_sub_iff f₁ f₂ v₁ v₂).mpr fun e k₁ k₂ same => absurd same (disjoint e k₁ k₂)

/-- D11: cutting a delayed singleton to a cosieve leaves it unchanged exactly when the cosieve
holds the birth arrow. -/
theorem delayed_mask_eq_iff (S : Cosieve c) (v : B.obj d) :
    (delayed fe v).mask S = delayed fe v ↔ S.arrows fe := by
  constructor
  · intro same
    have born : v ∈ (delayed fe v).app fe :=
      (mem_delayed fe v fe v).mpr ⟨𝟙 d, Category.comp_id fe, by simp⟩
    rw [← same, Behavior.mem_mask] at born
    exact born.1
  · intro birth
    apply Behavior.ext_mem
    intro e f b
    rw [Behavior.mem_mask]
    refine ⟨fun member => member.2, fun member => ⟨?_, member⟩⟩
    obtain ⟨k, rfl, -⟩ := (mem_delayed fe v f b).mp member
    exact S.closed k birth

namespace LateWorld

variable {w : C} (W : LateWorld w)

/-- Thinness after the late world makes each arrow into it an epimorphism. -/
theorem epi_from (c : C) : Epi (W.terminal.from c) :=
  ⟨fun g h _ => W.thin g g h⟩

/-- The late profile is the delayed singleton born along the arrow into the late world. -/
theorem late_eq_delayed (B : C ⥤ Type u) (c : C) (q : B.obj w) :
    W.late B c q = @delayed C _ B c w (W.terminal.from c) (W.epi_from c) q := by
  haveI := W.epi_from c
  apply Behavior.ext
  intro e h
  ext b
  rw [mem_late, mem_delayed]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, W.thin k _ _, rfl⟩
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, rfl⟩

end LateWorld

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.delayedSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayedSet

/-- info: 'MinervaOrder.FutureEvidence.mem_delayedSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.mem_delayedSet

/-- info: 'MinervaOrder.FutureEvidence.delayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayed

/-- info: 'MinervaOrder.FutureEvidence.mem_delayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.mem_delayed

/-- info: 'MinervaOrder.FutureEvidence.delayed_app_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayed_app_comp

/-- info: 'MinervaOrder.FutureEvidence.delayed_app_of_not_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayed_app_of_not_factor

/-- info: 'MinervaOrder.FutureEvidence.delayed_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayed_restrict

/-- info: 'MinervaOrder.FutureEvidence.delayed_restrict_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayed_restrict_comp

/-- info: 'MinervaOrder.FutureEvidence.delayed_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayed_sub

/-- info: 'MinervaOrder.FutureEvidence.isIso_of_delayed_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.isIso_of_delayed_inhabited

/-- info: 'MinervaOrder.FutureEvidence.delayed_current_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayed_current_empty

/-- info: 'MinervaOrder.FutureEvidence.delayed_of_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayed_of_isIso

/-- info: 'MinervaOrder.FutureEvidence.delayed_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayed_id

/-- info: 'MinervaOrder.FutureEvidence.delayed_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayed_map

/-- info: 'MinervaOrder.FutureEvidence.BirthsAgree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BirthsAgree

/-- info: 'MinervaOrder.FutureEvidence.union_delayed_sub_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.union_delayed_sub_iff

/-- info: 'MinervaOrder.FutureEvidence.union_delayed_sub_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.union_delayed_sub_of_disjoint

/-- info: 'MinervaOrder.FutureEvidence.delayed_mask_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayed_mask_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.epi_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.epi_from

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.late_eq_delayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.late_eq_delayed

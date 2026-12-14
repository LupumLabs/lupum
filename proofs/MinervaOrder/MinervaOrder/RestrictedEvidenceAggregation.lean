import MinervaOrder.RestrictedEvidence
import Mathlib.Data.Finset.Union
import Mathlib.CategoryTheory.Category.Preorder

namespace MinervaOrder.RestrictedEvidence

open CategoryTheory FunctorToTypesSlice

universe u v w

variable {C : Type u} [Category.{v} C] {D E : C ⥤ Type w}

/-- Exact finite predecessor propagation; executable enumeration is separate. -/
noncomputable def propagate (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    {s t : C} (f : s ⟶ t) (h : ∀ x : D.obj s, Finset (B.obj ⟨s, x⟩))
    (d : D.obj t) : Finset (B.obj ⟨t, d⟩) := by
  classical
  exact (hD f d).toFinset.attach.biUnion fun x =>
    (h x.1).image (B.map (CategoryOfElements.homMk ⟨s, x.1⟩ ⟨t, d⟩ f
      ((hD f d).mem_toFinset.mp x.2)))

theorem mem_propagate (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    {s t : C} (f : s ⟶ t) (h : ∀ x : D.obj s, Finset (B.obj ⟨s, x⟩))
    (d : D.obj t) (b : B.obj ⟨t, d⟩) :
    b ∈ propagate hD B f h d ↔
      ∃ x, ∃ hx : D.map f x = d, ∃ a ∈ h x,
        B.map (CategoryOfElements.homMk ⟨s, x⟩ ⟨t, d⟩ f hx) a = b := by
  classical
  simp only [propagate, Finset.mem_biUnion, Finset.mem_attach, Finset.mem_image,
    true_and, Subtype.exists]
  constructor
  · rintro ⟨x, hx, a, ha, he⟩
    exact ⟨x, (hD f d).mem_toFinset.mp hx, a, ha, he⟩
  · rintro ⟨x, hx, a, ha, he⟩
    exact ⟨x, (hD f d).mem_toFinset.mpr hx, a, ha, he⟩

theorem propagate_reindex_of_lifts (hD : FiniteTransport D) (hE : FiniteTransport E)
    (θ : D ⟶ E) (B : E.Elements ⥤ Type w)
    {s t : C} (f : s ⟶ t) (lifts : LiftsAlong θ f)
    (h : ∀ y : E.obj s, Finset (B.obj ⟨s, y⟩))
    (d : D.obj t) :
    propagate hD (reindex θ B) f (fun x => h (θ.app s x)) d =
      propagate hE B f h (θ.app t d) := by
  classical
  ext b
  constructor
  · intro hb
    obtain ⟨x, hx, a, ha, he⟩ := (mem_propagate hD (reindex θ B) f
      (fun x => h (θ.app s x)) d b).1 hb
    apply (mem_propagate hE B f h (θ.app t d) b).2
    refine ⟨θ.app s x, ?_, a, ha, he⟩
    rw [← θ.naturality_apply, hx]
  · intro hb
    obtain ⟨y, hy, a, ha, he⟩ := (mem_propagate hE B f h (θ.app t d) b).1 hb
    obtain ⟨x, hx, hθ⟩ := lifts d y hy
    subst y
    exact (mem_propagate hD (reindex θ B) f
      (fun x => h (θ.app s x)) d b).2 ⟨x, hx, a, ha, he⟩

theorem propagate_reindex (hD : FiniteTransport D) (hE : FiniteTransport E)
    (θ : Substitution D E) (B : E.Elements ⥤ Type w)
    {s t : C} (f : s ⟶ t) (h : ∀ y : E.obj s, Finset (B.obj ⟨s, y⟩))
    (d : D.obj t) :
    propagate hD (reindex θ.map B) f (fun x => h (θ.map.app s x)) d =
      propagate hE B f h (θ.map.app t d) :=
  propagate_reindex_of_lifts hD hE θ.map B f (θ.lifts f) h d

/-- Token branches already distinguish every missing predecessor. -/
theorem lifts_iff_propagate_reindex (hD : FiniteTransport D) (hE : FiniteTransport E)
    (θ : D ⟶ E) :
    Lifts θ ↔ ∀ {s t : C} (f : s ⟶ t) (h : E.obj s → Finset PUnit.{w + 1})
      (d : D.obj t),
      propagate hD (reindex θ ((Functor.const E.Elements).obj PUnit)) f
          (fun x => h (θ.app s x)) d =
        propagate hE ((Functor.const E.Elements).obj PUnit) f h (θ.app t d) := by
  classical
  constructor
  · intro h s t f branch d
    exact propagate_reindex hD hE ⟨θ, h⟩
      ((Functor.const E.Elements).obj PUnit) f branch d
  · intro he s t f d y hy
    let B : E.Elements ⥤ Type w := (Functor.const E.Elements).obj PUnit
    let branch : E.obj s → Finset PUnit.{w + 1} :=
      fun z => if z = y then {PUnit.unit} else ∅
    have hb : PUnit.unit ∈ propagate hE B f branch (θ.app t d) :=
      (mem_propagate hE B f branch (θ.app t d) PUnit.unit).2
        ⟨y, hy, PUnit.unit, by
          change PUnit.unit ∈ (if y = y then {PUnit.unit} else ∅)
          rw [if_pos rfl]
          exact Finset.mem_singleton_self _, rfl⟩
    have hsource : PUnit.unit ∈ propagate hD (reindex θ B) f
        (fun x => branch (θ.app s x)) d := by
      rw [he f branch d]
      exact hb
    obtain ⟨x, hx, a, ha, _⟩ := (mem_propagate hD (reindex θ B) f
      (fun x => branch (θ.app s x)) d PUnit.unit).1 hsource
    refine ⟨x, hx, ?_⟩
    by_contra hxy
    have ha' : (a : PUnit.{w + 1}) ∈ branch (θ.app s x) := ha
    rw [show branch (θ.app s x) = ∅ from if_neg hxy] at ha'
    exact Finset.notMem_empty a ha'

theorem propagate_id (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    (s : C) (h : ∀ x : D.obj s, Finset (B.obj ⟨s, x⟩)) (d : D.obj s) :
    propagate hD B (𝟙 s) h d = h d := by
  classical
  ext b
  rw [mem_propagate]
  constructor
  · rintro ⟨x, hx, a, ha, he⟩
    rw [D.map_id_apply] at hx
    subst x
    have he' : a = b := (B.map_id_apply (⟨s, d⟩ : D.Elements) a).symm.trans he
    exact he' ▸ ha
  · intro hb
    exact ⟨d, D.map_id_apply s d, b, hb, B.map_id_apply ⟨s, d⟩ b⟩

theorem propagate_constant (X Y : Type w) {s t : C} (f : s ⟶ t)
    (h : X → Finset Y) (d : X) :
    propagate (finite_constant X) ((Functor.const _).obj Y) f h d = h d := by
  classical
  ext b
  rw [mem_propagate]
  constructor
  · rintro ⟨x, hx, a, ha, he⟩
    change x = d at hx
    change a = b at he
    subst x
    exact he ▸ ha
  · intro hb
    exact ⟨d, rfl, b, hb, rfl⟩

theorem propagate_comp (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    {s t r : C} (f : s ⟶ t) (g : t ⟶ r)
    (h : ∀ x : D.obj s, Finset (B.obj ⟨s, x⟩)) (d : D.obj r) :
    propagate hD B g (propagate hD B f h) d = propagate hD B (f ≫ g) h d := by
  classical
  ext b
  rw [mem_propagate, mem_propagate]
  constructor
  · rintro ⟨y, hy, a, ha, he⟩
    obtain ⟨x, hx, z, hz, hza⟩ := (mem_propagate hD B f h y a).1 ha
    refine ⟨x, ?_, z, hz, ?_⟩
    · rw [D.map_comp_apply, hx, hy]
    · subst a
      rw [← B.map_comp_apply] at he
      exact he
  · rintro ⟨x, hx, a, ha, he⟩
    let source : D.Elements := ⟨s, x⟩
    let target : D.Elements := ⟨t, D.map f x⟩
    let first : source ⟶ target :=
      CategoryOfElements.homMk _ _ f rfl
    have second : D.map g (D.map f x) = d := by rwa [← D.map_comp_apply]
    refine ⟨D.map f x, second, B.map first a, ?_, ?_⟩
    · exact (mem_propagate hD B f h _ _).2 ⟨x, rfl, a, ha, rfl⟩
    · rw [← B.map_comp_apply]
      exact he

/-- Base change in the extended context retains the exact first-stage witness. -/
theorem propagate_extension_reindex (hD : FiniteTransport D) (hE : FiniteTransport E)
    (θ : Substitution D E) (B : E.Elements ⥤ Type w) (hB : FiniteTransport B)
    (F : (totalFunctor B).Elements ⥤ Type w) {s t : C} (f : s ⟶ t)
    (h : ∀ y : (totalFunctor B).obj s, Finset (F.obj ⟨s, y⟩))
    (d : (totalFunctor (reindex θ.map B)).obj t) :
    propagate (finite_total hD (reindex θ.map B) (finite_reindex θ.map B hB))
        (reindex (extensionMap θ.map B) F) f
        (fun x => h ((extensionMap θ.map B).app s x)) d =
      propagate (finite_total hE B hB) F f h ((extensionMap θ.map B).app t d) :=
  propagate_reindex _ _ (θ.extend B) F f h d

namespace Worlds

variable {A : Type u} {Δ Θ : Finset A ⥤ Type w}

noncomputable def aggregate (hΔ : FiniteTransport Δ) (B : Δ.Elements ⥤ Type w)
    (branch : ∀ a, ∀ x : Δ.obj {a}, Finset (B.obj ⟨{a}, x⟩))
    (T : Finset A) (d : Δ.obj T) : Finset (B.obj ⟨T, d⟩) := by
  classical
  exact T.attach.biUnion fun a => propagate hΔ B
    (homOfLE (Finset.singleton_subset_iff.mpr a.2)) (branch a.1) d

theorem mem_aggregate (hΔ : FiniteTransport Δ) (B : Δ.Elements ⥤ Type w)
    (branch : ∀ a, ∀ x : Δ.obj {a}, Finset (B.obj ⟨{a}, x⟩))
    (T : Finset A) (d : Δ.obj T) (b : B.obj ⟨T, d⟩) :
    b ∈ aggregate hΔ B branch T d ↔ ∃ a, ∃ ha : a ∈ T,
      b ∈ propagate hΔ B (homOfLE (Finset.singleton_subset_iff.mpr ha)) (branch a) d := by
  classical
  simp only [aggregate, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]

theorem aggregate_empty (hΔ : FiniteTransport Δ) (B : Δ.Elements ⥤ Type w)
    (branch : ∀ a, ∀ x : Δ.obj {a}, Finset (B.obj ⟨{a}, x⟩)) (d : Δ.obj ∅) :
    aggregate hΔ B branch ∅ d = ∅ := by
  classical
  ext b
  simp [mem_aggregate]

theorem aggregate_singleton (hΔ : FiniteTransport Δ) (B : Δ.Elements ⥤ Type w)
    (branch : ∀ a, ∀ x : Δ.obj {a}, Finset (B.obj ⟨{a}, x⟩))
    (a : A) (d : Δ.obj {a}) : aggregate hΔ B branch {a} d = branch a d := by
  classical
  ext b
  rw [mem_aggregate]
  constructor
  · rintro ⟨a', ha, hb⟩
    rw [Finset.mem_singleton] at ha
    subst a'
    exact (propagate_id hΔ B {a} (branch a) d) ▸ hb
  · intro hb
    refine ⟨a, Finset.mem_singleton_self a, ?_⟩
    exact (propagate_id hΔ B {a} (branch a) d).symm ▸ hb

theorem aggregate_constant (X Y : Type w) (branch : A → X → Finset Y)
    (T : Finset A) (d : X) [DecidableEq Y] :
    aggregate (finite_constant X) ((Functor.const _).obj Y) branch T d =
      T.biUnion (fun a => branch a d) := by
  ext b
  change Y at b
  rw [mem_aggregate]
  simp only [propagate_constant]
  change (∃ a, ∃ _ : a ∈ T, b ∈ branch a d) ↔ b ∈ T.biUnion (fun a => branch a d)
  constructor
  · rintro ⟨a, ha, hb⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, hb⟩
  · intro hb
    obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.mp hb
    exact ⟨a, ha, hb⟩

theorem aggregate_reindex (hΘ : FiniteTransport Θ) (hΔ : FiniteTransport Δ)
    (θ : Substitution Θ Δ) (B : Δ.Elements ⥤ Type w)
    (branch : ∀ a, ∀ x : Δ.obj {a}, Finset (B.obj ⟨{a}, x⟩))
    (T : Finset A) (d : Θ.obj T) :
    aggregate hΘ (reindex θ.map B) (fun a x => branch a (θ.map.app {a} x)) T d =
      aggregate hΔ B branch T (θ.map.app T d) := by
  classical
  unfold aggregate
  apply Finset.biUnion_congr rfl
  intro a _
  exact propagate_reindex hΘ hΔ θ B _ (branch a.1) d

theorem aggregate_lax (hΔ : FiniteTransport Δ) (B : Δ.Elements ⥤ Type w)
    (branch : ∀ a, ∀ x : Δ.obj {a}, Finset (B.obj ⟨{a}, x⟩))
    {s t : Δ.Elements} (f : s ⟶ t)
    (b : B.obj s) (hb : b ∈ aggregate hΔ B branch s.1 s.2) :
    B.map f b ∈ aggregate hΔ B branch t.1 t.2 := by
  rcases s with ⟨S, d⟩
  rcases t with ⟨T, e⟩
  obtain ⟨a, ha, hab⟩ := (mem_aggregate hΔ B branch S d b).1 hb
  obtain ⟨x, hx, z, hz, hzb⟩ := (mem_propagate hΔ B _ (branch a) d b).1 hab
  have hat : a ∈ T := (leOfHom f.val) ha
  apply (mem_aggregate hΔ B branch T e (B.map f b)).2
  refine ⟨a, hat, ?_⟩
  apply (mem_propagate hΔ B _ (branch a) e (B.map f b)).2
  have hxe : Δ.map (homOfLE (Finset.singleton_subset_iff.mpr hat)) x = e := by
    have comp : (homOfLE (Finset.singleton_subset_iff.mpr ha)) ≫ f.val =
        homOfLE (Finset.singleton_subset_iff.mpr hat) := Subsingleton.elim _ _
    rw [← comp, Δ.map_comp_apply, hx, f.property]
  refine ⟨x, hxe, z, hz, ?_⟩
  subst b
  rw [← B.map_comp_apply]
  congr 2

end Worlds

end MinervaOrder.RestrictedEvidence


/-- info: 'MinervaOrder.RestrictedEvidence.mem_propagate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.mem_propagate

/-- info: 'MinervaOrder.RestrictedEvidence.propagate_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.propagate_reindex

/-- info: 'MinervaOrder.RestrictedEvidence.lifts_iff_propagate_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.lifts_iff_propagate_reindex

/-- info: 'MinervaOrder.RestrictedEvidence.propagate_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.propagate_id

/-- info: 'MinervaOrder.RestrictedEvidence.propagate_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.propagate_constant

/-- info: 'MinervaOrder.RestrictedEvidence.propagate_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.propagate_comp

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.mem_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.mem_aggregate

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.aggregate_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.aggregate_empty

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.aggregate_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.aggregate_singleton

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.aggregate_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.aggregate_constant

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.aggregate_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.aggregate_reindex

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.aggregate_lax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.aggregate_lax

/-- info: 'MinervaOrder.RestrictedEvidence.propagate_extension_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.propagate_extension_reindex

/-- info: 'MinervaOrder.RestrictedEvidence.propagate_reindex_of_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.propagate_reindex_of_lifts

import MinervaOrder.RestrictedEvidenceSequencing
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MinervaOrder.RestrictedEvidence

open CategoryTheory FunctorToTypesSlice

universe u v w

variable {C : Type u} [Category.{v} C] {D : C ⥤ Type w}

/-- Cardinality of an exact inverse fibre, without an enumeration cost claim. -/
noncomputable def predecessorCount (hD : FiniteTransport D) {s t : C}
    (f : s ⟶ t) (d : D.obj t) : ℕ := (hD f d).toFinset.card

theorem predecessorCount_id (hD : FiniteTransport D) (s : C) (d : D.obj s) :
    predecessorCount hD (𝟙 s) d = 1 := by
  classical
  simp [predecessorCount]

theorem predecessorCount_comp (hD : FiniteTransport D) {s t r : C}
    (f : s ⟶ t) (g : t ⟶ r) (d : D.obj r) :
    predecessorCount hD (f ≫ g) d =
      ∑ y ∈ (hD g d).toFinset, predecessorCount hD f y := by
  classical
  unfold predecessorCount
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun x _ => (⟨D.map f x, x⟩ : Σ _ : D.obj t, D.obj s))
  · intro x hx
    refine Finset.mem_sigma.mpr ⟨?_, (hD f _).mem_toFinset.mpr rfl⟩
    apply (hD g d).mem_toFinset.mpr
    change D.map g (D.map f x) = d
    rw [← D.map_comp_apply]
    exact (hD (f ≫ g) d).mem_toFinset.mp hx
  · intro x _ y _ equal
    exact congrArg Sigma.snd equal
  · rintro ⟨y, x⟩ h
    obtain ⟨hy, hx⟩ := Finset.mem_sigma.mp h
    have first : D.map f x = y := (hD f y).mem_toFinset.mp hx
    refine ⟨x, (hD (f ≫ g) d).mem_toFinset.mpr ?_, Sigma.ext first (heq_of_eq rfl)⟩
    change D.map (f ≫ g) x = d
    rw [D.map_comp_apply, first]
    exact (hD g d).mem_toFinset.mp hy

theorem predecessorCount_comp_le (hD : FiniteTransport D) {s t r : C}
    (f : s ⟶ t) (g : t ⟶ r) (d : D.obj r) (m n : ℕ)
    (hf : ∀ y ∈ (hD g d).toFinset, predecessorCount hD f y ≤ m)
    (hg : predecessorCount hD g d ≤ n) :
    predecessorCount hD (f ≫ g) d ≤ n * m := by
  rw [predecessorCount_comp]
  calc
    ∑ y ∈ (hD g d).toFinset, predecessorCount hD f y ≤
        ∑ _y ∈ (hD g d).toFinset, m := Finset.sum_le_sum hf
    _ = predecessorCount hD g d * m := by simp [predecessorCount]
    _ ≤ n * m := Nat.mul_le_mul_right m hg

private theorem total_predecessor (B : D.Elements ⥤ Type w) {s t : C} (f : s ⟶ t)
    (x : D.obj s) (y : D.obj t) (b : B.obj ⟨s, x⟩) (c : B.obj ⟨t, y⟩) :
    (totalFunctor B).map f ⟨x, b⟩ = ⟨y, c⟩ ↔
      ∃ h : D.map f x = y, B.map (CategoryOfElements.homMk ⟨s, x⟩ ⟨t, y⟩ f h) b = c := by
  constructor
  · intro h
    have same : D.map f x = y := congrArg Sigma.fst h
    subst y
    exact ⟨rfl, eq_of_heq (Sigma.mk.inj h).2⟩
  · rintro ⟨h, hb⟩
    subst y
    exact Sigma.ext rfl (heq_of_eq hb)

theorem predecessorCount_extend (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    (hB : FiniteTransport B) {s t : C} (f : s ⟶ t) (d : D.obj t) (b : B.obj ⟨t, d⟩) :
    predecessorCount (finite_total hD B hB) f ⟨d, b⟩ =
      ∑ x ∈ (hD f d).toFinset.attach,
        predecessorCount hB (CategoryOfElements.homMk ⟨s, x.1⟩ ⟨t, d⟩ f
          ((hD f d).mem_toFinset.mp x.2)) b := by
  classical
  unfold predecessorCount
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x hx =>
    (⟨⟨x.1, (hD f d).mem_toFinset.mpr
      (congrArg Sigma.fst ((finite_total hD B hB f ⟨d, b⟩).mem_toFinset.mp hx))⟩, x.2⟩ :
      Σ p : {x // x ∈ (hD f d).toFinset}, B.obj ⟨s, p.1⟩)) ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, ?_⟩
    apply (hB _ b).mem_toFinset.mpr
    obtain ⟨same, step⟩ := (total_predecessor B f x.1 d x.2 b).mp
      ((finite_total hD B hB f ⟨d, b⟩).mem_toFinset.mp hx)
    exact step
  · intro x _ y _ equal
    exact congrArg (fun p : Σ p : {x // x ∈ (hD f d).toFinset}, B.obj ⟨s, p.1⟩ =>
      (⟨p.1.1, p.2⟩ : (totalFunctor B).obj s)) equal
  · rintro ⟨x, c⟩ h
    refine ⟨⟨x.1, c⟩, ?_, ?_⟩
    · apply (finite_total hD B hB f ⟨d, b⟩).mem_toFinset.mpr
      exact (total_predecessor B f x.1 d c b).mpr
        ⟨(hD f d).mem_toFinset.mp x.2,
          (hB _ b).mem_toFinset.mp (Finset.mem_sigma.mp h).2⟩
    · exact Sigma.ext (Subtype.ext rfl) (heq_of_eq rfl)

theorem predecessorCount_extend_le (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    (hB : FiniteTransport B) {s t : C} (f : s ⟶ t) (d : D.obj t) (b : B.obj ⟨t, d⟩)
    (m n : ℕ) (base : predecessorCount hD f d ≤ m)
    (display : ∀ (x : D.obj s) (h : D.map f x = d),
      predecessorCount hB (CategoryOfElements.homMk ⟨s, x⟩ ⟨t, d⟩ f h) b ≤ n) :
    predecessorCount (finite_total hD B hB) f ⟨d, b⟩ ≤ m * n := by
  rw [predecessorCount_extend hD B hB]
  calc
    ∑ x ∈ (hD f d).toFinset.attach,
        predecessorCount hB (CategoryOfElements.homMk ⟨s, x.1⟩ ⟨t, d⟩ f
          ((hD f d).mem_toFinset.mp x.2)) b ≤ ∑ _x ∈ (hD f d).toFinset.attach, n :=
      Finset.sum_le_sum (fun x _ => display x.1 _)
    _ = predecessorCount hD f d * n := by simp [predecessorCount]
    _ ≤ m * n := Nat.mul_le_mul_right n base

/-- Raw witness occurrences may collide after transport. -/
noncomputable def propagationOccurrences (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    {s t : C} (f : s ⟶ t) (branch : ∀ x : D.obj s, Finset (B.obj ⟨s, x⟩))
    (d : D.obj t) : ℕ := ∑ x ∈ (hD f d).toFinset, (branch x).card

theorem card_propagate_le (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    {s t : C} (f : s ⟶ t) (branch : ∀ x : D.obj s, Finset (B.obj ⟨s, x⟩))
    (d : D.obj t) :
    (propagate hD B f branch d).card ≤ propagationOccurrences hD B f branch d := by
  classical
  unfold propagate propagationOccurrences
  calc
    _ ≤ ∑ x ∈ (hD f d).toFinset.attach, (branch x.1).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
    _ = _ := Finset.sum_attach (hD f d).toFinset (fun x => (branch x).card)

theorem propagationOccurrences_le (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    {s t : C} (f : s ⟶ t) (branch : ∀ x : D.obj s, Finset (B.obj ⟨s, x⟩))
    (d : D.obj t) (m : ℕ) (bound : ∀ x, D.map f x = d → (branch x).card ≤ m) :
    propagationOccurrences hD B f branch d ≤ predecessorCount hD f d * m := by
  unfold propagationOccurrences
  calc
    ∑ x ∈ (hD f d).toFinset, (branch x).card ≤
        ∑ _x ∈ (hD f d).toFinset, m :=
      Finset.sum_le_sum (fun x hx => bound x ((hD f d).mem_toFinset.mp hx))
    _ = predecessorCount hD f d * m := by simp [predecessorCount]

noncomputable def liftCount {E : C ⥤ Type w} (hD : FiniteTransport D) (θ : D ⟶ E)
    {s t : C} (f : s ⟶ t) (d : D.obj t) (y : E.obj s) : ℕ := by
  classical
  exact ((hD f d).toFinset.filter (fun x => θ.app s x = y)).card

theorem liftCount_pos {E : C ⥤ Type w} (hD : FiniteTransport D) (θ : Substitution D E)
    {s t : C} (f : s ⟶ t) (d : D.obj t) (y : E.obj s)
    (compatible : E.map f y = θ.map.app t d) : 0 < liftCount hD θ.map f d y := by
  classical
  obtain ⟨x, hx, hy⟩ := θ.lifts f d y compatible
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨(hD f d).mem_toFinset.mpr hx, hy⟩⟩

theorem liftCount_cartesian {E : C ⥤ Type w} (hD : FiniteTransport D) (θ : D ⟶ E)
    (cartesian : Cartesian θ) {s t : C} (f : s ⟶ t) (d : D.obj t) (y : E.obj s)
    (compatible : E.map f y = θ.app t d) : liftCount hD θ f d y = 1 := by
  classical
  obtain ⟨x, hx, hy⟩ := cartesian.1 f d y compatible
  have singleton : (hD f d).toFinset.filter (fun x => θ.app s x = y) = {x} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz, hzy⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_singleton.mpr (cartesian.2 f
        (((hD f d).mem_toFinset.mp hz).trans hx.symm) (hzy.trans hy.symm))
    · rintro hz
      rw [Finset.mem_singleton] at hz
      subst z
      exact Finset.mem_filter.mpr ⟨(hD f d).mem_toFinset.mpr hx, hy⟩
  simp only [liftCount, singleton, Finset.card_singleton]

/-- Exact output substitution need not preserve the number of produced occurrences. -/
theorem propagationOccurrences_reindex {E : C ⥤ Type w}
    (hD : FiniteTransport D) (hE : FiniteTransport E) (θ : Substitution D E)
    (B : E.Elements ⥤ Type w) {s t : C} (f : s ⟶ t)
    (branch : ∀ y : E.obj s, Finset (B.obj ⟨s, y⟩)) (d : D.obj t) :
    propagationOccurrences hD (reindex θ.map B) f (fun x => branch (θ.map.app s x)) d =
      ∑ y ∈ (hE f (θ.map.app t d)).toFinset, liftCount hD θ.map f d y * (branch y).card := by
  classical
  have mapped : ∀ x ∈ (hD f d).toFinset, θ.map.app s x ∈ (hE f (θ.map.app t d)).toFinset := by
    intro x hx
    apply (hE f (θ.map.app t d)).mem_toFinset.mpr
    change E.map f (θ.map.app s x) = θ.map.app t d
    rw [← θ.map.naturality_apply]
    exact congrArg (θ.map.app t) ((hD f d).mem_toFinset.mp hx)
  change (∑ x ∈ (hD f d).toFinset, (branch (θ.map.app s x)).card) = _
  simpa only [liftCount, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using
    (Finset.sum_fiberwise_of_maps_to' (g := fun x : D.obj s => θ.map.app s x)
      (s := (hD f d).toFinset) (t := (hE f (θ.map.app t d)).toFinset)
      mapped (fun y => (branch y).card)).symm

theorem propagationOccurrences_reindex_le {E : C ⥤ Type w}
    (hD : FiniteTransport D) (hE : FiniteTransport E) (θ : Substitution D E)
    (B : E.Elements ⥤ Type w) {s t : C} (f : s ⟶ t)
    (branch : ∀ y : E.obj s, Finset (B.obj ⟨s, y⟩)) (d : D.obj t) (lifts : ℕ)
    (bound : ∀ y ∈ (hE f (θ.map.app t d)).toFinset, liftCount hD θ.map f d y ≤ lifts) :
    propagationOccurrences hD (reindex θ.map B) f (fun x => branch (θ.map.app s x)) d ≤
      lifts * propagationOccurrences hE B f branch (θ.map.app t d) := by
  rw [propagationOccurrences_reindex hD hE θ B f branch d]
  calc
    ∑ y ∈ (hE f (θ.map.app t d)).toFinset, liftCount hD θ.map f d y * (branch y).card ≤
        ∑ y ∈ (hE f (θ.map.app t d)).toFinset, lifts * (branch y).card :=
      Finset.sum_le_sum (fun y hy => Nat.mul_le_mul_right _ (bound y hy))
    _ = lifts * propagationOccurrences hE B f branch (θ.map.app t d) := by
      simp [propagationOccurrences, Finset.mul_sum]

theorem propagationOccurrences_reindex_cartesian {E : C ⥤ Type w}
    (hD : FiniteTransport D) (hE : FiniteTransport E) (θ : Substitution D E)
    (cartesian : Cartesian θ.map) (B : E.Elements ⥤ Type w) {s t : C} (f : s ⟶ t)
    (branch : ∀ y : E.obj s, Finset (B.obj ⟨s, y⟩)) (d : D.obj t) :
    propagationOccurrences hD (reindex θ.map B) f (fun x => branch (θ.map.app s x)) d =
      propagationOccurrences hE B f branch (θ.map.app t d) := by
  rw [propagationOccurrences_reindex hD hE θ B f branch d]
  apply Finset.sum_congr rfl
  intro y hy
  rw [liftCount_cartesian hD θ.map cartesian f d y
    ((hE f (θ.map.app t d)).mem_toFinset.mp hy), Nat.one_mul]

theorem propagationOccurrences_reindex_comp_le {E F : C ⥤ Type w}
    (hD : FiniteTransport D) (hE : FiniteTransport E) (hF : FiniteTransport F)
    (θ : Substitution D E) (φ : Substitution E F) (B : F.Elements ⥤ Type w)
    {s t : C} (f : s ⟶ t) (branch : ∀ z : F.obj s, Finset (B.obj ⟨s, z⟩))
    (d : D.obj t) (first second : ℕ)
    (firstBound : ∀ y ∈ (hE f (θ.map.app t d)).toFinset, liftCount hD θ.map f d y ≤ first)
    (secondBound : ∀ z ∈ (hF f (φ.map.app t (θ.map.app t d))).toFinset,
      liftCount hE φ.map f (θ.map.app t d) z ≤ second) :
    propagationOccurrences hD (reindex (θ.comp φ).map B) f
        (fun x => branch ((θ.comp φ).map.app s x)) d ≤
      (first * second) * propagationOccurrences hF B f branch ((θ.comp φ).map.app t d) := by
  have h₁ := propagationOccurrences_reindex_le hD hE θ (reindex φ.map B) f
    (fun y => branch (φ.map.app s y)) d first firstBound
  have h₂ := propagationOccurrences_reindex_le hE hF φ B f branch
    (θ.map.app t d) second secondBound
  exact (h₁.trans (Nat.mul_le_mul_left first h₂)).trans_eq (Nat.mul_assoc _ _ _).symm

namespace Worlds

variable {A : Type u} {D : Finset A ⥤ Type w}

noncomputable def aggregationOccurrences (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    (branch : ∀ a, ∀ x : D.obj {a}, Finset (B.obj ⟨{a}, x⟩))
    (T : Finset A) (d : D.obj T) : ℕ :=
  ∑ a ∈ T.attach, propagationOccurrences hD B
    (homOfLE (Finset.singleton_subset_iff.mpr a.2)) (branch a.1) d

theorem card_aggregate_le (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    (branch : ∀ a, ∀ x : D.obj {a}, Finset (B.obj ⟨{a}, x⟩))
    (T : Finset A) (d : D.obj T) :
    (aggregate hD B branch T d).card ≤ aggregationOccurrences hD B branch T d := by
  classical
  unfold aggregate aggregationOccurrences
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => card_propagate_le _ _ _ _ _))

theorem aggregationOccurrences_le (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    (branch : ∀ a, ∀ x : D.obj {a}, Finset (B.obj ⟨{a}, x⟩))
    (T : Finset A) (d : D.obj T) (k m : ℕ)
    (fibres : ∀ (a : A) (ha : a ∈ T),
      predecessorCount hD (homOfLE (Finset.singleton_subset_iff.mpr ha)) d ≤ k)
    (branches : ∀ (a : A) (x : D.obj {a}), (branch a x).card ≤ m) :
    aggregationOccurrences hD B branch T d ≤ T.card * k * m := by
  unfold aggregationOccurrences
  calc
    ∑ a ∈ T.attach, propagationOccurrences hD B
        (homOfLE (Finset.singleton_subset_iff.mpr a.2)) (branch a.1) d ≤
        ∑ _a ∈ T.attach, k * m := Finset.sum_le_sum (fun a _ =>
      (propagationOccurrences_le hD B _ (branch a.1) d m (fun x _ => branches a.1 x)).trans
        (Nat.mul_le_mul_right m (fibres a.1 a.2)))
    _ = T.card * k * m := by simp [Nat.mul_assoc]

end Worlds

end MinervaOrder.RestrictedEvidence

/-- info: 'MinervaOrder.RestrictedEvidence.predecessorCount_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.predecessorCount_id

/-- info: 'MinervaOrder.RestrictedEvidence.predecessorCount_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.predecessorCount_comp

/-- info: 'MinervaOrder.RestrictedEvidence.predecessorCount_comp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.predecessorCount_comp_le

/-- info: 'MinervaOrder.RestrictedEvidence.predecessorCount_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.predecessorCount_extend

/-- info: 'MinervaOrder.RestrictedEvidence.predecessorCount_extend_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.predecessorCount_extend_le

/-- info: 'MinervaOrder.RestrictedEvidence.card_propagate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.card_propagate_le

/-- info: 'MinervaOrder.RestrictedEvidence.propagationOccurrences_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.propagationOccurrences_le

/-- info: 'MinervaOrder.RestrictedEvidence.liftCount_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.liftCount_pos

/-- info: 'MinervaOrder.RestrictedEvidence.liftCount_cartesian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.liftCount_cartesian

/-- info: 'MinervaOrder.RestrictedEvidence.propagationOccurrences_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.propagationOccurrences_reindex

/-- info: 'MinervaOrder.RestrictedEvidence.propagationOccurrences_reindex_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.propagationOccurrences_reindex_le

/-- info: 'MinervaOrder.RestrictedEvidence.propagationOccurrences_reindex_cartesian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.propagationOccurrences_reindex_cartesian

/-- info: 'MinervaOrder.RestrictedEvidence.propagationOccurrences_reindex_comp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.propagationOccurrences_reindex_comp_le

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.card_aggregate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.card_aggregate_le

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.aggregationOccurrences_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.aggregationOccurrences_le

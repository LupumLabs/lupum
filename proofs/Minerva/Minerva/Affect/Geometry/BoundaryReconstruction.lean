import Minerva.Affect.Geometry.BoundaryErasure

/-!
Exact marginal realization need not reconstruct the original joint support.
Losslessness is a separate invariant, and transport must lift whole compatible tuples.
-/

namespace Minerva.Affect.Geometry.FiniteBoundary

variable {I U : Type*} {V : I → Type*}
variable [Fintype I] [Fintype U] [∀ i, DecidableEq (V i)]

/-- Reconstruction permits every global value consistent with the observed marginals. -/
def reconstruct (r : ∀ i, U → V i) (X : Finset U) : Finset U :=
  joint r (fun i => X.image (r i))

theorem subset_reconstruct (r : ∀ i, U → V i) (X : Finset U) :
    X ⊆ reconstruct r X :=
  fills_subset_joint (fun _ => rfl)

theorem reconstruct_fills (r : ∀ i, U → V i) (X : Finset U) :
    Fills r (fun i => X.image (r i)) (reconstruct r X) :=
  (exists_filler_iff r _).mp ⟨X, fun _ => rfl⟩

theorem reconstruct_mono (r : ∀ i, U → V i) {X Y : Finset U} (h : X ⊆ Y) :
    reconstruct r X ⊆ reconstruct r Y := by
  intro u hu
  apply (mem_joint _ _ _).mpr
  intro i
  exact Finset.image_subset_image h ((mem_joint _ _ _).mp hu i)

theorem reconstruct_idempotent (r : ∀ i, U → V i) (X : Finset U) :
    reconstruct r (reconstruct r X) = reconstruct r X := by
  unfold reconstruct
  congr 1
  funext i
  exact reconstruct_fills r X i

/-- All values consistent with the marginals already occur, even in an infinite ambient carrier. -/
def Lossless (r : ∀ i, U → V i) (X : Finset U) : Prop :=
  ∀ u, (∀ i, r i u ∈ X.image (r i)) → u ∈ X

theorem lossless_iff_reconstruct_eq (r : ∀ i, U → V i) (X : Finset U) :
    Lossless r X ↔ reconstruct r X = X := by
  constructor
  · intro h
    exact Finset.Subset.antisymm (fun u hu => h u ((mem_joint _ _ _).mp hu))
      (subset_reconstruct r X)
  · intro h u hu
    rw [← h]
    exact (mem_joint _ _ _).mpr hu

theorem reconstruct_lossless (r : ∀ i, U → V i) (X : Finset U) :
    Lossless r (reconstruct r X) :=
  (lossless_iff_reconstruct_eq r _).mpr (reconstruct_idempotent r X)

omit [Fintype I] [Fintype U] in
/-- Equal marginals identify supports only after both reconstruction invariants hold. -/
theorem Lossless.ext {r : ∀ i, U → V i} {X Y : Finset U}
    (hx : Lossless r X) (hy : Lossless r Y)
    (same : ∀ i, X.image (r i) = Y.image (r i)) : X = Y := by
  apply Finset.Subset.antisymm
  · intro u hu
    apply hy u
    intro i
    rw [← same i]
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  · intro u hu
    apply hx u
    intro i
    rw [same i]
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩

variable {U' : Type*} {V' : I → Type*}
variable [Fintype U'] [DecidableEq U'] [∀ i, DecidableEq (V' i)]

/-- Every coarse compatible tuple has one simultaneously compatible fine lift. -/
def JointLifting (r : ∀ i, U → V i) (s : ∀ i, Finset (V i))
    (r' : ∀ i, U' → V' i) (g : U → U') (k : ∀ i, V i → V' i) : Prop :=
  ∀ u', (∀ i, r' i u' ∈ (s i).image (k i)) →
    ∃ u, g u = u' ∧ ∀ i, r i u ∈ s i

omit [Fintype I] [Fintype U] [Fintype U'] [DecidableEq U'] [∀ i, DecidableEq (V' i)] in
theorem JointLifting.identity (r : ∀ i, U → V i) (s : ∀ i, Finset (V i)) :
    JointLifting r s r id (fun _ => id) := by
  intro u hu
  exact ⟨u, rfl, fun i => by simpa only [Finset.image_id] using hu i⟩

omit [Fintype I] [Fintype U] [∀ i, DecidableEq (V i)] [Fintype U'] [DecidableEq U'] in
theorem JointLifting.comp {U'' : Type*} {V'' : I → Type*} [∀ i, DecidableEq (V'' i)]
    {r : ∀ i, U → V i} {s : ∀ i, Finset (V i)} {r' : ∀ i, U' → V' i}
    {r'' : ∀ i, U'' → V'' i} {g : U → U'} {g' : U' → U''}
    {k : ∀ i, V i → V' i} {k' : ∀ i, V' i → V'' i}
    (first : JointLifting r s r' g k)
    (second : JointLifting r' (fun i => (s i).image (k i)) r'' g' k') :
    JointLifting r s r'' (g' ∘ g) (fun i => k' i ∘ k i) := by
  intro u'' hu''
  obtain ⟨u', eq', hu'⟩ := second u'' (fun i => by
    simpa only [Finset.image_image] using hu'' i)
  obtain ⟨u, eq, hu⟩ := first u' hu'
  exact ⟨u, by simp [Function.comp_apply, eq, eq'], hu⟩

/-- Commuting restrictions give the forward inclusion; joint lifting is exactly the converse. -/
theorem image_joint_eq_iff (r : ∀ i, U → V i) (s : ∀ i, Finset (V i))
    (r' : ∀ i, U' → V' i) (g : U → U') (k : ∀ i, V i → V' i)
    (commutes : ∀ i u, r' i (g u) = k i (r i u)) :
    (joint r s).image g = joint r' (fun i => (s i).image (k i)) ↔
      JointLifting r s r' g k := by
  constructor
  · intro same u' hu'
    have member := (mem_joint r' _ u').mpr hu'
    rw [← same] at member
    obtain ⟨u, hu, eq⟩ := Finset.mem_image.mp member
    exact ⟨u, eq, (mem_joint _ _ _).mp hu⟩
  · intro lifting
    apply Finset.Subset.antisymm
    · intro u' member
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp member
      apply (mem_joint _ _ _).mpr
      intro i
      rw [commutes]
      exact Finset.mem_image.mpr ⟨r i u, (mem_joint _ _ _).mp hu i, rfl⟩
    · intro u' hu'
      obtain ⟨u, eq, hu⟩ := lifting u' ((mem_joint _ _ _).mp hu')
      exact Finset.mem_image.mpr ⟨u, (mem_joint _ _ _).mpr hu, eq⟩

omit [Fintype I] [Fintype U] [∀ i, DecidableEq (V i)] [Fintype U'] [DecidableEq U'] in
theorem jointLifting_of_saturated {r : ∀ i, U → V i} {s : ∀ i, Finset (V i)}
    {r' : ∀ i, U' → V' i} {g : U → U'} {k : ∀ i, V i → V' i}
    (commutes : ∀ i u, r' i (g u) = k i (r i u))
    (surjective : Function.Surjective g) (saturated : Saturated k s) :
    JointLifting r s r' g k := by
  intro u' hu'
  obtain ⟨u, rfl⟩ := surjective u'
  exact ⟨u, rfl, fun i => saturated i (r i u) ((commutes i u) ▸ hu' i)⟩

omit [Fintype I] [Fintype U] [Fintype U'] in
theorem Lossless.map {r : ∀ i, U → V i} {X : Finset U}
    (lossless : Lossless r X) (r' : ∀ i, U' → V' i)
    (g : U → U') (k : ∀ i, V i → V' i)
    (commutes : ∀ i u, r' i (g u) = k i (r i u))
    (lifting : JointLifting r (fun i => X.image (r i)) r' g k) :
    Lossless r' (X.image g) := by
  intro u' compatible
  have faces := (show Fills r (fun i => X.image (r i)) X from fun _ => rfl).map
    g k r' commutes
  obtain ⟨u, eq, hu⟩ := lifting u' (fun i => by
    have hi : (X.image g).image (r' i) = (X.image (r i)).image (k i) := faces i
    exact hi ▸ compatible i)
  exact Finset.mem_image.mpr ⟨u, lossless u hu, eq⟩

end Minerva.Affect.Geometry.FiniteBoundary

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.reconstruct

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.subset_reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.subset_reconstruct

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.reconstruct_fills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.reconstruct_fills

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.reconstruct_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.reconstruct_mono

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.reconstruct_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.reconstruct_idempotent

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.Lossless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.Lossless

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.lossless_iff_reconstruct_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.lossless_iff_reconstruct_eq

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.reconstruct_lossless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.reconstruct_lossless

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.Lossless.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.Lossless.ext

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.JointLifting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.JointLifting

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.JointLifting.identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.JointLifting.identity

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.JointLifting.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.JointLifting.comp

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.image_joint_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.image_joint_eq_iff

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.jointLifting_of_saturated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.jointLifting_of_saturated

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.Lossless.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.Lossless.map

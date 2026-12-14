import Minerva.Affect.Geometry.FiniteBoundary
import Mathlib.Data.Fintype.Prod

/-!
Exact finite fillers lift through observation squares when the prescribed
boundary is saturated under erasure. The certificate is a sufficient condition;
it does not assert an effectful lifting or select a history representative.
-/

namespace Minerva.Affect.Geometry.FiniteBoundary

variable {I U U' U'' : Type*} {V V' V'' : I → Type*}

/-- Each compatible global witness and local observation have a common lift. -/
structure ObservationLifting (r : ∀ i, U → V i) (r' : ∀ i, U' → V' i)
    (g : U → U') (k : ∀ i, V i → V' i) : Prop where
  commutes : ∀ i u, r' i (g u) = k i (r i u)
  lifts : ∀ i v u', r' i u' = k i v → ∃ u, g u = u' ∧ r i u = v

namespace ObservationLifting

def identity (r : ∀ i, U → V i) : ObservationLifting r r id (fun _ => id) where
  commutes _ _ := rfl
  lifts _ _ u h := ⟨u, rfl, h⟩

def comp {r : ∀ i, U → V i} {r' : ∀ i, U' → V' i} {r'' : ∀ i, U'' → V'' i}
    {g : U → U'} {k : ∀ i, V i → V' i} {g' : U' → U''} {k' : ∀ i, V' i → V'' i}
    (first : ObservationLifting r r' g k) (second : ObservationLifting r' r'' g' k') :
    ObservationLifting r r'' (g' ∘ g) (fun i => k' i ∘ k i) where
  commutes i u := by
    change r'' i (g' (g u)) = k' i (k i (r i u))
    rw [second.commutes, first.commutes]
  lifts i v u'' h := by
    obtain ⟨u', hu', hv'⟩ := second.lifts i (k i v) u'' h
    obtain ⟨u, hu, hv⟩ := first.lifts i v u' hv'
    exact ⟨u, by simp [Function.comp_apply, hu, hu'], hv⟩

end ObservationLifting

variable [∀ i, DecidableEq (V' i)]

/-- Allowed observations include every observation with the same erased value. -/
def Saturated (k : ∀ i, V i → V' i) (s : ∀ i, Finset (V i)) : Prop :=
  ∀ i v, k i v ∈ (s i).image (k i) → v ∈ s i

theorem saturated_iff {k : ∀ i, V i → V' i} {s : ∀ i, Finset (V i)} :
    Saturated k s ↔ ∀ i v w, w ∈ s i → k i v = k i w → v ∈ s i := by
  constructor
  · intro h i v w hw same
    exact h i v (Finset.mem_image.mpr ⟨w, hw, same.symm⟩)
  · intro h i v hv
    obtain ⟨w, hw, same⟩ := Finset.mem_image.mp hv
    exact h i v w hw same.symm

theorem saturated_of_injective (k : ∀ i, V i → V' i) (s : ∀ i, Finset (V i))
    (injective : ∀ i, Function.Injective (k i)) : Saturated k s := by
  intro i v hv
  obtain ⟨w, hw, same⟩ := Finset.mem_image.mp hv
  exact (injective i same) ▸ hw

theorem Saturated.comp [∀ i, DecidableEq (V'' i)]
    {k : ∀ i, V i → V' i} {k' : ∀ i, V' i → V'' i}
    {s : ∀ i, Finset (V i)} (first : Saturated k s)
    (second : Saturated k' (fun i => (s i).image (k i))) :
    Saturated (fun i => k' i ∘ k i) s := by
  intro i v hv
  apply first i v
  apply second i (k i v)
  simpa only [Finset.image_image, Function.comp_apply] using hv

/-- All fine witnesses above a finite coarse witness set, bounded by the fine universe. -/
def liftWitnesses [Fintype U] [DecidableEq U'] (g : U → U') (X : Finset U') : Finset U :=
  Finset.univ.filter fun u => g u ∈ X

theorem mem_liftWitnesses [Fintype U] [DecidableEq U'] (g : U → U') (X : Finset U')
    (u : U) : u ∈ liftWitnesses g X ↔ g u ∈ X := by
  simp [liftWitnesses]

/-- Saturation licenses every lift; the observation square supplies each required image. -/
theorem Fills.lift [∀ i, DecidableEq (V i)] [Fintype U] [DecidableEq U']
    {r : ∀ i, U → V i} {r' : ∀ i, U' → V' i} {g : U → U'} {k : ∀ i, V i → V' i}
    {s : ∀ i, Finset (V i)} {X : Finset U'}
    (fills : Fills r' (fun i => (s i).image (k i)) X)
    (lifting : ObservationLifting r r' g k) (saturated : Saturated k s) :
    Fills r s (liftWitnesses g X) := by
  intro i
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    apply saturated i (r i u)
    rw [← lifting.commutes]
    have hi : X.image (r' i) = (s i).image (k i) := fills i
    rw [← hi]
    exact Finset.mem_image.mpr ⟨g u, (mem_liftWitnesses g X u).mp hu, rfl⟩
  · intro v hv
    have coarse : k i v ∈ X.image (r' i) := by
      rw [fills i]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    obtain ⟨u', hu', same⟩ := Finset.mem_image.mp coarse
    obtain ⟨u, hu, hr⟩ := lifting.lifts i v u' same
    exact Finset.mem_image.mpr ⟨u, (mem_liftWitnesses g X u).mpr (hu ▸ hu'), hr⟩

def Filling.lift [∀ i, DecidableEq (V i)] [Fintype U] [DecidableEq U']
    {r : ∀ i, U → V i} {r' : ∀ i, U' → V' i} {g : U → U'} {k : ∀ i, V i → V' i}
    {s : ∀ i, Finset (V i)} (coarse : Filling r' (fun i => (s i).image (k i)))
    (lifting : ObservationLifting r r' g k) (saturated : Saturated k s) : Filling r s :=
  ⟨liftWitnesses g coarse.witnesses, coarse.exact_images.lift lifting saturated⟩

theorem exists_filler_iff_image [∀ i, DecidableEq (V i)] [Fintype U] [DecidableEq U']
    {r : ∀ i, U → V i} {r' : ∀ i, U' → V' i} {g : U → U'} {k : ∀ i, V i → V' i}
    {s : ∀ i, Finset (V i)} (lifting : ObservationLifting r r' g k)
    (saturated : Saturated k s) :
    (∃ X, Fills r s X) ↔ ∃ X, Fills r' (fun i => (s i).image (k i)) X := by
  constructor
  · rintro ⟨X, h⟩
    exact ⟨X.image g, h.map g k r' lifting.commutes⟩
  · rintro ⟨X, h⟩
    exact ⟨liftWitnesses g X, h.lift lifting saturated⟩

theorem liftWitnesses_identity [Fintype U] [DecidableEq U] (X : Finset U) :
    liftWitnesses id X = X := by
  ext u
  simp [mem_liftWitnesses]

theorem liftWitnesses_comp [Fintype U] [Fintype U'] [DecidableEq U'] [DecidableEq U'']
    (g : U → U') (g' : U' → U'') (X : Finset U'') :
    liftWitnesses g (liftWitnesses g' X) = liftWitnesses (g' ∘ g) X := by
  ext u
  simp [mem_liftWitnesses]

/-- Global surjectivity recovers the coarse witness set, not merely its face images. -/
theorem image_liftWitnesses [Fintype U] [DecidableEq U'] (g : U → U')
    (surjective : Function.Surjective g) (X : Finset U') :
    (liftWitnesses g X).image g = X := by
  ext u'
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
    exact (mem_liftWitnesses g X u).mp hu
  · intro h
    obtain ⟨u, rfl⟩ := surjective u'
    exact Finset.mem_image.mpr ⟨u, (mem_liftWitnesses g X u).mpr h, rfl⟩

/-- Forgetting a Boolean history is admissible when the boundary ignores that history. -/
theorem noninjective_erasure_admits_filler :
    let r : Unit → Bool × Bool → Bool × Bool := fun _ u => u
    let r' : Unit → Bool → Bool := fun _ b => b
    let g : Bool × Bool → Bool := Prod.snd
    let k : Unit → Bool × Bool → Bool := fun _ => Prod.snd
    let s : Unit → Finset (Bool × Bool) := fun _ => {(false, true), (true, true)}
    ObservationLifting r r' g k ∧ Saturated k s ∧ ¬ Function.Injective g ∧
      Fills r s (liftWitnesses g {true}) := by
  dsimp only
  have lifting : ObservationLifting (fun (_ : Unit) (u : Bool × Bool) => u)
      (fun (_ : Unit) (b : Bool) => b) Prod.snd (fun _ => Prod.snd) :=
    ⟨fun _ _ => rfl, fun _ v _ h => ⟨v, h.symm, rfl⟩⟩
  have saturated : Saturated (fun (_ : Unit) => Prod.snd)
      (fun _ => ({(false, true), (true, true)} : Finset (Bool × Bool))) := by
    unfold Saturated
    decide
  refine ⟨lifting, saturated, ?_, ?_⟩
  · intro injective
    have impossible := injective (show (false, true).2 = (true, true).2 from rfl)
    have := congrArg Prod.fst impossible
    exact Bool.false_ne_true this
  · apply Fills.lift (lifting := lifting) (saturated := saturated)
    unfold Fills
    decide

/-- Saturation and global surjectivity do not supply an unavailable fine observation. -/
theorem saturation_not_sufficient :
    let r : Unit → Unit → Bool := fun _ _ => false
    let r' : Unit → Unit → Unit := fun _ _ => ()
    let k : Unit → Bool → Unit := fun _ _ => ()
    let s : Unit → Finset Bool := fun _ => Finset.univ
    Saturated k s ∧ Function.Surjective (id : Unit → Unit) ∧
      Fills r' (fun i => (s i).image (k i)) {()} ∧
      ¬ ObservationLifting r r' id k ∧ ¬ ∃ X, Fills r s X := by
  dsimp only
  refine ⟨fun _ _ _ => Finset.mem_univ _, fun u => ⟨u, rfl⟩, ?_, ?_, ?_⟩
  · unfold Fills
    decide
  · intro lifting
    obtain ⟨_, _, impossible⟩ := lifting.lifts () true () rfl
    exact Bool.false_ne_true impossible
  · rw [exists_filler_iff]
    unfold Fills
    decide

end Minerva.Affect.Geometry.FiniteBoundary

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.ObservationLifting' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.ObservationLifting

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.ObservationLifting.identity' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.ObservationLifting.identity

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.ObservationLifting.comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.ObservationLifting.comp

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.Saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.Saturated

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.saturated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.saturated_iff

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.saturated_of_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.saturated_of_injective

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.Saturated.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.Saturated.comp

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.liftWitnesses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.liftWitnesses

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.mem_liftWitnesses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.mem_liftWitnesses

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.Fills.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.Fills.lift

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.Filling.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.Filling.lift

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.exists_filler_iff_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.exists_filler_iff_image

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.liftWitnesses_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.liftWitnesses_identity

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.liftWitnesses_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.liftWitnesses_comp

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.image_liftWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.image_liftWitnesses

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.noninjective_erasure_admits_filler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.noninjective_erasure_admits_filler

/-- info: 'Minerva.Affect.Geometry.FiniteBoundary.saturation_not_sufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.FiniteBoundary.saturation_not_sufficient

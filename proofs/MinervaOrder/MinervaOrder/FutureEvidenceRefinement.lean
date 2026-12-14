import MinervaOrder.FutureEvidenceIndexed

/-!
# Refinement contexts over unchanged native futures

Complete-behavior inclusions are context values. Their world maps restrict
both bounds; refinement does not introduce additional future arrows.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

def Behavior.Included {c : C} (R S : Behavior A c) : Prop :=
  ∀ d (f : c ⟶ d), R.app f ⊆ S.app f

theorem Behavior.Included.refl {c : C} (R : Behavior A c) : R.Included R :=
  fun _ _ => Finset.Subset.refl _

theorem Behavior.Included.trans {c : C} {R S T : Behavior A c}
    (left : R.Included S) (right : S.Included T) : R.Included T :=
  fun d f => (left d f).trans (right d f)

theorem Behavior.Included.antisymm {c : C} {R S : Behavior A c}
    (left : R.Included S) (right : S.Included R) : R = S :=
  Behavior.ext fun d f => Finset.Subset.antisymm (left d f) (right d f)

theorem Behavior.Included.restrict {c d : C} {R S : Behavior A c}
    (included : R.Included S) (f : c ⟶ d) : (R.restrict f).Included (S.restrict f) :=
  fun e g => included e (f ≫ g)

theorem Behavior.Included.precompose {C' : Type u} [Category.{u} C']
    (J : C' ⥤ C) {c : C'} {R S : Behavior A (J.obj c)} (included : R.Included S) :
    (R.precompose J).Included (S.precompose J) :=
  fun d f => included (J.obj d) (J.map f)

structure Refinement (A : C ⥤ Type u) (c : C) where
  lower : Behavior A c
  upper : Behavior A c
  included : lower.Included upper

namespace Refinement

@[ext]
theorem ext {c : C} {p q : Refinement A c}
    (lower : p.lower = q.lower) (upper : p.upper = q.upper) : p = q := by
  cases p
  cases q
  cases lower
  cases upper
  rfl

def restrict {c d : C} (p : Refinement A c) (f : c ⟶ d) : Refinement A d :=
  ⟨p.lower.restrict f, p.upper.restrict f, p.included.restrict f⟩

def diagram (A : C ⥤ Type u) : C ⥤ Type u where
  obj := Refinement A
  map f := ↾fun p => p.restrict f
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro p
    apply ext
    · exact ConcreteCategory.congr_hom ((FutureEvidence.diagram A).map_id c) p.lower
    · exact ConcreteCategory.congr_hom ((FutureEvidence.diagram A).map_id c) p.upper
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    apply ext
    · exact ConcreteCategory.congr_hom ((FutureEvidence.diagram A).map_comp f g) p.lower
    · exact ConcreteCategory.congr_hom ((FutureEvidence.diagram A).map_comp f g) p.upper

def lowerProjection (A : C ⥤ Type u) : diagram A ⟶ FutureEvidence.diagram A where
  app _ := ↾Refinement.lower
  naturality _ _ _ := rfl

def upperProjection (A : C ⥤ Type u) : diagram A ⟶ FutureEvidence.diagram A where
  app _ := ↾Refinement.upper
  naturality _ _ _ := rfl

def diagonal (A : C ⥤ Type u) : FutureEvidence.diagram A ⟶ diagram A where
  app _ := ↾fun R => ⟨R, R, .refl R⟩
  naturality _ _ _ := rfl

theorem diagonal_lower (A : C ⥤ Type u) :
    diagonal A ≫ lowerProjection A = 𝟙 (FutureEvidence.diagram A) := rfl

theorem diagonal_upper (A : C ⥤ Type u) :
    diagonal A ≫ upperProjection A = 𝟙 (FutureEvidence.diagram A) := rfl

structure Chain (A : C ⥤ Type u) (c : C) where
  first : Behavior A c
  middle : Behavior A c
  last : Behavior A c
  firstIncluded : first.Included middle
  lastIncluded : middle.Included last

@[ext]
theorem Chain.ext {c : C} {p q : Chain A c} (first : p.first = q.first)
    (middle : p.middle = q.middle) (last : p.last = q.last) : p = q := by
  cases p
  cases q
  cases first
  cases middle
  cases last
  rfl

def Chain.restrict {c d : C} (p : Chain A c) (f : c ⟶ d) : Chain A d :=
  ⟨p.first.restrict f, p.middle.restrict f, p.last.restrict f,
    p.firstIncluded.restrict f, p.lastIncluded.restrict f⟩

def chains (A : C ⥤ Type u) : C ⥤ Type u where
  obj := Chain A
  map f := ↾fun p => p.restrict f
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Chain.ext
    · exact ConcreteCategory.congr_hom ((FutureEvidence.diagram A).map_id c) p.first
    · exact ConcreteCategory.congr_hom ((FutureEvidence.diagram A).map_id c) p.middle
    · exact ConcreteCategory.congr_hom ((FutureEvidence.diagram A).map_id c) p.last
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Chain.ext
    · exact ConcreteCategory.congr_hom ((FutureEvidence.diagram A).map_comp f g) p.first
    · exact ConcreteCategory.congr_hom ((FutureEvidence.diagram A).map_comp f g) p.middle
    · exact ConcreteCategory.congr_hom ((FutureEvidence.diagram A).map_comp f g) p.last

def firstPair (A : C ⥤ Type u) : chains A ⟶ diagram A where
  app _ := ↾fun p => ⟨p.first, p.middle, p.firstIncluded⟩
  naturality _ _ _ := rfl

def lastPair (A : C ⥤ Type u) : chains A ⟶ diagram A where
  app _ := ↾fun p => ⟨p.middle, p.last, p.lastIncluded⟩
  naturality _ _ _ := rfl

def compositePair (A : C ⥤ Type u) : chains A ⟶ diagram A where
  app _ := ↾fun p => ⟨p.first, p.last, p.firstIncluded.trans p.lastIncluded⟩
  naturality _ _ _ := rfl

theorem chain_lower (A : C ⥤ Type u) :
    firstPair A ≫ lowerProjection A = compositePair A ≫ lowerProjection A := rfl

theorem chain_middle (A : C ⥤ Type u) :
    firstPair A ≫ upperProjection A = lastPair A ≫ lowerProjection A := rfl

theorem chain_upper (A : C ⥤ Type u) :
    lastPair A ≫ upperProjection A = compositePair A ≫ upperProjection A := rfl

end Refinement

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Included' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Included

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Included.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Included.refl

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Included.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Included.trans

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Included.antisymm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Included.antisymm

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Included.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Included.restrict

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Included.precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Included.precompose

/-- info: 'MinervaOrder.FutureEvidence.Refinement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement

/-- info: 'MinervaOrder.FutureEvidence.Refinement.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.ext

/-- info: 'MinervaOrder.FutureEvidence.Refinement.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.restrict

/-- info: 'MinervaOrder.FutureEvidence.Refinement.diagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.diagram

/-- info: 'MinervaOrder.FutureEvidence.Refinement.lowerProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.lowerProjection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.upperProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.upperProjection

/-- info: 'MinervaOrder.FutureEvidence.Refinement.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.diagonal

/-- info: 'MinervaOrder.FutureEvidence.Refinement.diagonal_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.diagonal_lower

/-- info: 'MinervaOrder.FutureEvidence.Refinement.diagonal_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.diagonal_upper

/-- info: 'MinervaOrder.FutureEvidence.Refinement.Chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.Chain

/-- info: 'MinervaOrder.FutureEvidence.Refinement.Chain.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.Chain.ext

/-- info: 'MinervaOrder.FutureEvidence.Refinement.Chain.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.Chain.restrict

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chains

/-- info: 'MinervaOrder.FutureEvidence.Refinement.firstPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.firstPair

/-- info: 'MinervaOrder.FutureEvidence.Refinement.lastPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.lastPair

/-- info: 'MinervaOrder.FutureEvidence.Refinement.compositePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.compositePair

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chain_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chain_lower

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chain_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chain_middle

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chain_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chain_upper

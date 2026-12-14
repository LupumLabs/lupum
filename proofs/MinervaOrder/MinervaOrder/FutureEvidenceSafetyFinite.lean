import MinervaOrder.FutureEvidenceSafety

/-!
# Immediate finite maps inside the full native safety family

Only the chosen branch maps are immediate. Pullback and empty-tail theorems
quantify over the existing native carriers, without finite seed hypotheses.
-/

namespace MinervaOrder.FutureEvidence.Safety

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C]

abbrev constant (X : Type u) : C ⥤ Type u where
  obj _ := X
  map _ := 𝟙 X

def constantMap {X Y : Type u} (f : X → Y) : constant (C := C) X ⟶ constant Y where
  app _ := ↾f

theorem constantMap_component {X Y : Type u} [DecidableEq Y] (f : X → Y)
    {c d : C} (R : Behavior (constant X) c) (g : c ⟶ d) :
    (R.map (constantMap f)).app g = (R.app g).image f := by
  ext y
  simp [Behavior.map, constantMap]

def immediate {X : Type u} (s : Finset X) (c : C) : Behavior (constant X) c where
  app _ := s
  transport := by
    intro d e f g x member
    exact member

theorem immediate_restrict {X : Type u} (s : Finset X) {c d : C} (f : c ⟶ d) :
    (immediate s c).restrict f = immediate s d := rfl

theorem immediate_singleton {X : Type u} (x : X) (c : C) :
    immediate {x} c = Behavior.pure (B := constant X) x := rfl

theorem holds_immediate {X : Type u} (P : Finset X → Prop) (s : Finset X) (c : C) :
    Holds (fun _ => P) (immediate s c) ↔ P s :=
  ⟨fun safe => safe c (𝟙 c), fun safe _ _ => safe⟩

def finiteBranch {X Y : Type u} (g : X → Finset Y) : constant (C := C) X ⟶ diagram (constant Y) where
  app c := ↾fun x => immediate (g x) c

theorem finiteBranch_component {X Y : Type u} [DecidableEq Y] (g : X → Finset Y) {c d : C}
    (R : Behavior (constant X) c) (f : c ⟶ d) :
    ((kleisli (finiteBranch g)).app c R).app f = (R.app f).biUnion g := by
  rw [kleisli_component]
  ext b
  simp [finiteBranch, immediate]

theorem finiteBranch_immediate {X Y : Type u} [DecidableEq Y]
    (g : X → Finset Y) (s : Finset X) (c : C) :
    (kleisli (finiteBranch g)).app c (immediate s c) = immediate (s.biUnion g) c := by
  apply Behavior.ext
  intro d f
  exact finiteBranch_component g (immediate s c) f

theorem finite_pullPredicate {X Y : Type u} [DecidableEq Y]
    (g : X → Finset Y) (P : Finset Y → Prop) (c : C) (s : Finset X) :
    pullPredicate (finiteBranch g) (fun _ => P) c s ↔ P (s.biUnion g) := by
  unfold pullPredicate
  apply iff_of_eq
  apply congrArg P
  ext b
  simp [finiteBranch, immediate]

theorem finite_family_pullback {X Y : Type u} [DecidableEq Y]
    (g : X → Finset Y) (P : Finset Y → Prop) :
    CategoryOfElements.map (kleisli (finiteBranch (C := C) g)) ⋙ family (fun _ => P) =
      family (fun _ s => P (s.biUnion g)) :=
  (family_pullback (finiteBranch g) (fun _ => P)).trans
    (family_congr _ _ (finite_pullPredicate g P))

/-- Every future generator fiber is empty, so delayed output is impossible too. -/
theorem free_empty_of_absent {A : C ⥤ Type u} (P : Predicate A) {c : C} (R : Behavior A c)
    (absent : ∀ d (f : c ⟶ d), ¬Holds P (R.restrict f))
    (E : Behavior (family P) ((diagram A).elementsMk c R)) : E = Behavior.empty := by
  apply empty_tail_unique (R := E)
  intro y f
  refine ⟨fun h => ?_⟩
  apply absent y.1 f.val
  change Holds P ((diagram A).map f.val R)
  rw [f.property]
  exact h.down.down

theorem free_immediate_empty {X : Type u} (P : Finset X → Prop) (s : Finset X) (c : C)
    (absent : ¬P s)
    (E : Behavior (family (fun _ => P)) ((diagram (constant X)).elementsMk c (immediate s c))) :
    E = Behavior.empty := by
  apply free_empty_of_absent (fun _ => P) (immediate s c) _ E
  intro d f safe
  exact absent ((holds_immediate P s d).mp safe)

end MinervaOrder.FutureEvidence.Safety

/-- info: 'MinervaOrder.FutureEvidence.Safety.constantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.constantMap

/-- info: 'MinervaOrder.FutureEvidence.Safety.constantMap_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.constantMap_component

/-- info: 'MinervaOrder.FutureEvidence.Safety.immediate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.immediate

/-- info: 'MinervaOrder.FutureEvidence.Safety.immediate_restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.immediate_restrict

/-- info: 'MinervaOrder.FutureEvidence.Safety.immediate_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.immediate_singleton

/-- info: 'MinervaOrder.FutureEvidence.Safety.holds_immediate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.holds_immediate

/-- info: 'MinervaOrder.FutureEvidence.Safety.finiteBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.finiteBranch

/-- info: 'MinervaOrder.FutureEvidence.Safety.finiteBranch_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.finiteBranch_component

/-- info: 'MinervaOrder.FutureEvidence.Safety.finiteBranch_immediate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.finiteBranch_immediate

/-- info: 'MinervaOrder.FutureEvidence.Safety.finite_pullPredicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.finite_pullPredicate

/-- info: 'MinervaOrder.FutureEvidence.Safety.finite_family_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.finite_family_pullback

/-- info: 'MinervaOrder.FutureEvidence.Safety.free_empty_of_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.free_empty_of_absent

/-- info: 'MinervaOrder.FutureEvidence.Safety.free_immediate_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.free_immediate_empty

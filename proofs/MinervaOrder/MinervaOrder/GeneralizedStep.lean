/-
Generalized step presentations.

The question. A finite family records which event sets are configurations,
but it does not record which event sets may occur as one simultaneous step.
The missing relation is exactly characterized by typing, reflexivity,
forward inclusion, and decomposition through every intermediate subset.

What the module owns:

* left-closed configurations and generalized steps induced by an arbitrary
  enabling relation;
* `StepAxioms`, the typed S0--S3 boundary for a family and a candidate step
  relation;
* `enablingOfStep`, the impure enabling relation reconstructed from an S0--S3
  presentation;
* `stepAxioms_iff_exists_presentation`, the exact representation theorem in
  both directions;
* singleton serialization of every declared step and equality of proper-step
  and singleton-step reachability, with a list witness carrying exact
  endpoints;
* `pureEnablingOfFamily`, the canonical pure enabling relation and its exact
  `IntervalStep` presentation;
* the two-event square separating pure completion from a relation with the
  same singleton steps.

Non-claims. No rootedness or reachable-state scope, event labels,
right-hereditary asymmetric-event reconstruction, or infinite configuration
semantics is formalized here. The general S0--S3 converse construction remains
impure: an enabling witness may overlap its target.
-/
import MinervaOrder.FloorFamily

namespace MinervaOrder

namespace GeneralizedStep

open FloorFamily

variable {α : Type*} [DecidableEq α]

abbrev Config (α : Type*) := Finset α

abbrev StepRelation (α : Type*) := Config α → Config α → Prop

/-- Every target subset has an enabling witness inside the configuration. -/
def LeftClosed (enable : StepRelation α) (x : Config α) : Prop :=
  ∀ z, z ⊆ x → ∃ w, w ⊆ x ∧ enable w z

/-- A generalized step preserves all enabling witnesses from its source. -/
def InducedStep (enable : StepRelation α) (x y : Config α) : Prop :=
  x ⊆ y ∧ ∀ z, z ⊆ y → ∃ w, w ⊆ x ∧ enable w z

/-- A relation is typed by the family and decomposes through every subset
between the endpoints of a declared step. -/
structure StepAxioms (C : Family α) (step : StepRelation α) : Prop where
  refl : ∀ x ∈ C, step x x
  typed : ∀ {x y}, step x y → x ∈ C ∧ y ∈ C
  forward : ∀ {x y}, step x y → x ⊆ y
  interval : ∀ {x y z}, step x z → x ⊆ y → y ⊆ z → y ∈ C ∧ step x y ∧ step y z

/-- An enabling relation presents exactly the declared configurations and
steps. -/
structure Presents (C : Family α) (step enable : StepRelation α) : Prop where
  configs : ∀ x, x ∈ C ↔ LeftClosed enable x
  steps : ∀ x y, step x y ↔ InducedStep enable x y

/-- The interval completion determined by a configuration family. -/
def IntervalStep (C : Family α) (x y : Config α) : Prop :=
  x ⊆ y ∧ ∀ z, x ⊆ z → z ⊆ y → z ∈ C

/-- Pure enabling witnesses do not overlap their targets. -/
def PureEnabling (enable : StepRelation α) : Prop :=
  ∀ {w z}, enable w z → Disjoint w z

/-- A pure enabling relation presents exactly the family and step relation. -/
def PureStepPresentation (C : Family α) (step : StepRelation α) : Prop :=
  ∃ enable, PureEnabling enable ∧ Presents C step enable

/-- The one-event fragment of a step relation. -/
def SingletonPart (step : StepRelation α) (x y : Config α) : Prop :=
  step x y ∧ (y \ x).card = 1

/-- The non-reflexive fragment used for reachability. -/
def ProperPart (step : StepRelation α) (x y : Config α) : Prop :=
  step x y ∧ x ≠ y

/-- A nonempty list witness for a singleton serialization. The source is
carried by the type; `states` contains its successors. -/
structure SingletonSerialization (step : StepRelation α) (x y : Config α) where
  states : List (Config α)
  chain : (x :: states).IsChain (SingletonPart step)
  endpoint : (x :: states).getLast (List.cons_ne_nil _ _) = y

/-- The impure enabling relation reconstructed from a step presentation. -/
def enablingOfStep (C : Family α) (step : StepRelation α) (w z : Config α) : Prop :=
  w ∈ C ∧ w ∪ z ∈ C ∧ step w (w ∪ z)

/-- The pure enabling relation reconstructed from a configuration family. -/
def pureEnablingOfFamily (C : Family α) (w z : Config α) : Prop :=
  Disjoint w z ∧ w ∪ z ∈ C

omit [DecidableEq α] in
theorem inducedStep_refl {enable : StepRelation α} {x : Config α}
    (hx : LeftClosed enable x) : InducedStep enable x x :=
  ⟨Finset.Subset.rfl, hx⟩

omit [DecidableEq α] in
theorem inducedStep_leftClosed {enable : StepRelation α} {x y : Config α}
    (hxy : InducedStep enable x y) : LeftClosed enable x := by
  intro z hzx
  exact hxy.2 z (hzx.trans hxy.1)

omit [DecidableEq α] in
theorem inducedStep_rightClosed {enable : StepRelation α} {x y : Config α}
    (hxy : InducedStep enable x y) : LeftClosed enable y := by
  intro z hzy
  obtain ⟨w, hwx, hwz⟩ := hxy.2 z hzy
  exact ⟨w, hwx.trans hxy.1, hwz⟩

omit [DecidableEq α] in
theorem inducedStep_interval {enable : StepRelation α} {x y z : Config α}
    (hxz : InducedStep enable x z) (hxy : x ⊆ y) (hyz : y ⊆ z) :
    LeftClosed enable y ∧ InducedStep enable x y ∧ InducedStep enable y z := by
  have hy : LeftClosed enable y := by
    intro u huy
    obtain ⟨w, hwx, hwu⟩ := hxz.2 u (huy.trans hyz)
    exact ⟨w, hwx.trans hxy, hwu⟩
  have hstepXY : InducedStep enable x y := by
    refine ⟨hxy, fun u huy => ?_⟩
    exact hxz.2 u (huy.trans hyz)
  have hstepYZ : InducedStep enable y z := by
    refine ⟨hyz, fun u huz => ?_⟩
    obtain ⟨w, hwx, hwu⟩ := hxz.2 u huz
    exact ⟨w, hwx.trans hxy, hwu⟩
  exact ⟨hy, hstepXY, hstepYZ⟩

omit [DecidableEq α] in
theorem StepAxioms.of_presents {C : Family α} {step enable : StepRelation α}
    (h : Presents C step enable) : StepAxioms C step where
  refl x hx := h.steps x x |>.2 (inducedStep_refl (h.configs x |>.1 hx))
  typed {x y} hxy := by
    have hi := h.steps x y |>.1 hxy
    exact ⟨h.configs x |>.2 (inducedStep_leftClosed hi),
      h.configs y |>.2 (inducedStep_rightClosed hi)⟩
  forward {x y} hxy := (h.steps x y |>.1 hxy).1
  interval {x y z} hxz hxy hyz := by
    obtain ⟨hy, hstepXY, hstepYZ⟩ := inducedStep_interval (h.steps x z |>.1 hxz) hxy hyz
    exact ⟨h.configs y |>.2 hy, h.steps x y |>.2 hstepXY, h.steps y z |>.2 hstepYZ⟩

theorem StepAxioms.leftClosed_enablingOfStep_iff {C : Family α}
    {step : StepRelation α} (h : StepAxioms C step) (x : Config α) :
    LeftClosed (enablingOfStep C step) x ↔ x ∈ C := by
  constructor
  · intro hx
    obtain ⟨w, hwx, _, hwUnion, _⟩ := hx x Finset.Subset.rfl
    rwa [Finset.union_eq_right.mpr hwx] at hwUnion
  · intro hx z hzx
    refine ⟨x, Finset.Subset.rfl, hx, ?_, ?_⟩
    · rwa [Finset.union_eq_left.mpr hzx]
    · simpa [Finset.union_eq_left.mpr hzx] using h.refl x hx

theorem StepAxioms.inducedStep_enablingOfStep_iff {C : Family α}
    {step : StepRelation α} (h : StepAxioms C step) (x y : Config α) :
    InducedStep (enablingOfStep C step) x y ↔ step x y := by
  constructor
  · rintro ⟨hxy, htargets⟩
    obtain ⟨w, hwx, _, _, hwStep⟩ := htargets y Finset.Subset.rfl
    have hwy : w ⊆ y := hwx.trans hxy
    rw [Finset.union_eq_right.mpr hwy] at hwStep
    exact (h.interval hwStep hwx hxy).2.2
  · intro hstep
    have htyped := h.typed hstep
    refine ⟨h.forward hstep, fun z hzy => ?_⟩
    have hinterval := h.interval hstep Finset.subset_union_left
      (Finset.union_subset (h.forward hstep) hzy)
    exact ⟨x, Finset.Subset.rfl, htyped.1, hinterval.1, hinterval.2.1⟩

theorem StepAxioms.presents_enablingOfStep {C : Family α} {step : StepRelation α}
    (h : StepAxioms C step) : Presents C step (enablingOfStep C step) where
  configs x := (h.leftClosed_enablingOfStep_iff x).symm
  steps x y := (h.inducedStep_enablingOfStep_iff x y).symm

/-- **Exact generalized-step representation.** S0--S3 hold exactly when
some enabling relation presents the family and the full step relation. -/
theorem stepAxioms_iff_exists_presentation (C : Family α) (step : StepRelation α) :
    StepAxioms C step ↔ ∃ enable, Presents C step enable := by
  constructor
  · intro h
    exact ⟨enablingOfStep C step, h.presents_enablingOfStep⟩
  · rintro ⟨enable, h⟩
    exact StepAxioms.of_presents h

/-! ## Serialization and reachability -/

theorem singletonReach_iff_exists_serialization (step : StepRelation α) (x y : Config α) :
    Relation.ReflTransGen (SingletonPart step) x y ↔
      Nonempty (SingletonSerialization step x y) := by
  constructor
  · intro hreach
    obtain ⟨states, hchain, hend⟩ :=
      List.exists_isChain_cons_of_relationReflTransGen hreach
    exact ⟨⟨states, hchain, hend⟩⟩
  · rintro ⟨serialization⟩
    rw [← serialization.endpoint]
    exact List.relationReflTransGen_of_exists_isChain_cons
      serialization.states serialization.chain rfl

theorem StepAxioms.singletonStep_of_step {C : Family α} {step : StepRelation α}
    (h : StepAxioms C step) {x y z : Config α} (hstep : step x y)
    (hxz : x ⊆ z) (hzy : z ⊆ y) {e : α} (he : e ∈ y \ z) :
    SingletonPart step z (insert e z) := by
  have hzStepY := (h.interval hstep hxz hzy).2.2
  have hInsertY : insert e z ⊆ y := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | haz
    · exact Finset.mem_sdiff.mp he |>.1
    · exact hzy haz
  have hstepInsert := (h.interval hzStepY (Finset.subset_insert e z) hInsertY).2.1
  exact ⟨hstepInsert, by simp [Finset.mem_sdiff.mp he |>.2]⟩

theorem StepAxioms.singletonReach {C : Family α} {step : StepRelation α}
    (h : StepAxioms C step) {x y : Config α} (hstep : step x y) :
    Relation.ReflTransGen (SingletonPart step) x y := by
  refine Finset.strongInductionOn
    (p := fun y => ∀ {x}, step x y → Relation.ReflTransGen (SingletonPart step) x y)
    y ?_ hstep
  intro y ih x hxy
  by_cases hEq : x = y
  · subst y
    exact Relation.ReflTransGen.refl
  · have hproper : x ⊂ y :=
      Finset.ssubset_iff_subset_ne.mpr ⟨h.forward hxy, hEq⟩
    obtain ⟨e, hey, hxErase⟩ := Finset.ssubset_iff_exists_subset_erase.mp hproper
    have hdecomposition := h.interval hxy hxErase (Finset.erase_subset e y)
    exact Relation.ReflTransGen.tail
      (ih (y.erase e) (Finset.erase_ssubset hey) hdecomposition.2.1)
      ⟨hdecomposition.2.2, by simp [Finset.sdiff_erase_self hey]⟩

theorem StepAxioms.singletonSerialization {C : Family α}
    {step : StepRelation α} (h : StepAxioms C step) {x y : Config α}
    (hstep : step x y) : Nonempty (SingletonSerialization step x y) :=
  (singletonReach_iff_exists_serialization step x y).mp (h.singletonReach hstep)

theorem StepAxioms.properReach_iff_singletonReach {C : Family α}
    {step : StepRelation α} (h : StepAxioms C step) (x y : Config α) :
    Relation.ReflTransGen (ProperPart step) x y ↔
      Relation.ReflTransGen (SingletonPart step) x y := by
  constructor
  · intro hreach
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih => exact ih.trans (h.singletonReach hbc.1)
  · intro hreach
    exact hreach.mono fun a b hsingleton =>
      ⟨hsingleton.1, fun hab => by
        subst b
        simpa [SingletonPart] using hsingleton.2⟩

/-! ## Pure completion -/

omit [DecidableEq α] in
theorem intervalStep_axioms (C : Family α) : StepAxioms C (IntervalStep C) where
  refl x hx := by
    refine ⟨Finset.Subset.rfl, fun z hxz hzx => ?_⟩
    have hzx' : z = x := Finset.Subset.antisymm hzx hxz
    simpa [hzx'] using hx
  typed {x y} hxy :=
    ⟨hxy.2 x Finset.Subset.rfl hxy.1,
      hxy.2 y hxy.1 Finset.Subset.rfl⟩
  forward {x y} hxy := hxy.1
  interval {x y z} hxz hxy hyz := by
    refine ⟨hxz.2 y hxy hyz, ?_, ?_⟩
    · exact ⟨hxy, fun u hxu huy => hxz.2 u hxu (huy.trans hyz)⟩
    · exact ⟨hyz, fun u hyu huz => hxz.2 u (hxy.trans hyu) huz⟩

theorem pureEnablingOfFamily_isPure (C : Family α) :
    PureEnabling (pureEnablingOfFamily C) :=
  fun h => h.1

theorem leftClosed_pureEnablingOfFamily_iff (C : Family α) (x : Config α) :
    LeftClosed (pureEnablingOfFamily C) x ↔ x ∈ C := by
  constructor
  · intro hx
    obtain ⟨w, hwx, hdisjoint, hwUnion⟩ := hx x Finset.Subset.rfl
    have hw : w = ∅ := by
      apply Finset.Subset.antisymm
      · intro a haw
        simpa using Finset.disjoint_left.mp hdisjoint haw (hwx haw)
      · exact Finset.empty_subset w
    simpa [hw] using hwUnion
  · intro hx z hzx
    refine ⟨x \ z, Finset.sdiff_subset, ?_, ?_⟩
    · exact Finset.sdiff_disjoint
    · simpa [pureEnablingOfFamily, Finset.sdiff_union_of_subset hzx] using hx

theorem inducedStep_iff_intervalStep_of_pure {C : Family α} {enable : StepRelation α}
    (hpure : PureEnabling enable)
    (hconfigs : ∀ x, x ∈ C ↔ LeftClosed enable x) (x y : Config α) :
    InducedStep enable x y ↔ IntervalStep C x y := by
  constructor
  · intro hxy
    refine ⟨hxy.1, fun z hxz hzy => hconfigs z |>.2 ?_⟩
    exact (inducedStep_interval hxy hxz hzy).1
  · intro hxy
    refine ⟨hxy.1, fun z hzy => ?_⟩
    have hxUnion : x ⊆ x ∪ z := Finset.subset_union_left
    have hUnionY : x ∪ z ⊆ y := Finset.union_subset hxy.1 hzy
    have hclosed := hconfigs (x ∪ z) |>.1 (hxy.2 (x ∪ z) hxUnion hUnionY)
    obtain ⟨w, hwUnion, hwz⟩ := hclosed z Finset.subset_union_right
    refine ⟨w, ?_, hwz⟩
    intro a haw
    rcases Finset.mem_union.mp (hwUnion haw) with hax | haz
    · exact hax
    · exact False.elim (Finset.disjoint_left.mp (hpure hwz) haw haz)

theorem pureEnablingOfFamily_presents (C : Family α) :
    Presents C (IntervalStep C) (pureEnablingOfFamily C) where
  configs x := (leftClosed_pureEnablingOfFamily_iff C x).symm
  steps x y := (inducedStep_iff_intervalStep_of_pure
    (pureEnablingOfFamily_isPure C)
    (fun z => (leftClosed_pureEnablingOfFamily_iff C z).symm) x y).symm

theorem intervalStep_pure (C : Family α) :
    PureStepPresentation C (IntervalStep C) :=
  ⟨pureEnablingOfFamily C, pureEnablingOfFamily_isPure C,
    pureEnablingOfFamily_presents C⟩

omit [DecidableEq α] in
theorem PureStepPresentation.stepAxioms {C : Family α} {step : StepRelation α}
    (h : PureStepPresentation C step) : StepAxioms C step := by
  obtain ⟨enable, -, hpresents⟩ := h
  exact StepAxioms.of_presents hpresents

theorem PureStepPresentation.unique {C : Family α} {step₁ step₂ : StepRelation α}
    (h₁ : PureStepPresentation C step₁) (h₂ : PureStepPresentation C step₂) :
    step₁ = step₂ := by
  obtain ⟨enable₁, hpure₁, hpresents₁⟩ := h₁
  obtain ⟨enable₂, hpure₂, hpresents₂⟩ := h₂
  funext x y
  apply propext
  exact (hpresents₁.steps x y).trans <|
    (inducedStep_iff_intervalStep_of_pure hpure₁ hpresents₁.configs x y).trans <|
    (inducedStep_iff_intervalStep_of_pure hpure₂ hpresents₂.configs x y).symm.trans <|
    (hpresents₂.steps x y).symm

theorem pureStepPresentation_iff_eq_intervalStep {C : Family α} {step : StepRelation α} :
    PureStepPresentation C step ↔ step = IntervalStep C := by
  constructor
  · intro h
    exact h.unique (intervalStep_pure C)
  · rintro rfl
    exact intervalStep_pure C

/-! ## Two-event separator -/

/-- All configurations on two named events. -/
def squareFamily : Family (Fin 2) := Finset.univ.powerset

/-- Reflexive and one-event steps on the two-event square. -/
def serialSquareStep : StepRelation (Fin 2) := fun x y =>
  x ∈ squareFamily ∧ y ∈ squareFamily ∧ x ⊆ y ∧ (y \ x).card ≤ 1

theorem serialSquareStep_axioms : StepAxioms squareFamily serialSquareStep := by
  constructor
  · intro x
    simp [serialSquareStep, squareFamily]
  · rintro x y ⟨hx, hy, -, -⟩
    exact ⟨hx, hy⟩
  · rintro x y ⟨-, -, hxy, -⟩
    exact hxy
  · rintro x y z ⟨hx, hz, hxz, hcard⟩ hxy hyz
    have hcardXY : (y \ x).card ≤ 1 :=
      (Finset.card_le_card (Finset.sdiff_subset_sdiff hyz Finset.Subset.rfl)).trans hcard
    have hcardYZ : (z \ y).card ≤ 1 :=
      (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hxy)).trans hcard
    have hy : y ∈ squareFamily := by simp [squareFamily]
    exact ⟨hy, ⟨hx, hy, hxy, hcardXY⟩, ⟨hy, hz, hyz, hcardYZ⟩⟩

theorem square_singletonPart_eq :
    ∀ x y, SingletonPart (IntervalStep squareFamily) x y ↔
      SingletonPart serialSquareStep x y := by
  intro x y
  constructor
  · rintro ⟨hxy, hcard⟩
    exact ⟨⟨hxy.2 x Finset.Subset.rfl hxy.1,
      hxy.2 y hxy.1 Finset.Subset.rfl, hxy.1, hcard.le⟩, hcard⟩
  · rintro ⟨⟨-, -, hxy, -⟩, hcard⟩
    exact ⟨⟨hxy, fun z _ _ => by simp [squareFamily]⟩, hcard⟩

theorem square_largeStep_separates :
    IntervalStep squareFamily ∅ Finset.univ ∧
      ¬serialSquareStep ∅ Finset.univ := by
  simp [IntervalStep, serialSquareStep, squareFamily]

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.GeneralizedStep.inducedStep_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.inducedStep_refl

/-- info: 'MinervaOrder.GeneralizedStep.inducedStep_leftClosed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.inducedStep_leftClosed

/-- info: 'MinervaOrder.GeneralizedStep.inducedStep_rightClosed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.inducedStep_rightClosed

/-- info: 'MinervaOrder.GeneralizedStep.inducedStep_interval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.inducedStep_interval

/-- info: 'MinervaOrder.GeneralizedStep.StepAxioms.of_presents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.StepAxioms.of_presents

/-- info: 'MinervaOrder.GeneralizedStep.StepAxioms.leftClosed_enablingOfStep_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.StepAxioms.leftClosed_enablingOfStep_iff

/-- info: 'MinervaOrder.GeneralizedStep.StepAxioms.inducedStep_enablingOfStep_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.StepAxioms.inducedStep_enablingOfStep_iff

/-- info: 'MinervaOrder.GeneralizedStep.StepAxioms.presents_enablingOfStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.StepAxioms.presents_enablingOfStep

/-- info: 'MinervaOrder.GeneralizedStep.stepAxioms_iff_exists_presentation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.stepAxioms_iff_exists_presentation

/-- info: 'MinervaOrder.GeneralizedStep.StepAxioms.singletonStep_of_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.StepAxioms.singletonStep_of_step

/-- info: 'MinervaOrder.GeneralizedStep.singletonReach_iff_exists_serialization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.singletonReach_iff_exists_serialization

/-- info: 'MinervaOrder.GeneralizedStep.StepAxioms.singletonReach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.StepAxioms.singletonReach

/-- info: 'MinervaOrder.GeneralizedStep.StepAxioms.singletonSerialization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.StepAxioms.singletonSerialization

/-- info: 'MinervaOrder.GeneralizedStep.StepAxioms.properReach_iff_singletonReach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.StepAxioms.properReach_iff_singletonReach

/-- info: 'MinervaOrder.GeneralizedStep.intervalStep_axioms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.intervalStep_axioms

/-- info: 'MinervaOrder.GeneralizedStep.PureStepPresentation.stepAxioms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.PureStepPresentation.stepAxioms

/-- info: 'MinervaOrder.GeneralizedStep.intervalStep_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.intervalStep_pure

/-- info: 'MinervaOrder.GeneralizedStep.PureStepPresentation.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.PureStepPresentation.unique

/-- info: 'MinervaOrder.GeneralizedStep.pureStepPresentation_iff_eq_intervalStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.pureStepPresentation_iff_eq_intervalStep

/-- info: 'MinervaOrder.GeneralizedStep.serialSquareStep_axioms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.serialSquareStep_axioms

/-- info: 'MinervaOrder.GeneralizedStep.square_singletonPart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.square_singletonPart_eq

/-- info: 'MinervaOrder.GeneralizedStep.square_largeStep_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.square_largeStep_separates

/-- info: 'MinervaOrder.GeneralizedStep.pureEnablingOfFamily_isPure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.pureEnablingOfFamily_isPure

/-- info: 'MinervaOrder.GeneralizedStep.leftClosed_pureEnablingOfFamily_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.leftClosed_pureEnablingOfFamily_iff

/-- info: 'MinervaOrder.GeneralizedStep.inducedStep_iff_intervalStep_of_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.inducedStep_iff_intervalStep_of_pure

/-- info: 'MinervaOrder.GeneralizedStep.pureEnablingOfFamily_presents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GeneralizedStep.pureEnablingOfFamily_presents

end GeneralizedStep

end MinervaOrder

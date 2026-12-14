import Minerva.Affect.Formation
import Minerva.Affect.StableAppend.Substitution
import Minerva.Affect.ScheduleBank.Basic
import MinervaOrder.FutureEvidenceBaseTail
import MinervaOrder.FutureEvidenceAssignmentBase
import MinervaOrder.FutureEvidenceCut
import MinervaOrder.FutureEvidenceLiftedFree
import Mathlib.CategoryTheory.Category.Preorder

/-!
# A nested assignment call over the retained whole packet

A functor from the current small world category to Nat supplies logical release
times. Element bases inherit this clock by projection. The identity Nat clock
recovers the scheduled-source interpretation. No thinness, faithfulness or
progress hypothesis is required. A finite bank is pure constructor data. Its
complete events form the inner source; the local assignment supplies their
release times. The inner boundary reads that assignment, rather than
interpreting a bank as an extension.
The old packet is retained independently of the local source and profile.
-/

namespace Minerva.Affect.StableAppend.NestedAssignment

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open scoped Classical

variable {C : Type} [Category C] (clock : C ⥤ Nat)
variable {D : Type} (V : D → Type)

noncomputable local instance : DecidableEq (Σ p : D, V p) := Classical.decEq _

/-- The stable history records the whole returned packet. -/
abbrev history : C ⥤ Type := (Functor.const C).obj D

/-- A pure dependent family over the whole packet, retaining the current worlds. -/
def valueDiagram : (history (C := C) (D := D)).Elements ⥤ Type where
  obj x := V x.2
  map f := ↾fun v => cast (congrArg V f.property) v
  map_id _ := by ext v; rfl
  map_comp f g := by
    ext v
    exact eq_of_heq ((cast_heq _ _).trans
      (((cast_heq _ _).trans (cast_heq _ _)).symm))

/-- Complete existing bank events, with values in the actual dependent fibre. -/
def eventDiagram : (history (C := C) (D := D)).Elements ⥤ Type where
  obj x := ScheduleBank.Event (V x.2)
  map f := ↾fun e => ⟨e.release, cast (congrArg V f.property) e.value⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro e
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro e
    exact congrArg (ScheduleBank.Event.mk e.release)
      (eq_of_heq ((cast_heq _ _).trans
        (((cast_heq _ _).trans (cast_heq _ _)).symm)))

/-- The second signed boundary is formed on the genuine new profile index. -/
abbrev innerTail : Formation.Tail (eventDiagram (C := C) V) := .assignment

abbrev innerComputation : Formation.Computation (innerTail (C := C) V) :=
  .free (.constant (innerTail (C := C) V) (valueDiagram (C := C) V))

private abbrev sourceOver {B : C ⥤ Type} (h : B ⟶ history (C := C) (D := D)) :=
  reindex h (eventDiagram (C := C) V)

private abbrev valueOver {B : C ⥤ Type} (h : B ⟶ history (C := C) (D := D)) :=
  reindex h (valueDiagram (C := C) V)

private abbrev tailOver {B : C ⥤ Type} (h : B ⟶ history (C := C) (D := D)) :
    Formation.Tail (sourceOver V h) := .assignment

private abbrev computationOver {B : C ⥤ Type} (h : B ⟶ history (C := C) (D := D)) :
    Formation.Computation (tailOver V h) :=
  .free (.constant (tailOver V h) (valueOver V h))

private abbrev innerValues {B : C ⥤ Type} (h : B ⟶ history (C := C) (D := D)) :=
  CategoryOfElements.π (totalFunctor (tailOver V h).context) ⋙ valueOver V h

variable {B : C ⥤ Type}

private def releaseCosieve (h : B ⟶ history (C := C) (D := D))
    (x : (totalFunctor (tailOver V h).context).Elements) (release : Nat) : Cosieve x where
  arrows {d} _ := release ≤ clock.obj d.1.1
  closed {_ _} {_} g inside := Nat.le_trans inside (leOfHom (clock.map g.val.val))

private theorem releaseCosieve_restrict (h : B ⟶ history (C := C) (D := D))
    {x y : (totalFunctor (tailOver V h).context).Elements} (f : x ⟶ y) (release : Nat) :
    (releaseCosieve clock V h x release).restrict f = releaseCosieve clock V h y release := rfl

private def singletonMember (h : B ⟶ history (C := C) (D := D))
    (x : (singletonContext (tailOver V h).context).Elements) :
    x.2.1 ∈ (Behavior.pure (B := sourceOver V h) x.2.1).app (𝟙 x.1) := by
  rw [Behavior.pure_current]
  exact Finset.mem_singleton_self _

private def boundaryRelease (h : B ⟶ history (C := C) (D := D))
    (x : (singletonContext (tailOver V h).context).Elements) : Nat :=
  x.2.2.app (𝟙 x.1) x.2.1 (singletonMember V h x)

private theorem boundaryRelease_natural (h : B ⟶ history (C := C) (D := D))
    {x y : (singletonContext (tailOver V h).context).Elements} (f : x ⟶ y) :
    boundaryRelease V h y = boundaryRelease V h x := by
  let w : (MembershipTransport.generators (tailOver V h).context).obj
      ((CategoryOfElements.map (unitLift (tailOver V h).context)).obj x) :=
    ⟨x.2.1, singletonMember V h x⟩
  have law := Assignment.lookup_natural
    ((CategoryOfElements.map (unitLift (tailOver V h).context)).map f) w
  have same : (MembershipTransport.generators (tailOver V h).context).map
      ((CategoryOfElements.map (unitLift (tailOver V h).context)).map f) w =
      ⟨y.2.1, singletonMember V h y⟩ := by
    apply Subtype.ext
    exact congrArg Sigma.fst f.property
  exact (congrArg (Assignment.lookup y.2.2) same).symm.trans law

private theorem boundaryValue_natural (h : B ⟶ history (C := C) (D := D))
    {x y : (singletonContext (tailOver V h).context).Elements} (f : x ⟶ y) :
    (innerValues V h).map ((CategoryOfElements.map (unitLift (tailOver V h).context)).map f)
        x.2.1.value = y.2.1.value :=
  congrArg ScheduleBank.Event.value (congrArg Sigma.fst f.property)

private noncomputable def bodyOver (h : B ⟶ history (C := C) (D := D)) :
    Body (computationOver V h).interpret where
  app x := ↾fun _ =>
    (Behavior.pure (B := innerValues V h)
      (c := (CategoryOfElements.map (unitLift (tailOver V h).context)).obj x) x.2.1.value).mask
      (releaseCosieve clock V h ((CategoryOfElements.map (unitLift (tailOver V h).context)).obj x)
        (boundaryRelease V h x))
  naturality x y f := by
    ext u
    cases u
    change ((Behavior.pure (B := innerValues V h)
      (c := (CategoryOfElements.map (unitLift (tailOver V h).context)).obj y) y.2.1.value).mask
      (releaseCosieve clock V h ((CategoryOfElements.map (unitLift (tailOver V h).context)).obj y)
        (boundaryRelease V h y))) = ((Behavior.pure (B := innerValues V h)
      (c := (CategoryOfElements.map (unitLift (tailOver V h).context)).obj x) x.2.1.value).mask
      (releaseCosieve clock V h ((CategoryOfElements.map (unitLift (tailOver V h).context)).obj x)
        (boundaryRelease V h x))).restrict
      ((CategoryOfElements.map (unitLift (tailOver V h).context)).map f)
    rw [Behavior.restrict_mask, releaseCosieve_restrict, Behavior.restrict_pure,
      boundaryValue_natural V h f, boundaryRelease_natural V h f]

/-- The inner pure boundary reads the chosen local assignment at its actual event. -/
noncomputable def body : Body (innerComputation (C := C) V).interpret :=
  bodyOver clock V (𝟙 (history (C := C) (D := D)))

private noncomputable def innerOver (h : B ⟶ history (C := C) (D := D)) :
    Section (computationOver V h).interpret.A :=
  (computationOver V h).extension.1 (bodyOver clock V h)

private theorem assignment_bodyIndex (h : B ⟶ history (C := C) (D := D))
    (x : (totalFunctor (tailOver V h).context).Elements)
    (w : (MembershipTransport.generators (tailOver V h).context).obj x) :
    (bodyIndex (tailOver V h).context (tailOver V h).negative).app x.1 ⟨x.2, w⟩ =
      ⟨w.val, x.2.2.restrict (singleton_included x.2.1 w.val w.property)⟩ := by
  have first := congrArg (fun k => k.app x.1 ⟨x.2, w⟩)
    (bodyIndex_argument (tailOver V h).context (tailOver V h).negative)
  have second := congrArg (fun k => k.app x.1 ⟨x.2, w⟩)
    (bodyIndex_lift (tailOver V h).context (tailOver V h).negative)
  exact Sigma.ext first (Sigma.mk.inj second).2

private theorem reindex_current_heq
    {C : Type} [Category C] {K : C ⥤ Type} {L : C ⥤ Type} {f g : K ⟶ L}
    (same : f = g) (W : L.Elements ⥤ Type) (x : K.Elements)
    (R : Behavior W ((CategoryOfElements.map f).obj x)) :
    (((eqToHom (congrArg (fun k => reindex k (FutureEvidence.diagram W)) same)).app x R).app
      (𝟙 ((CategoryOfElements.map g).obj x))) ≍ R.app (𝟙 _) := by
  subst g
  rfl

private theorem chosen_current (h : B ⟶ history (C := C) (D := D))
    (x : (totalFunctor (tailOver V h).context).Elements)
    (w : (MembershipTransport.generators (tailOver V h).context).obj x) :
    ((chosenMap (computationOver V h).family (bodyOver clock V h)).app x w).app (𝟙 x) =
      if x.2.2.app (𝟙 x.1) w.val w.property ≤ clock.obj x.1.1 then {w.val.value} else ∅ := by
  classical
  let z : (tailContext (tailOver V h).context).Elements :=
    ⟨x.1, (choose (tailOver V h).context).app x.1 ⟨x.2, w⟩⟩
  let selected : Behavior (innerValues V h)
      ((CategoryOfElements.map (smallerTail (tailOver V h).context (tailOver V h).negative)).obj z) :=
    ((bodyOver clock V h).precompose
      (CategoryOfElements.map (bodyIndex (tailOver V h).context (tailOver V h).negative)) ≫
      eqToHom (congrArg (fun k => reindex k (computationOver V h).interpret.A)
        (bodyIndex_lift (tailOver V h).context (tailOver V h).negative))).app
      ⟨x.1, ⟨x.2, w⟩⟩ PUnit.unit
  have future := ((PositiveValueFamily.constant (tailOver V h).negative
      (valueOver V h)).transport).free_future (𝟙 z)
    selected
  change (((PositiveValueFamily.constant (tailOver V h).negative (valueOver V h)).transport.free.f.app
    z selected).app (𝟙 x)) = _
  have current :
      (((PositiveValueFamily.constant (tailOver V h).negative (valueOver V h)).transport.free.f.app
        z selected).app (𝟙 x)) = selected.app (𝟙 _) := by
    have upperId : (CategoryOfElements.map (largerTail (tailOver V h).context)).map
        (𝟙 z) = 𝟙 x := by apply CategoryOfElements.ext; rfl
    have lowerId : (CategoryOfElements.map
        (smallerTail (tailOver V h).context (tailOver V h).negative)).map (𝟙 z) = 𝟙 _ := by
      apply CategoryOfElements.ext
      rfl
    rw [upperId, lowerId] at future
    change _ = (selected.app (𝟙 _)).image id at future
    exact future.trans Finset.image_id
  rw [current]
  have selectedCurrent := reindex_current_heq
    (bodyIndex_lift (tailOver V h).context (tailOver V h).negative) (innerValues V h)
    ⟨x.1, ⟨x.2, w⟩⟩
    ((bodyOver clock V h).app
      ((CategoryOfElements.map (bodyIndex (tailOver V h).context (tailOver V h).negative)).obj
        ⟨x.1, ⟨x.2, w⟩⟩) PUnit.unit)
  apply (eq_of_heq selectedCurrent).trans
  let y := (CategoryOfElements.map
    (bodyIndex (tailOver V h).context (tailOver V h).negative)).obj ⟨x.1, ⟨x.2, w⟩⟩
  change (((Behavior.pure (B := innerValues V h)
      (c := (CategoryOfElements.map (unitLift (tailOver V h).context)).obj y) y.2.1.value).mask
    (releaseCosieve clock V h ((CategoryOfElements.map (unitLift (tailOver V h).context)).obj y)
      (boundaryRelease V h y))).app (𝟙 _)) = _
  have yEq : y = ⟨x.1, ⟨w.val,
      x.2.2.restrict (singleton_included x.2.1 w.val w.property)⟩⟩ :=
    Sigma.ext rfl (heq_of_eq (assignment_bodyIndex V h x w))
  have releaseEq : boundaryRelease V h y = x.2.2.app (𝟙 x.1) w.val w.property := by
    rw [yEq]
    rfl
  have valueEq : y.2.1.value = w.val.value := by
    exact congrArg ScheduleBank.Event.value
      (congrArg Sigma.fst (assignment_bodyIndex V h x w))
  have worldEq : ((CategoryOfElements.map (unitLift (tailOver V h).context)).obj y).1.1 =
      x.1.1 := by rw [yEq]; rfl
  by_cases ready : x.2.2.app (𝟙 x.1) w.val w.property ≤ clock.obj x.1.1
  · simp only [Behavior.mask, releaseCosieve, releaseEq, worldEq, if_pos ready]
    rw [Behavior.pure_current, valueEq]
    all_goals rfl
  · simp only [Behavior.mask, releaseCosieve, releaseEq, worldEq, if_neg ready]
    all_goals rfl

private theorem inner_current (h : B ⟶ history (C := C) (D := D))
    (x : (totalFunctor (tailOver V h).context).Elements) :
    ((innerOver clock V h).app x PUnit.unit).app (𝟙 x) =
      (x.2.1.app (𝟙 x.1)).attach.biUnion (fun w =>
        if x.2.2.app (𝟙 x.1) w.val w.property ≤ clock.obj x.1.1 then {w.val.value} else ∅) := by
  classical
  change (((classify (evidence (computationOver V h).family (bodyOver clock V h))).app x
    PUnit.unit).join).app (𝟙 x) = _
  change ((evidence (computationOver V h).family (bodyOver clock V h)).app x).biUnion
    (fun r => r.app (𝟙 x)) = _
  rw [evidence_app]
  ext v
  constructor
  · intro member
    obtain ⟨r, retained, member⟩ := Finset.mem_biUnion.mp member
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp retained
    rw [chosen_current] at member
    exact Finset.mem_biUnion.mpr ⟨w, hw, member⟩
  · intro member
    obtain ⟨w, retained, member⟩ := Finset.mem_biUnion.mp member
    refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨w, retained, rfl⟩, ?_⟩
    rw [chosen_current]
    exact member

/-- This is the selected signed extension, before any bank is supplied. -/
noncomputable def inner : Section (innerComputation (C := C) V).interpret.A :=
  (innerComputation (C := C) V).extension.1 (body clock V)

private theorem event_cast_mem (bank : (p : D) → ScheduleBank.Bank (V p))
    {p q : D} (same : p = q) (e : ScheduleBank.Event (V p))
    (member : e ∈ (bank p).toFinset) :
    (⟨e.release, cast (congrArg V same) e.value⟩ : ScheduleBank.Event (V q)) ∈
      (bank q).toFinset := by
  cases same
  exact member

private noncomputable def eventProfileOver (h : B ⟶ history (C := C) (D := D))
    (bank : (p : D) → ScheduleBank.Bank (V p)) :
    Section (FutureEvidence.diagram (sourceOver V h)) where
  app x := ↾fun _ => {
    app {y} _ := (bank (h.app y.1 y.2)).toFinset
    transport := by
      intro y z f g e member
      exact event_cast_mem V bank ((CategoryOfElements.map h).map g).property e member }
  naturality _ _ _ := rfl

private def releaseAssignmentOver (h : B ⟶ history (C := C) (D := D)) {x : B.Elements}
    (Q : Behavior (sourceOver V h) x) : Assignment Q where
  app _ e _ := e.release
  coherent _ _ _ _ := rfl

private noncomputable def bankIndexOver (h : B ⟶ history (C := C) (D := D))
    (bank : (p : D) → ScheduleBank.Bank (V p)) :
    B.Elements ⥤ (totalFunctor (tailOver V h).context).Elements where
  obj x := ⟨x, ⟨(eventProfileOver V h bank).app x PUnit.unit,
    releaseAssignmentOver V h ((eventProfileOver V h bank).app x PUnit.unit)⟩⟩
  map f := CategoryOfElements.homMk _ _ f (by
    apply Sigma.ext
    · rfl
    · rfl)
  map_id _ := by apply CategoryOfElements.ext; rfl
  map_comp _ _ := by apply CategoryOfElements.ext; rfl

private noncomputable def evaluateOver (h : B ⟶ history (C := C) (D := D))
    (bank : (p : D) → ScheduleBank.Bank (V p)) :
    Section (FutureEvidence.diagram (valueOver V h)) where
  app x := ↾fun _ => ((innerOver clock V h).app ((bankIndexOver V h bank).obj x) PUnit.unit).precompose
    (bankIndexOver V h bank)
  naturality x y f := by
    ext u
    cases u
    have law := (innerOver clock V h).naturality_apply ((bankIndexOver V h bank).map f) PUnit.unit
    change (innerOver clock V h).app ((bankIndexOver V h bank).obj y) PUnit.unit =
      ((innerOver clock V h).app ((bankIndexOver V h bank).obj x) PUnit.unit).restrict
        ((bankIndexOver V h bank).map f) at law
    change ((innerOver clock V h).app ((bankIndexOver V h bank).obj y) PUnit.unit).precompose
        (bankIndexOver V h bank) =
      (((innerOver clock V h).app ((bankIndexOver V h bank).obj x) PUnit.unit).precompose
        (bankIndexOver V h bank)).restrict f
    rw [law]
    rfl

private theorem evaluateOver_app (h : B ⟶ history (C := C) (D := D))
    (bank : (p : D) → ScheduleBank.Bank (V p)) {x y : B.Elements} (f : x ⟶ y) :
    (((evaluateOver clock V h bank).app x PUnit.unit).app f) =
      (ScheduleBank.Bank.query (bank (h.app y.1 y.2)) (clock.obj y.1)).toFinset := by
  classical
  have natural := (innerOver clock V h).naturality_apply ((bankIndexOver V h bank).map f) PUnit.unit
  have component := congrArg
    (fun R => R.app (𝟙 ((bankIndexOver V h bank).obj y))) natural
  change ((innerOver clock V h).app ((bankIndexOver V h bank).obj y) PUnit.unit).app
      (𝟙 ((bankIndexOver V h bank).obj y)) =
    ((innerOver clock V h).app ((bankIndexOver V h bank).obj x) PUnit.unit).app
      ((bankIndexOver V h bank).map f ≫ 𝟙 ((bankIndexOver V h bank).obj y)) at component
  change ((innerOver clock V h).app ((bankIndexOver V h bank).obj x) PUnit.unit).app
    ((bankIndexOver V h bank).map f) = _
  rw [Category.comp_id] at component
  rw [← component]
  rw [inner_current]
  change (bank (h.app y.1 y.2)).toFinset.attach.biUnion (fun e =>
      if e.val.release ≤ clock.obj y.1 then {e.val.value} else ∅) = _
  ext v
  rw [Finset.mem_biUnion, List.mem_toFinset, ScheduleBank.Bank.mem_query]
  constructor
  · rintro ⟨e, _, member⟩
    by_cases released : e.val.release ≤ clock.obj y.1
    · rw [if_pos released, Finset.mem_singleton] at member
      exact ⟨e.val, List.mem_toFinset.mp e.property, released, member.symm⟩
    · rw [if_neg released] at member
      exact (Finset.notMem_empty _ member).elim
  · rintro ⟨e, member, released, rfl⟩
    refine ⟨⟨e, List.mem_toFinset.mpr member⟩, Finset.mem_attach _ _, ?_⟩
    rw [if_pos released]
    exact Finset.mem_singleton_self _

/-- The inner source includes every complete event, before its release is observed. -/
noncomputable def eventProfile (bank : (p : D) → ScheduleBank.Bank (V p)) :
    Section (FutureEvidence.diagram (eventDiagram (C := C) V)) :=
  eventProfileOver V (𝟙 (history (C := C) (D := D))) bank

/-- The local assignment is generated from the release stored in the actual event. -/
def releaseAssignment {x : (history (C := C) (D := D)).Elements}
    (Q : Behavior (eventDiagram (C := C) V) x) : Assignment Q :=
  releaseAssignmentOver V (𝟙 (history (C := C) (D := D))) Q

/-- Evaluate the selected inner extension at the generated profile and local assignment. -/
noncomputable def evaluate (bank : (p : D) → ScheduleBank.Bank (V p)) :
    Section (FutureEvidence.diagram (valueDiagram (C := C) V)) :=
  evaluateOver clock V (𝟙 (history (C := C) (D := D))) bank

/-- The nested signed call agrees with the bank at every future endpoint. -/
theorem evaluate_app (bank : (p : D) → ScheduleBank.Bank (V p))
    {x y : (history (C := C) (D := D)).Elements} (f : x ⟶ y) :
    (((evaluate clock V bank).app x PUnit.unit).app f) =
      (ScheduleBank.Bank.query (bank y.2) (clock.obj y.1)).toFinset :=
  evaluateOver_app clock V (𝟙 (history (C := C) (D := D))) bank f

variable {A : C ⥤ Type} (outer : Formation.Tail A)

/-- Independent append retains the whole packet alongside the older signed tail. -/
abbrev retainedTail : Formation.Tail A := .append outer (.constant (history (C := C) (D := D)))

abbrev retainedContext : C ⥤ Type := totalFunctor (retainedTail (D := D) outer).context

/-- This formed projection, rather than a supplied stability certificate, selects history. -/
def packetDescriptor :
    Formation.Substitution (retainedTail (D := D) outer) (.constant (history (C := C) (D := D))) :=
  .snd outer (.constant (history (C := C) (D := D)))

def historyMap : retainedContext (D := D) outer ⟶ history (C := C) (D := D) where
  app _ := ↾fun b => b.2.2
  naturality _ _ _ := rfl

/-- The source of the nested call is an actual context-base pullback. -/
abbrev localSource : (retainedContext (D := D) outer).Elements ⥤ Type :=
  reindex (historyMap (D := D) outer) (eventDiagram (C := C) V)

abbrev localTail : Formation.Tail (localSource V outer) := .assignment

abbrev localComputation : Formation.Computation (localTail V outer) :=
  .free (.constant (localTail V outer) (reindex (historyMap (D := D) outer) (valueDiagram (C := C) V)))

noncomputable def localBody : Body (localComputation V outer).interpret :=
  bodyOver clock V (historyMap (D := D) outer)

/-- The inner extension is formed directly over the actual retained context. -/
noncomputable def localInner : Section (localComputation V outer).interpret.A :=
  (localComputation V outer).extension.1 (localBody clock V outer)

noncomputable def localProfile (bank : (p : D) → ScheduleBank.Bank (V p)) :
    Section (FutureEvidence.diagram (localSource V outer)) :=
  eventProfileOver V (historyMap (D := D) outer) bank

theorem localProfile_pullback (bank : (p : D) → ScheduleBank.Bank (V p)) :
    localProfile V outer bank =
      (eventProfile V bank).precompose (CategoryOfElements.map (historyMap (D := D) outer)) ≫
        (FutureEvidence.contextIso (historyMap (D := D) outer) (eventDiagram (C := C) V)).hom := rfl

/-- The concrete input to the inner extension keeps the original retained parent in its index. -/
noncomputable def localPoint (bank : (p : D) → ScheduleBank.Bank (V p)) :
    (retainedContext (D := D) outer).Elements ⥤
      (totalFunctor (localTail V outer).context).Elements :=
  bankIndexOver V (historyMap (D := D) outer) bank

/-- The directly formed call reads arbitrary local labels, before choosing the bank instance. -/
theorem localInner_current (x : (totalFunctor (localTail V outer).context).Elements) :
    ((localInner clock V outer).app x PUnit.unit).app (𝟙 x) =
      (x.2.1.app (𝟙 x.1)).attach.biUnion (fun w =>
        if x.2.2.app (𝟙 x.1) w.val w.property ≤ clock.obj x.1.1 then {w.val.value} else ∅) :=
  inner_current clock V (historyMap (D := D) outer) x

/-- Evaluate the directly formed inner signed call, with the original parent still in its index. -/
noncomputable def localEvaluate (bank : (p : D) → ScheduleBank.Bank (V p)) :
    Section (FutureEvidence.diagram (reindex (historyMap (D := D) outer) (valueDiagram (C := C) V))) :=
  evaluateOver clock V (historyMap (D := D) outer) bank

theorem localEvaluate_call (bank : (p : D) → ScheduleBank.Bank (V p))
    (x : (retainedContext (D := D) outer).Elements) :
    (localEvaluate clock V outer bank).app x PUnit.unit =
      ((localInner clock V outer).app ((localPoint V outer bank).obj x) PUnit.unit).precompose
        (localPoint V outer bank) := rfl

theorem localEvaluate_app (bank : (p : D) → ScheduleBank.Bank (V p))
    {x y : (retainedContext (D := D) outer).Elements} (f : x ⟶ y) :
    ((localEvaluate clock V outer bank).app x PUnit.unit).app f =
      (ScheduleBank.Bank.query (bank y.2.2.2) (clock.obj y.1)).toFinset :=
  evaluateOver_app clock V (historyMap (D := D) outer) bank f

/-- The source and result comparisons are the actual context-base profile comparison. -/
theorem localEvaluate_pullback (bank : (p : D) → ScheduleBank.Bank (V p)) :
    localEvaluate clock V outer bank =
      (evaluate clock V bank).precompose (CategoryOfElements.map (historyMap (D := D) outer)) ≫
        (FutureEvidence.contextIso (historyMap (D := D) outer) (valueDiagram (C := C) V)).hom := by
  ext x u
  cases u
  apply Behavior.ext
  intro y f
  change ((localEvaluate clock V outer bank).app x PUnit.unit).app f =
    ((evaluate clock V bank).app ((CategoryOfElements.map (historyMap (D := D) outer)).obj x)
      PUnit.unit).app ((CategoryOfElements.map (historyMap (D := D) outer)).map f)
  exact (localEvaluate_app clock V outer bank f).trans
    (evaluate_app clock V bank ((CategoryOfElements.map (historyMap (D := D) outer)).map f)).symm

noncomputable def assignmentComparison :
    Assignment.assign (localSource V outer) ≅
      BaseSubstitution.native (historyMap (D := D) outer) (eventDiagram (C := C) V) ⋙
        Assignment.assign (eventDiagram (C := C) V) :=
  Assignment.baseIso (historyMap (D := D) outer)

abbrev olderContext : C ⥤ Type := tailContext (retainedTail (D := D) outer).context

abbrev olderLower : olderContext (D := D) outer ⟶ retainedContext (D := D) outer :=
  smallerTail (retainedTail (D := D) outer).context (retainedTail (D := D) outer).negative

abbrev olderUpper : olderContext (D := D) outer ⟶ retainedContext (D := D) outer :=
  largerTail (retainedTail (D := D) outer).context

/-- The formed packet projection agrees across the actual older restriction. -/
theorem history_square :
    olderLower (D := D) outer ≫ historyMap outer =
      olderUpper (D := D) outer ≫ historyMap outer := rfl

/-- The local pure sources agree because the whole packet agrees, not because the old tail is invertible. -/
theorem olderSource_eq :
    reindex (olderLower (D := D) outer) (localSource V outer) =
      reindex (olderUpper (D := D) outer) (localSource V outer) := rfl

/-- Compare the two real pulled assignment dictionaries through their common direct source. -/
noncomputable def olderLift :
    NegativeMap
      (BaseSubstitution.negativeTail (olderUpper (D := D) outer)
        (Assignment.assignTail (localSource V outer)))
      (BaseSubstitution.negativeTail (olderLower (D := D) outer)
        (Assignment.assignTail (localSource V outer))) :=
  (Assignment.baseNegativePull (A := localSource V outer) (olderUpper (D := D) outer)).comp
    (Assignment.baseNegativePush (A := localSource V outer) (olderLower (D := D) outer))

/-- Lifting the old restriction commutes with the new local negative restriction. -/
theorem older_new_restrict
    (x : (Refinement.diagram
      (reindex (olderUpper (D := D) outer) (localSource V outer))).Elements)
    (assignment :
      (BaseSubstitution.native (olderUpper (D := D) outer) (localSource V outer) ⋙
        Assignment.assign (localSource V outer)).obj ⟨x.1, x.2.upper⟩) :
    (olderLift V outer).map.app ⟨x.1, x.2.lower⟩
        ((BaseSubstitution.negativeTail (olderUpper (D := D) outer)
          (Assignment.assignTail (localSource V outer))).restriction.app x assignment) =
      (BaseSubstitution.negativeTail (olderLower (D := D) outer)
          (Assignment.assignTail (localSource V outer))).restriction.app x
        ((olderLift V outer).map.app ⟨x.1, x.2.upper⟩ assignment) :=
  (congrArg (fun α => α.app x assignment) (olderLift V outer).preserves).symm

abbrev packetValues : (totalFunctor outer.context).Elements ⥤ Type :=
  CategoryOfElements.π (totalFunctor outer.context) ⋙ history (C := C) (D := D)

abbrev jointValues : (totalFunctor outer.context).Elements ⥤ Type :=
  CategoryOfElements.π (totalFunctor outer.context) ⋙ history (C := C) (D := Σ p : D, V p)

def packetFamily : PositiveValueFamily outer.negative (packetValues (D := D) outer) :=
  PositiveValueFamily.constant outer.negative (history (C := C) (D := D))

def jointFamily : PositiveValueFamily outer.negative (jointValues V outer) :=
  PositiveValueFamily.constant outer.negative (history (C := C) (D := Σ p : D, V p))

private def insertPacket (p : D) : totalFunctor outer.context ⟶ retainedContext (D := D) outer where
  app _ := ↾fun parent => ⟨parent.1, ⟨parent.2, p⟩⟩
  naturality _ _ _ := rfl

private def tagPacket :
    reindex (historyMap (D := D) outer) (valueDiagram (C := C) V) ⟶
      CategoryOfElements.π (retainedContext (D := D) outer) ⋙ history (C := C) (D := Σ p : D, V p) where
  app x := ↾fun v => ⟨x.2.2.2, v⟩
  naturality x y f := by
    ext v
    exact Sigma.ext
      (((CategoryOfElements.map (historyMap (D := D) outer)).map f).property.symm)
      (cast_heq _ _)

private noncomputable def generatorProfile (bank : (p : D) → ScheduleBank.Bank (V p))
    (x : (totalFunctor outer.context).Elements) (p : D) : Behavior (jointValues V outer) x :=
  (((localEvaluate clock V outer bank).app
      ((CategoryOfElements.map (insertPacket outer p)).obj x) PUnit.unit).map
    (tagPacket V outer)).precompose (CategoryOfElements.map (insertPacket outer p))

private theorem generatorProfile_future (bank : (p : D) → ScheduleBank.Bank (V p))
    {x y : (totalFunctor outer.context).Elements} (f : x ⟶ y) (p : D) :
    (generatorProfile clock V outer bank x p).app f =
      ((bank p).query (clock.obj y.1)).toFinset.image (fun v => (⟨p, v⟩ : Σ p : D, V p)) := by
  change (((localEvaluate clock V outer bank).app
      ((CategoryOfElements.map (insertPacket outer p)).obj x) PUnit.unit).app
        ((CategoryOfElements.map (insertPacket outer p)).map f)).image
      ((tagPacket V outer).app ((CategoryOfElements.map (insertPacket outer p)).obj y)) = _
  rw [localEvaluate_app]
  rfl

/-- The constructed nested call is compatible with the older boundary on whole packets. -/
noncomputable def generator (bank : (p : D) → ScheduleBank.Bank (V p)) :
    PositiveValueMap (packetFamily (D := D) outer) (jointFamily V outer).free.toValue where
  map := {
    app x := ↾fun p => generatorProfile clock V outer bank x p
    naturality x y f := by
      ext p
      apply Behavior.ext
      intro z g
      change (generatorProfile clock V outer bank y p).app g =
        (generatorProfile clock V outer bank x p).app (f ≫ g)
      rw [generatorProfile_future, generatorProfile_future] }
  preserves := by
    ext x p
    let lower := CategoryOfElements.map (smallerTail outer.context outer.negative)
    let upper := CategoryOfElements.map (largerTail outer.context)
    let low := lower.obj x
    let high := upper.obj x
    have same :
        ((generatorProfile clock V outer bank low p).precompose lower).map
            (jointFamily V outer).transport =
          (generatorProfile clock V outer bank high p).precompose upper := by
      apply Behavior.ext
      intro y f
      change ((generatorProfile clock V outer bank low p).app (lower.map f)).image id =
        (generatorProfile clock V outer bank high p).app (upper.map f)
      rw [generatorProfile_future, generatorProfile_future]
      exact Finset.image_id
    change (((generatorProfile clock V outer bank low p).precompose lower).map
        (jointFamily V outer).transport).extendContext (largerTail outer.context) =
      generatorProfile clock V outer bank high p
    rw [same, Behavior.extendContext_precompose]

/-- Every future output retains the actual whole packet that selected the inner call. -/
theorem generator_future (bank : (p : D) → ScheduleBank.Bank (V p))
    {x y : (totalFunctor outer.context).Elements} (f : x ⟶ y) (p : D) :
    (((generator clock V outer bank).map.app x p).app f) =
      ((bank p).query (clock.obj y.1)).toFinset.image (fun v => (⟨p, v⟩ : Σ p : D, V p)) :=
  generatorProfile_future clock V outer bank f p

/-- The free lift reuses the established positive free universal property. -/
noncomputable def freeMap (bank : (p : D) → ScheduleBank.Bank (V p)) :
    PositiveMap (packetFamily (D := D) outer).free (jointFamily V outer).free :=
  (generator clock V outer bank).extend

theorem freeMap_pure (bank : (p : D) → ScheduleBank.Bank (V p))
    (x : (totalFunctor outer.context).Elements) (p : D) :
    (freeMap clock V outer bank).map.f.app x (Behavior.pure p) = (generator clock V outer bank).map.app x p :=
  (generator clock V outer bank).extend_pure x p

/-- Composing this constructed call with an outer signed extension preserves that chosen extension. -/
theorem call_preserves_extension (bank : (p : D) → ScheduleBank.Bank (V p))
    (boundary : Body (monad.free.obj (packetValues (D := D) outer))) :
    extend (packetFamily (D := D) outer).free boundary ≫ (freeMap clock V outer bank).map.f =
      extend (jointFamily V outer).free (mapBody (freeMap clock V outer bank).map boundary) :=
  AlgebraicSection.extend_map_of_algebraic (freeMap clock V outer bank) boundary

end Minerva.Affect.StableAppend.NestedAssignment


/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.history

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.valueDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.valueDiagram

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.eventDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.eventDiagram

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.innerTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.innerTail

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.innerComputation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.innerComputation

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.body

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.inner

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.eventProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.eventProfile

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.releaseAssignment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.releaseAssignment

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.evaluate

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.evaluate_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.evaluate_app

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.retainedTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.retainedTail

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.retainedContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.retainedContext

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.packetDescriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.packetDescriptor

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.historyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.historyMap

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.localSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.localSource

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.localTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.localTail

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.localComputation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.localComputation

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.localBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.localBody

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.localInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.localInner

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.localProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.localProfile

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.localProfile_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.localProfile_pullback

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.localPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.localPoint

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.localInner_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.localInner_current

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.localEvaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.localEvaluate

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.localEvaluate_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.localEvaluate_call

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.localEvaluate_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.localEvaluate_app

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.localEvaluate_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.localEvaluate_pullback

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.assignmentComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.assignmentComparison

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.olderContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.olderContext

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.olderLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.olderLower

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.olderUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.olderUpper

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.history_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.history_square

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.olderSource_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.olderSource_eq

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.olderLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.olderLift

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.older_new_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.older_new_restrict

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.packetValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.packetValues

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.jointValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.jointValues

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.packetFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.packetFamily

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.jointFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.jointFamily

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.generator

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.generator_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.generator_future

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.freeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.freeMap

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.freeMap_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.freeMap_pure

/-- info: 'Minerva.Affect.StableAppend.NestedAssignment.call_preserves_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignment.call_preserves_extension

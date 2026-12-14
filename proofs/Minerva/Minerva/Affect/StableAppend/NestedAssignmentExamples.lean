import Minerva.Affect.StableAppend.NestedAssignment
import MinervaOrder.FutureEvidenceAssignment
import MinervaOrder.FutureEvidenceReturnKernel

/-! Nonpure nested calls retain whole dependent packets across two signed boundaries. -/

noncomputable section

namespace Minerva.Affect.StableAppend.NestedAssignmentExamples

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open scoped Classical

private abbrev packet : Type := Σ n : Fin 3, StableAppend.Vector (fun n : Fin 3 => n.val + 1)
  (fun _ _ => Bool) n

private abbrev child (p : packet) : Type := Fin (p.1.val + 2)

noncomputable local instance : DecidableEq packet := Classical.decEq _
noncomputable local instance : DecidableEq Unit := Classical.decEq _
noncomputable local instance : DecidableEq (Fin 3) := Classical.decEq _
noncomputable local instance (p : packet) : DecidableEq (child p) := Classical.decEq _

private def bank (p : packet) : ScheduleBank.Bank (child p) :=
  [⟨1, ⟨0, by omega⟩⟩,
   ⟨if p.2 ⟨0, Nat.zero_lt_succ _⟩ then 5 else 8, ⟨p.1.val + 1, by omega⟩⟩]

private def first (p : packet) : ScheduleBank.Event (child p) := ⟨1, ⟨0, by omega⟩⟩
private def second (p : packet) : ScheduleBank.Event (child p) :=
  ⟨if p.2 ⟨0, Nat.zero_lt_succ _⟩ then 5 else 8, ⟨p.1.val + 1, by omega⟩⟩

private def point (p : packet) (n : Nat) :
    (NestedAssignment.history (C := Nat) (D := packet)).Elements := ⟨n, p⟩

/-- The actual inner input has two complete events, and is never a pure return. -/
theorem input_not_pure (p : packet)
    (e : (NestedAssignment.eventDiagram (C := Nat) child).obj (point p 0)) :
    (NestedAssignment.eventProfile (C := Nat) child bank).app (point p 0) PUnit.unit ≠ Behavior.pure e := by
  intro same
  have firstMember : first p ∈
      ((NestedAssignment.eventProfile (C := Nat) child bank).app (point p 0) PUnit.unit).app (𝟙 (point p 0)) := by
    change first p ∈ (bank p).toFinset
    simp only [bank, first, List.mem_toFinset, List.mem_cons, true_or]
  have secondMember : second p ∈
      ((NestedAssignment.eventProfile (C := Nat) child bank).app (point p 0) PUnit.unit).app (𝟙 (point p 0)) := by
    change second p ∈ (bank p).toFinset
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  rw [same, Behavior.pure_current] at firstMember secondMember
  have equal := (Finset.mem_singleton.mp firstMember).trans
    (Finset.mem_singleton.mp secondMember).symm
  have releases := congrArg ScheduleBank.Event.release equal
  change 1 = (if p.2 ⟨0, Nat.zero_lt_succ _⟩ then 5 else 8) at releases
  split at releases <;> omega

/-- The evaluated call has no current output, although its events are retained for later worlds. -/
theorem output_not_pure (p : packet) (value : child p) :
    (NestedAssignment.evaluate (𝟭 Nat) child bank).app (point p 0) PUnit.unit ≠ Behavior.pure value := by
  intro same
  have component := congrArg (fun R => R.app (𝟙 (point p 0))) same
  rw [NestedAssignment.evaluate_app, Behavior.pure_current] at component
  have secondPositive : 0 < (second p).release := by
    change 0 < (if p.2 ⟨0, Nat.zero_lt_succ _⟩ then 5 else 8)
    split <;> omega
  have emptyQuery : (bank p).query 0 = [] := by
    change ScheduleBank.Bank.query [first p, second p] 0 = []
    simp only [ScheduleBank.Bank.query_cons, ScheduleBank.Bank.query_nil,
      if_neg (show ¬(first p).release ≤ 0 by change ¬1 ≤ 0; omega),
      if_neg (Nat.not_le_of_lt secondPositive)]
  change ((bank p).query 0).toFinset = {value} at component
  rw [emptyQuery] at component
  have member : value ∈ ([] : List (child p)).toFinset :=
    component.symm ▸ Finset.mem_singleton_self _
  exact Finset.notMem_empty _ member

private def lowPacket : packet := ⟨1, fun _ => false⟩
private def highPacket : packet := ⟨1, fun i => if i.val = 0 then true else false⟩
private def tick (p : packet) (n : Nat) : point p 0 ⟶ point p n :=
  CategoryOfElements.homMk _ _ (homOfLE (Nat.zero_le n)) rfl

/-- Equal widths do not determine the whole packet's delayed inner result. -/
theorem equal_width_distinct_packets :
    lowPacket.1 = highPacket.1 ∧ lowPacket ≠ highPacket ∧
      (((NestedAssignment.evaluate (𝟭 Nat) child bank).app (point lowPacket 0) PUnit.unit).app
        (tick lowPacket 5)) = {(0 : Fin 3)} ∧
      (((NestedAssignment.evaluate (𝟭 Nat) child bank).app (point highPacket 0) PUnit.unit).app
        (tick highPacket 5)) = {(0 : Fin 3), (2 : Fin 3)} := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro same
    have bits := (Sigma.mk.inj same).2
    have functions : lowPacket.2 = highPacket.2 := eq_of_heq bits
    have head := congrFun functions (0 : Fin 2)
    exact Bool.false_ne_true head
  · rw [NestedAssignment.evaluate_app]
    simp [bank, point, lowPacket, ScheduleBank.Bank.query]
    all_goals rfl
  · rw [NestedAssignment.evaluate_app]
    simp [bank, point, highPacket, ScheduleBank.Bank.query]
    all_goals rfl

private def stoppedClock : Nat ⥤ Nat := (Functor.const Nat).obj 0

/-- A clock need not progress: the complete delayed input survives, while no result is released. -/
theorem constant_clock_retains_delayed_events (p : packet) (endpoint : Nat) :
    (((NestedAssignment.eventProfile (C := Nat) child bank).app (point p 0) PUnit.unit).app
      (tick p endpoint)) = (bank p).toFinset ∧
    (((NestedAssignment.evaluate stoppedClock child bank).app (point p 0) PUnit.unit).app
      (tick p endpoint)) = ∅ := by
  refine ⟨rfl, ?_⟩
  rw [NestedAssignment.evaluate_app]
  change ((bank p).query 0).toFinset = ∅
  have secondPositive : 0 < (second p).release := by
    change 0 < (if p.2 ⟨0, Nat.zero_lt_succ _⟩ then 5 else 8)
    split <;> omega
  have emptyQuery : (bank p).query 0 = [] := by
    change ScheduleBank.Bank.query [first p, second p] 0 = []
    simp only [ScheduleBank.Bank.query_cons, ScheduleBank.Bank.query_nil,
      if_neg (show ¬(first p).release ≤ 0 by change ¬1 ≤ 0; omega),
      if_neg (Nat.not_le_of_lt secondPositive)]
  rw [emptyQuery]
  rfl

private inductive ClockWorld where
  | point

private instance : Category ClockWorld where
  Hom _ _ := Bool
  id _ := false
  comp f g := f || g
  id_comp := by intro _ _ f; cases f <;> rfl
  comp_id := by intro _ _ f; cases f <;> rfl
  assoc := by intro _ _ _ _ f g h; cases f <;> cases g <;> cases h <;> rfl

private abbrev worldValues : ClockWorld ⥤ Type := (Functor.const ClockWorld).obj Unit
private abbrev worldOuter : Formation.Tail worldValues := .constant worldValues
private abbrev unitChild (_ : Unit) : Type := Unit
private def unitBank (_ : Unit) : ScheduleBank.Bank Unit := [⟨0, ()⟩]
private def worldClock : ClockWorld ⥤ Nat := (Functor.const ClockWorld).obj 0

private noncomputable def worldPoint :
    (NestedAssignment.retainedContext (D := Unit) worldOuter).Elements :=
  ⟨.point, ⟨Behavior.pure (), ⟨(), ()⟩⟩⟩

private noncomputable def firstArrow : worldPoint ⟶ worldPoint :=
  CategoryOfElements.homMk _ _ false rfl

private noncomputable def secondArrow : worldPoint ⟶ worldPoint :=
  CategoryOfElements.homMk _ _ true rfl

private noncomputable abbrev livePoint := NestedAssignment.localPoint unitChild worldOuter unitBank

private abbrev liveClock :
    (totalFunctor (NestedAssignment.localTail unitChild worldOuter).context).Elements ⥤ Nat :=
  CategoryOfElements.π (totalFunctor (NestedAssignment.localTail unitChild worldOuter).context) ⋙
    CategoryOfElements.π (NestedAssignment.retainedContext (D := Unit) worldOuter) ⋙ worldClock

private noncomputable abbrev nextPoint :
    (NestedAssignment.history
      (C := (totalFunctor (NestedAssignment.localTail unitChild worldOuter).context).Elements)
      (D := Unit)).Elements :=
  ⟨livePoint.obj worldPoint, ()⟩

private noncomputable def nextFirst : nextPoint ⟶ nextPoint :=
  CategoryOfElements.homMk _ _ (livePoint.map firstArrow) rfl

private noncomputable def nextSecond : nextPoint ⟶ nextPoint :=
  CategoryOfElements.homMk _ _ (livePoint.map secondArrow) rfl

/-- Actual signed element bases keep parallel arrows even when their inherited clock identifies them. -/
theorem element_clock_keeps_parallel_arrows :
    livePoint.map firstArrow ≠ livePoint.map secondArrow ∧
      liveClock.obj (livePoint.obj worldPoint) = 0 ∧
      (((NestedAssignment.evaluate liveClock unitChild unitBank).app nextPoint PUnit.unit).app
        nextFirst) = {()} ∧
      (((NestedAssignment.evaluate liveClock unitChild unitBank).app nextPoint PUnit.unit).app
        nextSecond) = {()} := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro same
    have arrows := congrArg (fun f => f.val.val) same
    exact Bool.false_ne_true arrows
  · rw [NestedAssignment.evaluate_app]
    simp [unitBank, ScheduleBank.Bank.query]
    all_goals rfl
  · rw [NestedAssignment.evaluate_app]
    simp [unitBank, ScheduleBank.Bank.query]
    all_goals rfl

private abbrev tags : Nat ⥤ Type := (Functor.const Nat).obj Bool
private abbrev collapsed : Nat ⥤ Type := (Functor.const Nat).obj Unit
private def collapse : tags ⟶ collapsed where
  app _ := ↾fun _ => ()
  naturality _ _ _ := rfl

private def allTags (n : Nat) : Behavior tags n where
  app _ := (Finset.univ : Finset Bool)
  transport _ _ _ member := member

private def oneTag (n : Nat) : Behavior collapsed n where
  app _ := {()}
  transport _ _ _ member := member

private def falseMember : false ∈ (allTags 0).app (𝟙 0) := Finset.mem_univ (false : Bool)
private def trueMember : true ∈ (allTags 0).app (𝟙 0) := Finset.mem_univ (true : Bool)

private def fresh : Assignment (allTags 0) where
  app _ tag _ := Bool.rec 0 1 (tag : Bool)
  coherent _ _ _ _ := rfl

private def pulled (old : Assignment (oneTag 0)) : Assignment (allTags 0) where
  app f _ _ := old.app f () (Finset.mem_singleton_self _)
  coherent f g _ _ := old.coherent f g () (Finset.mem_singleton_self _)

/-- Fresh assignments after a source collapse need not be the actual pulled dictionary. -/
theorem fresh_source_dictionary_not_pullback :
    (allTags 0).map collapse = oneTag 0 ∧
      ∀ old : Assignment (oneTag 0), fresh ≠ pulled old := by
  constructor
  · apply Behavior.ext
    intro n f
    ext value
    cases value
    constructor
    · intro _
      exact Finset.mem_singleton_self _
    · intro _
      exact Finset.mem_image.mpr ⟨false, Finset.mem_univ (false : Bool), rfl⟩
  · intro old same
    have firstLabel := congrArg (fun a : Assignment (allTags 0) =>
      a.app (𝟙 0) false falseMember) same
    have secondLabel := congrArg (fun a : Assignment (allTags 0) =>
      a.app (𝟙 0) true trueMember) same
    change 0 = old.app (𝟙 0) () _ at firstLabel
    change 1 = old.app (𝟙 0) () _ at secondLabel
    exact (Nat.zero_ne_one (firstLabel.trans secondLabel.symm))

private abbrev oldTail : Formation.Tail tags := .assignment
private abbrev returnValues := NestedAssignment.packetValues (D := packet) oldTail

private def falseTags (n : Nat) : Behavior tags n where
  app _ := {false}
  transport _ _ _ member := member

private def falseIncluded : (falseTags 0).Included (allTags 0) := by
  intro n f tag member
  have same := Finset.mem_singleton.mp member
  subst tag
  exact Finset.mem_univ (false : Bool)

private def oldRefinement : (tailContext oldTail.context).Elements :=
  ⟨0, ⟨⟨falseTags 0, allTags 0, falseIncluded⟩, fresh⟩⟩

private abbrev oldLow :=
  (CategoryOfElements.map (smallerTail oldTail.context oldTail.negative)).obj oldRefinement

private abbrev oldHigh :=
  (CategoryOfElements.map (largerTail oldTail.context)).obj oldRefinement

/-- This map keeps the complete return, but tests a witness of the older profile. -/
private noncomputable def unstableKernel :
    ReturnDisplay.Kernel (𝟙 returnValues) (𝟙 returnValues) where
  map := {
    app x := ↾fun p => {
      app {y} f := if true ∈ x.2.1.app f.val then {p} else ∅
      transport := by
        intro y z f g value member
        change value ∈ (if true ∈ x.2.1.app f.val then {p} else ∅) at member
        split at member
        next present =>
          have same := Finset.mem_singleton.mp member
          subst value
          have later : true ∈ x.2.1.app (f.val ≫ g.val) :=
            x.2.1.transport f.val g.val present
          change p ∈ (if true ∈ x.2.1.app (f.val ≫ g.val) then {p} else ∅)
          rw [if_pos later]
          exact Finset.mem_singleton_self _
        next => exact False.elim (Finset.notMem_empty _ member) }
    naturality x y f := by
      ext p
      apply Behavior.ext
      intro z g
      change (if true ∈ y.2.1.app g.val then {p} else ∅) =
        (if true ∈ x.2.1.app (f.val ≫ g.val) then {p} else ∅)
      rw [← congrArg Sigma.fst f.property]
      rfl }
  support := by
    intro c d p f value member
    change value ∈ (if true ∈ c.2.1.app f.val then {p} else ∅) at member
    split at member
    · exact Finset.mem_singleton.mp member
    · exact False.elim (Finset.notMem_empty _ member)

/-- Retaining every future return index does not supply older-boundary compatibility. -/
theorem return_preserving_not_old_stable :
    ∃ kernel : ReturnDisplay.Kernel (𝟙 returnValues) (𝟙 returnValues),
      ¬ ∃ stable : PositiveValueMap
        (NestedAssignment.packetFamily (D := packet) oldTail)
        (NestedAssignment.packetFamily (D := packet) oldTail).free.toValue,
        stable.map = kernel.map := by
  refine ⟨unstableKernel, ?_⟩
  rintro ⟨stable, same⟩
  have law := stable.preserves_apply oldRefinement lowPacket
  rw [same] at law
  have observed := congrArg (fun R => R.app
    ((CategoryOfElements.map (largerTail oldTail.context)).map (𝟙 oldRefinement))) law
  have future := (NestedAssignment.packetFamily (D := packet) oldTail).transport.free_future
    (𝟙 oldRefinement) (unstableKernel.map.app oldLow lowPacket)
  change (((NestedAssignment.packetFamily (D := packet) oldTail).transport.free.f.app
    oldRefinement (unstableKernel.map.app oldLow lowPacket)).app
      ((CategoryOfElements.map (largerTail oldTail.context)).map (𝟙 oldRefinement))) = _ at observed
  rw [future] at observed
  have lowAbsent : ¬true ∈ oldLow.2.1.app
      ((CategoryOfElements.map (smallerTail oldTail.context oldTail.negative)).map
        (𝟙 oldRefinement)).val := by
    change ¬true ∈ ({false} : Finset Bool)
    exact fun member => Bool.noConfusion (Finset.mem_singleton.mp member)
  have highPresent : true ∈ oldHigh.2.1.app
      ((CategoryOfElements.map (largerTail oldTail.context)).map (𝟙 oldRefinement)).val :=
    Finset.mem_univ (true : Bool)
  have lowEmpty : (unstableKernel.map.app oldLow lowPacket).app
      ((CategoryOfElements.map (smallerTail oldTail.context oldTail.negative)).map
        (𝟙 oldRefinement)) = ∅ := by
    simp only [unstableKernel, TypeCat.ofHom_apply, if_neg lowAbsent]
  have highFull : (unstableKernel.map.app oldHigh lowPacket).app
      ((CategoryOfElements.map (largerTail oldTail.context)).map (𝟙 oldRefinement)) =
      {lowPacket} := by
    simp only [unstableKernel, TypeCat.ofHom_apply, if_pos highPresent]
    all_goals rfl
  change ((unstableKernel.map.app oldLow lowPacket).app
      ((CategoryOfElements.map (smallerTail oldTail.context oldTail.negative)).map
        (𝟙 oldRefinement))).image id =
    (unstableKernel.map.app oldHigh lowPacket).app
      ((CategoryOfElements.map (largerTail oldTail.context)).map (𝟙 oldRefinement)) at observed
  rw [lowEmpty, highFull, Finset.image_empty] at observed
  have member : lowPacket ∈ (∅ : Finset packet) := observed.symm ▸ Finset.mem_singleton_self _
  exact Finset.notMem_empty _ member

end Minerva.Affect.StableAppend.NestedAssignmentExamples


/-- info: 'Minerva.Affect.StableAppend.NestedAssignmentExamples.input_not_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignmentExamples.input_not_pure

/-- info: 'Minerva.Affect.StableAppend.NestedAssignmentExamples.output_not_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignmentExamples.output_not_pure

/-- info: 'Minerva.Affect.StableAppend.NestedAssignmentExamples.equal_width_distinct_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignmentExamples.equal_width_distinct_packets

/-- info: 'Minerva.Affect.StableAppend.NestedAssignmentExamples.fresh_source_dictionary_not_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignmentExamples.fresh_source_dictionary_not_pullback

/-- info: 'Minerva.Affect.StableAppend.NestedAssignmentExamples.return_preserving_not_old_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignmentExamples.return_preserving_not_old_stable

/-- info: 'Minerva.Affect.StableAppend.NestedAssignmentExamples.constant_clock_retains_delayed_events' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignmentExamples.constant_clock_retains_delayed_events

/-- info: 'Minerva.Affect.StableAppend.NestedAssignmentExamples.element_clock_keeps_parallel_arrows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.NestedAssignmentExamples.element_clock_keeps_parallel_arrows

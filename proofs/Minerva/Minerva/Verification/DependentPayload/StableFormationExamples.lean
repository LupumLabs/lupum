import Minerva.Verification.DependentPayload.StableFormation

/-! Actual generated selection data determines the formed child fiber. -/

namespace Minerva.Verification.DependentPayload.StableFormation.Examples

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Aeneas Aeneas.Std Result
open dependent_payload.collection dependent_payload.continuation

private def zeroCompletion : Completion :=
  ⟨⟨.Zero, _root_.DependentPayload.Collection.vector .Zero⟩, .Zero, .Zero true⟩

private def falseCompletion : Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One false, .One .One⟩

private def trueCompletion : Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One true, .One .Two⟩

private def twoCompletion : Completion :=
  ⟨⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩, .Two .Two, .Two .Three⟩

private theorem run_zero : run .Zero 1#usize 0#usize 2#usize =
    ok (.Ok zeroCompletion, 0#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_false : run .One 5#usize 0#usize 8#usize =
    ok (.Ok falseCompletion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_true : run .One 5#usize 1#usize 8#usize =
    ok (.Ok trueCompletion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_two : run .Two 5#usize 4#usize 8#usize =
    ok (.Ok twoCompletion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_capacity : run .One 0#usize 5#usize 0#usize =
    ok (.Err (.Collection .Capacity), 0#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_work : run .One 5#usize 5#usize 4#usize =
    ok (.Err (.Collection .Work), 4#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_selection : run .One 5#usize 5#usize 7#usize =
    ok (.Err (.Selection ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ 5#usize),
      2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_tail : run .One 5#usize 1#usize 5#usize =
    ok (.Err (.Tail ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ (.One true)),
      0#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private abbrev entries := Assignment.TwoWorlds.entries
private abbrev both := Assignment.TwoWorlds.both

private def zeroJoint := formedJoint (A := entries) run_zero (0 : Fin 2) both
private def falseJoint := formedJoint (A := entries) run_false (0 : Fin 2) both
private def trueJoint := formedJoint (A := entries) run_true (0 : Fin 2) both
private def twoJoint := formedJoint (A := entries) run_two (0 : Fin 2) both

/-- Equal child dimensions do not identify the selected numeric occurrences. -/
theorem equal_fibre_distinct_slots :
    run .One 5#usize 0#usize 8#usize = ok (.Ok falseCompletion, 2#usize) ∧
    run .One 5#usize 1#usize 8#usize = ok (.Ok trueCompletion, 2#usize) ∧
    falseJoint.1.down.index = 0#usize ∧ trueJoint.1.down.index = 1#usize ∧
    falseJoint.1.down.selection.selected = .One false ∧
    trueJoint.1.down.selection.selected = .One true ∧
    (_root_.DependentPayload.Collection.decode falseJoint.1.down.selection.selected).1 =
      (_root_.DependentPayload.Collection.decode trueJoint.1.down.selection.selected).1 ∧
    falseJoint.2.down.val = 1 ∧ trueJoint.2.down.val = 2 ∧
    ParentChecked .One falseJoint.1.down ∧ ParentChecked .One trueJoint.1.down := by
  exact ⟨run_false, run_true, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (run_formed (A := entries) run_false (0 : Fin 2) both).1,
    (run_formed (A := entries) run_true (0 : Fin 2) both).1⟩

/-- The generated selected payload fixes each formed fiber and actual child. -/
theorem indexed_fibres_zero_one_two :
    (valueCode (A := entries)).interpret.obj
        (point (0 : Fin 2) both (parentOf 0#usize zeroCompletion)) = ULift (Fin 2) ∧
    (valueCode (A := entries)).interpret.obj
        (point (0 : Fin 2) both (parentOf 1#usize trueCompletion)) = ULift (Fin 3) ∧
    (valueCode (A := entries)).interpret.obj
        (point (0 : Fin 2) both (parentOf 4#usize twoCompletion)) = ULift (Fin 4) ∧
    zeroJoint.2.down.val = 1 ∧ trueJoint.2.down.val = 2 ∧ twoJoint.2.down.val = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A same-size substituted payload or advance cannot satisfy the actual check. -/
theorem swapped_slot_and_advance_rejected :
    ¬ ParentChecked .One ⟨⟨falseCompletion.collected, falseCompletion.selected⟩, 1#usize⟩ ∧
    ¬ _root_.DependentPayload.Continuation.Checked .One 0#usize
        { falseCompletion with advanced := trueCompletion.advanced } ∧
    falseJoint.2 ≠ trueJoint.2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro checked
    have selected := checked.2
    change (some (.One true) : Option Payload) = some (.One false) at selected
    cases selected
  · intro checked
    have advanced := congrArg (fun payload => payload.2.val) checked.2.2
    change (2 : Nat) = 1 at advanced
    omega
  · intro same
    have values := congrArg (fun child => child.down.val) same
    change (1 : Nat) = 2 at values
    omega

/-- No generated normal refusal is turned into a completed parent-child packet. -/
theorem refusals_retain_prefix_without_child :
    RefusalPrefix .One 0#usize 5#usize 0#usize 0#usize (.Collection .Capacity) ∧
    RefusalPrefix .One 5#usize 5#usize 4#usize 4#usize (.Collection .Work) ∧
    RefusalPrefix .One 5#usize 5#usize 7#usize 2#usize
        (.Selection ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ 5#usize) ∧
    RefusalPrefix .One 5#usize 1#usize 5#usize 0#usize
        (.Tail ⟨.One, _root_.DependentPayload.Collection.vector .One⟩ (.One true)) ∧
    formedOutcome (A := entries) run_capacity (0 : Fin 2) both = none ∧
    formedOutcome (A := entries) run_work (0 : Fin 2) both = none ∧
    formedOutcome (A := entries) run_selection (0 : Fin 2) both = none ∧
    formedOutcome (A := entries) run_tail (0 : Fin 2) both = none :=
  ⟨run_refusal run_capacity, run_refusal run_work, run_refusal run_selection,
    run_refusal run_tail,
    formedOutcome_refusal (A := entries) run_capacity (0 : Fin 2) both,
    formedOutcome_refusal (A := entries) run_work (0 : Fin 2) both,
    formedOutcome_refusal (A := entries) run_selection (0 : Fin 2) both,
    formedOutcome_refusal (A := entries) run_tail (0 : Fin 2) both⟩

/-- The packet retains raw collection data, actual advance observation, and work. -/
theorem success_retains_joint_and_allowance :
    trueJoint.1.down.selection = ⟨trueCompletion.collected, .One true⟩ ∧
    trueJoint.1.down.selection.collected.values.val = _root_.DependentPayload.Collection.rows .One ∧
    trueJoint.1.down.index = 1#usize ∧
    trueJoint.2.down.val = (_root_.DependentPayload.Continuation.decode trueCompletion.advanced).2.val ∧
    (2#usize).val = (8#usize).val - (_root_.DependentPayload.Collection.required .One).val - 1 ∧
    formedOutcome (A := entries) run_true (0 : Fin 2) both = some trueJoint ∧
    Minerva.Affect.StableAppend.read
        (Minerva.Affect.StableAppend.jointPacketDescriptor
          (selectedDescriptor (A := entries)).interpret Child)
        ⟨(0 : Fin 2), both⟩ trueJoint = ⟨⟨.One true⟩, trueJoint.2⟩ :=
  ⟨rfl, rfl, rfl, (run_formed (A := entries) run_true (0 : Fin 2) both).2.2.2.1,
    (run_formed (A := entries) run_true (0 : Fin 2) both).2.2.2.2.2.2,
    formedOutcome_success (A := entries) run_true (0 : Fin 2) both, rfl⟩

private abbrev flagTail : Minerva.Affect.Formation.Tail entries :=
  .constant ((Functor.const (Fin 2)).obj Bool)
private abbrev extendedTail : Minerva.Affect.Formation.Tail entries :=
  .append (parentTail (A := entries)) flagTail
private def forgetFlag :
    Minerva.Affect.Formation.Substitution extendedTail (parentTail (A := entries)) :=
  .fst _ _
private abbrev extendedPoint (flag : Bool) :
    (totalFunctor extendedTail.context).Elements :=
  ⟨0, ⟨both, ⟨⟨parentOf 1#usize trueCompletion⟩, flag⟩⟩⟩
private abbrev originalPoint (x : (totalFunctor extendedTail.context).Elements) :=
  (CategoryOfElements.map (totalNatTrans forgetFlag.interpret.map)).obj x
private abbrev advanceWorld : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
private abbrev future : (totalFunctor extendedTail.context).Elements :=
  ⟨1, (totalFunctor extendedTail.context).map advanceWorld (extendedPoint false).2⟩
private abbrev shift : extendedPoint false ⟶ future :=
  CategoryOfElements.homMk _ _ advanceWorld rfl
private abbrev originalShift : originalPoint (extendedPoint false) ⟶ originalPoint future :=
  (CategoryOfElements.map (totalNatTrans forgetFlag.interpret.map)).map shift
private abbrev directChild := (pulledValueCode forgetFlag).interpret
private abbrev originalChild := (valueCode (A := entries)).interpret
private noncomputable abbrev comparison := codeFreeComparison forgetFlag

/-- These two logical outcomes inhabit the actual selected payload's common fiber. -/
private noncomputable abbrev many : Behavior directChild (extendedPoint false) :=
  (Behavior.pure (B := directChild) (c := extendedPoint false) falseJoint.2).union
    (Behavior.pure (B := directChild) (c := extendedPoint false) trueJoint.2)
private noncomputable abbrev originalMany :
    Behavior originalChild (originalPoint (extendedPoint false)) :=
  (Behavior.pure (B := originalChild) (c := originalPoint (extendedPoint false)) falseJoint.2).union
    (Behavior.pure (B := originalChild) (c := originalPoint (extendedPoint false)) trueJoint.2)
private noncomputable abbrev forwarded :
    Behavior originalChild (originalPoint (extendedPoint false)) :=
  comparison.hom.f.app (extendedPoint false) many
private noncomputable abbrev backward : Behavior directChild (extendedPoint false) :=
  comparison.inv.f.app (extendedPoint false) originalMany
private noncomputable abbrev nested :
    Behavior (monad.free.obj directChild).A (extendedPoint false) :=
  (Behavior.pure (B := (monad.free.obj directChild).A) many).union
    (Behavior.pure (B := (monad.free.obj directChild).A)
      (Behavior.pure (B := directChild) (c := extendedPoint false) trueJoint.2))

private theorem pair_image {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (a b : X) (c d : Y) (first : f a = c) (second : f b = d) :
    ({a} ∪ {b} : Finset X).image f = {c, d} := by
  rw [Finset.image_union, Finset.image_singleton, Finset.image_singleton, first, second]
  exact Finset.singleton_union _ _

open scoped Classical in
private theorem forwarded_future :
    forwarded.app originalShift = {falseJoint.2, trueJoint.2} := by
  have law := Minerva.Affect.StableAppend.freeComparison_future
    forgetFlag.interpret (selectedDescriptor (A := entries)).interpret Child shift many
  refine law.trans ?_
  change (({directChild.map shift falseJoint.2} ∪ {directChild.map shift trueJoint.2} :
    Finset (directChild.obj future)).image
      ((eqToHom (value_substitution forgetFlag)).app future)) = _
  have first : directChild.map shift falseJoint.2 = falseJoint.2 := by
    exact (Minerva.Affect.StableAppend.family_map
      (forgetFlag.comp selectedDescriptor).interpret Child shift falseJoint.2).trans rfl
  have second : directChild.map shift trueJoint.2 = trueJoint.2 := by
    exact (Minerva.Affect.StableAppend.family_map
      (forgetFlag.comp selectedDescriptor).interpret Child shift trueJoint.2).trans rfl
  have castFirst : (eqToHom (value_substitution forgetFlag)).app future falseJoint.2 =
      falseJoint.2 := rfl
  have castSecond : (eqToHom (value_substitution forgetFlag)).app future trueJoint.2 =
      trueJoint.2 := rfl
  rw [first, second]
  exact pair_image _ _ _ _ _ castFirst castSecond

open scoped Classical in
private theorem backward_future :
    backward.app shift = {falseJoint.2, trueJoint.2} := by
  have observed := congrArg (fun behavior => behavior.app shift)
    (code_free_backward forgetFlag (extendedPoint false) originalMany)
  refine observed.trans ?_
  change (({originalChild.map originalShift falseJoint.2} ∪
    {originalChild.map originalShift trueJoint.2} :
      Finset (originalChild.obj (originalPoint future))).image
        ((eqToHom (value_substitution forgetFlag).symm).app future)) = _
  have first : originalChild.map originalShift falseJoint.2 = falseJoint.2 := by
    exact (Minerva.Affect.StableAppend.family_map
      (selectedDescriptor (A := entries)).interpret Child originalShift falseJoint.2).trans rfl
  have second : originalChild.map originalShift trueJoint.2 = trueJoint.2 := by
    exact (Minerva.Affect.StableAppend.family_map
      (selectedDescriptor (A := entries)).interpret Child originalShift trueJoint.2).trans rfl
  have castFirst : (eqToHom (value_substitution forgetFlag).symm).app future falseJoint.2 =
      falseJoint.2 := rfl
  have castSecond : (eqToHom (value_substitution forgetFlag).symm).app future trueJoint.2 =
      trueJoint.2 := rfl
  rw [first, second]
  exact pair_image _ _ _ _ _ castFirst castSecond

open scoped Classical in
/-- The admitted projection forgets a flag while preserving formed data and full action. -/
theorem noninjective_code_free_comparison :
    extendedPoint false ≠ extendedPoint true ∧
    originalPoint (extendedPoint false) = originalPoint (extendedPoint true) ∧
    (extendedPoint false).1 ≠ future.1 ∧
    (originalPoint future).2.2.down = parentOf 1#usize trueCompletion ∧
    forwarded.app originalShift = {falseJoint.2, trueJoint.2} ∧
    (forwarded.app originalShift).card = 2 ∧
    backward.app shift = {falseJoint.2, trueJoint.2} ∧
    comparison.inv.f.app (extendedPoint false) forwarded = many ∧
    comparison.hom.f.app (extendedPoint false) backward = originalMany ∧
    falseJoint.2.down.val = 1 ∧ trueJoint.2.down.val = 2 ∧
    comparison.hom.f.app (extendedPoint false) nested.join =
      ((Algebra.reindex (totalNatTrans forgetFlag.interpret.map)).obj
        (monad.free.obj originalChild)).a.app (extendedPoint false)
          (nested.map comparison.hom.f) := by
  refine ⟨?_, rfl, by decide, rfl, forwarded_future, ?_, backward_future,
    Minerva.Affect.StableAppend.freeComparison_left_inverse _ _ _ _ many,
    Minerva.Affect.StableAppend.freeComparison_right_inverse _ _ _ _ originalMany,
    rfl, rfl, code_free_action forgetFlag (extendedPoint false) nested⟩
  · intro same
    exact Bool.false_ne_true (congrArg (fun x => x.2.2.2) same)
  · rw [forwarded_future]
    exact Finset.card_pair swapped_slot_and_advance_rejected.2.2

end Minerva.Verification.DependentPayload.StableFormation.Examples

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.Examples.equal_fibre_distinct_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.Examples.equal_fibre_distinct_slots

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.Examples.indexed_fibres_zero_one_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.Examples.indexed_fibres_zero_one_two

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.Examples.swapped_slot_and_advance_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.Examples.swapped_slot_and_advance_rejected

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.Examples.refusals_retain_prefix_without_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.Examples.refusals_retain_prefix_without_child

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.Examples.success_retains_joint_and_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.Examples.success_retains_joint_and_allowance

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.Examples.noninjective_code_free_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.Examples.noninjective_code_free_comparison

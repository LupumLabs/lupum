import Minerva.Affect.DependentCode.NestedCoherence
import Minerva.Affect.DependentCode.NestedInterpretationSubstitution

/-! Opt-in controls for actual recursive signed prefixes, restrictions, clocks,
and complete whole-packet semantic substitution. -/

namespace Minerva.Affect.DependentCode.NestedCoherenceExamples

open Nested
open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension Minerva.Affect.StableAppend

private abbrev ordinalContext : Context := [⟨.ordinal, .root⟩]
private abbrev ordinal : Expr := .pack .ordinal .root (.field 0)
private abbrev pattern : Expr := .bitsPattern ordinal (.bit true) (.bit false)
private abbrev bitsContext : Context := ordinalContext ++ [⟨.bits, ordinal⟩]

private def ordinalFormed : CtxOK ordinalContext := .append .nil .root
private def ordinalRead : Has ordinalContext ordinal (.read (.packet .ordinal)) :=
  .pack .root (.field rfl .root)
private def bitsFormed : CtxOK bitsContext := .append ordinalFormed ordinalRead
private def retainedOrdinal : Has bitsContext ordinal (.read (.packet .ordinal)) :=
  ordinalRead.weaken_append [⟨.bits, ordinal⟩]

private abbrev threeCalls : Code :=
  .call .ordinal .root (.emit 1 (.ordinalLast .root))
    (.call .bits ordinal (.choice (.emit 2 pattern) (.emit 4 pattern))
      (.call .bits ordinal (.emit 3 (.field 1)) .done))

private def reference : Program [] where
  raw := threeCalls
  context := .nil
  formed := .call .root (.emit (.ordinalLast .root))
    (.call ordinalRead (.choice (.emit (.bitsPattern ordinalRead (.bit true) (.bit false)))
      (.emit (.bitsPattern ordinalRead (.bit true) (.bit false))))
      (.call retainedOrdinal (.emit (.field rfl retainedOrdinal)) .done))

open scoped Classical

private def initial : LawfulPackets [] := LawfulPackets.nil 1
private abbrev firstProducer : Scheduled.Formed [] .ordinal .root (.emit 1 (.ordinalLast .root)) :=
  .emit (.ordinalLast .root)
private theorem firstBank :
    Nested.producerBank (family := .ordinal) (.root : Has [] .root (.read .tri)) firstProducer initial =
      [⟨1, (2 : Fin 3)⟩] := by
  have injective : Function.Injective (fun event : Minerva.Affect.ScheduleBank.Event (Fin 3) =>
      (⟨event.release, Nested.whole (family := .ordinal) (.root : Has [] .root (.read .tri))
        initial event.value⟩ : Minerva.Affect.ScheduleBank.Event (Packet .ordinal))) := by
    intro first second same
    cases first with
    | mk firstRelease firstValue =>
        cases second with
        | mk secondRelease secondValue =>
            exact congrArg₂ Minerva.Affect.ScheduleBank.Event.mk
              (congrArg Minerva.Affect.ScheduleBank.Event.release same)
              (eq_of_heq (Sigma.mk.inj (congrArg Minerva.Affect.ScheduleBank.Event.value same)).2)
  apply injective.list_map
  exact (Nested.producerBank_whole (family := .ordinal) (.root : Has [] .root (.read .tri))
    firstProducer initial).trans (by rw [Scheduled.compile_emit]; rfl)
private def afterOrdinal : LawfulPackets ordinalContext :=
  Nested.extend (family := .ordinal) (.root : Has [] .root (.read .tri)) initial (2 : Fin 3)
private def afterBits : LawfulPackets bitsContext :=
  Nested.extend (family := .bits) ordinalRead afterOrdinal (fun i => if i.val = 0 then true else false)
private abbrev middleCode : Code :=
  .call .bits ordinal (.choice (.emit 2 pattern) (.emit 4 pattern))
    (.call .bits ordinal (.emit 3 (.field 1)) .done)
private def middleProducer :
    Scheduled.Formed ordinalContext .bits ordinal (.choice (.emit 2 pattern) (.emit 4 pattern)) :=
  .choice (.emit (.bitsPattern ordinalRead (.bit true) (.bit false)))
    (.emit (.bitsPattern ordinalRead (.bit true) (.bit false)))
private def middleFormed : Formed ordinalContext middleCode :=
  .call ordinalRead middleProducer (.call retainedOrdinal (.emit (.field rfl retainedOrdinal)) .done)

private abbrev rootValues : Nat ⥤ Type := (Functor.const Nat).obj Bool
private abbrev rootTail : Minerva.Affect.Formation.Tail rootValues := .assignment
private def upperProfile : Behavior rootValues 0 where
  app _ := (Finset.univ : Finset Bool)
  transport _ _ _ member := member
private def lowerProfile : Behavior rootValues 0 where
  app _ := {false}
  transport _ _ _ member := member
private def upperAssignment : Assignment upperProfile where
  app _ value _ := Bool.rec 5 11 (value : Bool)
  coherent _ _ _ _ := rfl
private def rootInclusion : Behavior.Included lowerProfile upperProfile := by
  intro time arrow value member
  change value ∈ (Finset.univ : Finset Bool)
  exact Finset.mem_univ (α := Bool) value
private noncomputable def upperPoint : (totalFunctor rootTail.context).Elements :=
  ⟨0, ⟨upperProfile, upperAssignment⟩⟩
private noncomputable def lowerPoint : (totalFunctor rootTail.context).Elements :=
  ⟨0, ⟨lowerProfile, upperAssignment.restrict rootInclusion⟩⟩
private noncomputable def rootFuture (point : (totalFunctor rootTail.context).Elements)
    (endpoint : Nat) : (totalFunctor rootTail.context).Elements :=
  ⟨point.1 + endpoint, (totalFunctor rootTail.context).map
    (homOfLE (show point.1 ≤ point.1 + endpoint by omega)) point.2⟩
private noncomputable def rootStep (point : (totalFunctor rootTail.context).Elements)
    (endpoint : Nat) : point ⟶ rootFuture point endpoint :=
  CategoryOfElements.homMk _ _ (homOfLE (show point.1 ≤ point.1 + endpoint by omega)) rfl

private abbrev firstBase := NestedAssignment.retainedContext (D := LawfulPackets []) rootTail
private abbrev firstTail := NestedAssignment.localTail (Nested.Child (family := .ordinal) (.root : Has [] .root (.read .tri))) rootTail
private abbrev firstClock : firstBase.Elements ⥤ Nat := CategoryOfElements.π firstBase ⋙ 𝟭 Nat
private noncomputable abbrev firstEntry := Nested.enter (family := .ordinal) (.root : Has [] .root (.read .tri)) firstProducer rootTail initial
private abbrev firstBack := Nested.previous (family := .ordinal) (.root : Has [] .root (.read .tri)) rootTail
private noncomputable abbrev secondEntry := Nested.enter (family := .bits) ordinalRead middleProducer firstTail afterOrdinal
private abbrev secondBack := Nested.previous (family := .bits) ordinalRead firstTail

/-- Two successive live bases retain the original root dictionary, including on every arrow. -/
theorem depth_three_nonadjacent_projection :
    (firstEntry ⋙ secondEntry) ⋙ (secondBack ⋙ firstBack) = 𝟭 (totalFunctor rootTail.context).Elements ∧
      CategoryOfElements.π
          (totalFunctor (NestedAssignment.localTail (Nested.Child (family := .bits) ordinalRead) firstTail).context) ⋙
        (CategoryOfElements.π (NestedAssignment.retainedContext (D := LawfulPackets ordinalContext) firstTail) ⋙ firstClock) =
        (secondBack ⋙ firstBack) ⋙ (CategoryOfElements.π (totalFunctor rootTail.context) ⋙ 𝟭 Nat) := by
  have rootProof := Nested.all_prefixes reference.formed (𝟭 Nat) rootTail initial
  have middleProof := rootProof.next (2 : Fin 3)
  have deepProof := middleProof.next (fun i => if i.val = 0 then true else false)
  exact ⟨deepProof.retained, deepProof.inherited_clock⟩

/-- The middle map is precisely the suffix consumed by the full constructed three-call map. -/
theorem actual_recursive_suffix :
    (Nested.signed reference.formed (𝟭 Nat) rootTail).map.app upperPoint initial =
      Nested.callProfile (ctx := []) (family := .ordinal)
        (.root : Has [] .root (.read .tri)) firstProducer middleFormed (𝟭 Nat) rootTail
        (Nested.signed middleFormed firstClock firstTail) upperPoint initial :=
  (Nested.all_prefixes reference.formed (𝟭 Nat) rootTail initial).call upperPoint

private noncomputable abbrev middleUpper := firstEntry.obj upperPoint
private def middleEmpty : Behavior (NestedAssignment.localSource
    (Nested.Child (family := .ordinal) (.root : Has [] .root (.read .tri))) rootTail) middleUpper.1 where
  app _ := ∅
  transport _ _ _ member := False.elim (Finset.notMem_empty _ member)
private def middleInclusion : Behavior.Included middleEmpty middleUpper.2.1 :=
  fun _ _ _ member => False.elim (Finset.notMem_empty _ member)
private noncomputable def middleLower : (totalFunctor firstTail.context).Elements :=
  ⟨middleUpper.1, ⟨middleEmpty, middleUpper.2.2.restrict middleInclusion⟩⟩
private noncomputable def middleFuture (endpoint : Nat) : (totalFunctor firstTail.context).Elements :=
  ⟨(firstEntry.obj (rootFuture upperPoint endpoint)).1,
    (totalFunctor firstTail.context).map (firstEntry.map (rootStep upperPoint endpoint)).val middleLower.2⟩
private noncomputable def middleStep (endpoint : Nat) : middleLower ⟶ middleFuture endpoint :=
  CategoryOfElements.homMk _ _ (firstEntry.map (rootStep upperPoint endpoint)).val rfl

/-- The actual full suffixes preserve arbitrary chosen extensions at both root and middle prefixes. -/
theorem root_middle_chosen_extensions
    (rootBoundary : Body (monad.free.obj (Nested.snapshotValues [] rootTail)))
    (middleBoundary : Body (monad.free.obj (Nested.snapshotValues ordinalContext firstTail))) :
    DependentExtension.extend (Nested.snapshotFamily [] rootTail).free rootBoundary ≫
        (Nested.free reference.formed (𝟭 Nat) rootTail).map.f =
      DependentExtension.extend (Nested.snapshotFamily (threeCalls.finalContext []) rootTail).free
        (mapBody (Nested.free reference.formed (𝟭 Nat) rootTail).map rootBoundary) ∧
    DependentExtension.extend (Nested.snapshotFamily ordinalContext firstTail).free middleBoundary ≫
        (Nested.free middleFormed firstClock firstTail).map.f =
      DependentExtension.extend (Nested.snapshotFamily (middleCode.finalContext ordinalContext) firstTail).free
        (mapBody (Nested.free middleFormed firstClock firstTail).map middleBoundary) := by
  have coherent := Nested.all_prefixes reference.formed (𝟭 Nat) rootTail initial
  exact ⟨coherent.preserves rootBoundary, (coherent.next (2 : Fin 3)).preserves middleBoundary⟩

/-- Actual older restrictions remove witnesses at root and middle while retaining all later endpoint answers. -/
theorem root_middle_restrictions (endpoint : Nat) :
    true ∈ upperPoint.2.1.app (𝟙 0) ∧ true ∉ lowerPoint.2.1.app (𝟙 0) ∧
    ((Nested.signed reference.formed (𝟭 Nat) rootTail).map.app upperPoint initial).app
        (rootStep upperPoint endpoint) =
      ((Nested.signed reference.formed (𝟭 Nat) rootTail).map.app lowerPoint initial).app
        (rootStep lowerPoint endpoint) ∧
    ((Nested.signed middleFormed firstClock firstTail).map.app middleUpper afterOrdinal).app
        (firstEntry.map (rootStep upperPoint endpoint)) =
      ((Nested.signed middleFormed firstClock firstTail).map.app middleLower afterOrdinal).app
        (middleStep endpoint) := by
  refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
  · change true ∉ ({false} : Finset Bool)
    simp
  · exact (Nested.signed_future reference.formed (𝟭 Nat) rootTail (rootStep upperPoint endpoint) initial).trans
      (Nested.signed_future reference.formed (𝟭 Nat) rootTail (rootStep lowerPoint endpoint) initial).symm
  · exact (Nested.signed_future middleFormed firstClock firstTail
      (firstEntry.map (rootStep upperPoint endpoint)) afterOrdinal).trans
      (Nested.signed_future middleFormed firstClock firstTail (middleStep endpoint) afterOrdinal).symm

private def stoppedClock : Nat ⥤ Nat := (Functor.const Nat).obj 0

/-- Finite recursive formation does not add clock progress or an immediate answer. -/
theorem stopped_clock_keeps_lexical_spine (endpoint : Nat) :
    threeCalls.depth = 3 ∧
      ((Nested.signed reference.formed stoppedClock rootTail).map.app upperPoint initial).app
        (rootStep upperPoint endpoint) = ∅ := by
  refine ⟨rfl, ?_⟩
  rw [Nested.signed_future]
  change (Nested.queryDen reference.formed initial 0).toFinset = ∅
  rfl'

private def wrongAssignment : Assignment middleUpper.2.1 where
  app _ _ _ := 0
  coherent _ _ _ _ := rfl
private noncomputable def wrongPoint : (totalFunctor firstTail.context).Elements :=
  ⟨middleUpper.1, ⟨middleUpper.2.1, wrongAssignment⟩⟩

private theorem firstProfile_member (event : Minerva.Affect.ScheduleBank.Event (Fin 3))
    (member : event ∈ middleUpper.2.1.app (𝟙 middleUpper.1)) : event = ⟨1, (2 : Fin 3)⟩ := by
  change event ∈ (Nested.producerBank (family := .ordinal)
    (.root : Has [] .root (.read .tri)) firstProducer initial).toFinset at member
  have retained := List.mem_toFinset.mp member
  exact List.mem_singleton.mp ((congrArg (fun bank => event ∈ bank) firstBank).mp retained)

private theorem firstProfile_contains :
    (⟨1, (2 : Fin 3)⟩ : Minerva.Affect.ScheduleBank.Event (Fin 3)) ∈
      middleUpper.2.1.app (𝟙 middleUpper.1) := by
  change (⟨1, (2 : Fin 3)⟩ : Minerva.Affect.ScheduleBank.Event (Fin 3)) ∈
    (Nested.producerBank (family := .ordinal)
      (.root : Has [] .root (.read .tri)) firstProducer initial).toFinset
  exact List.mem_toFinset.mpr ((congrArg (fun bank =>
    (⟨1, (2 : Fin 3)⟩ : Minerva.Affect.ScheduleBank.Event (Fin 3)) ∈ bank) firstBank).mpr
      (List.mem_singleton_self _))

/-- Equal event data cannot replace the actual local release dictionary. -/
theorem wrong_dictionary_changes_inner :
    firstBack.obj wrongPoint = firstBack.obj middleUpper ∧
      ((NestedAssignment.localInner (𝟭 Nat)
        (Nested.Child (family := .ordinal) (.root : Has [] .root (.read .tri))) rootTail).app
        middleUpper PUnit.unit).app (𝟙 middleUpper) = ∅ ∧
      ((NestedAssignment.localInner (𝟭 Nat)
        (Nested.Child (family := .ordinal) (.root : Has [] .root (.read .tri))) rootTail).app
        wrongPoint PUnit.unit).app (𝟙 wrongPoint) = {(2 : Fin 3)} := by
  classical
  refine ⟨rfl, ?_, ?_⟩
  · rw [NestedAssignment.localInner_current]
    apply Finset.ext
    intro value
    constructor
    · intro member
      obtain ⟨event, _, released⟩ := Finset.mem_biUnion.mp member
      have same := firstProfile_member event.val event.property
      have notReleased : ¬event.val.release ≤ 0 :=
        (congrArg (fun release : Nat => ¬release ≤ 0)
          (congrArg Minerva.Affect.ScheduleBank.Event.release same)).mpr (Nat.not_succ_le_zero 0)
      change value ∈ (if event.val.release ≤ 0 then {event.val.value} else ∅) at released
      split at released
      · exact False.elim (notReleased (by assumption))
      · exact False.elim (Finset.notMem_empty value released)
    · intro member
      exact False.elim (Finset.notMem_empty value member)
  · rw [NestedAssignment.localInner_current]
    apply Finset.ext
    intro value
    constructor
    · intro member
      obtain ⟨event, _, selected⟩ := Finset.mem_biUnion.mp member
      have same := firstProfile_member event.val event.property
      change value ∈ (if (0 : Nat) ≤ 0 then {event.val.value} else ∅) at selected
      have chosen : value = event.val.value := by
        split at selected
        · exact Finset.mem_singleton.mp selected
        · exact False.elim ((by assumption : ¬(0 : Nat) ≤ 0) (Nat.zero_le 0))
      exact Finset.mem_singleton.mpr
        (chosen.trans (congrArg Minerva.Affect.ScheduleBank.Event.value same))
    · intro member
      cases Finset.mem_singleton.mp member
      refine Finset.mem_biUnion.mpr ⟨⟨⟨1, (2 : Fin 3)⟩, firstProfile_contains⟩,
        Finset.mem_attach _ _, ?_⟩
      change (2 : Fin 3) ∈ (if (0 : Nat) ≤ 0 then {(2 : Fin 3)} else ∅)
      split
      · exact Finset.mem_singleton_self _
      · exact False.elim ((by assumption : ¬(0 : Nat) ≤ 0) (Nat.zero_le 0))


private def semanticData : ScopedSubst bitsContext.length ordinalContext.length where
  root := ⟨.root, rfl⟩
  images := [⟨.ordinalLast .root, rfl⟩]
  length := rfl

private def semanticTable : TypedSubst bitsContext ordinalContext where
  data := semanticData
  sourceFormed := bitsFormed
  targetFormed := ordinalFormed
  rootTyping := .root
  fieldTyping level family origin found := by
    cases level with
    | zero =>
        change some (FieldDecl.mk .ordinal .root) = some (FieldDecl.mk family origin) at found
        cases Option.some.inj found
        exact .ordinalLast .root
    | succ level => cases level <;> cases found

private def recursiveProgram : Program ordinalContext where
  raw := .call .bits ordinal (.emit 1 pattern)
    (.call .bits ordinal (.emit 2 (.field 1))
      (.call .bits ordinal (.emit 3 (.field 2)) .done))
  context := ordinalFormed
  formed := .call ordinalRead (.emit (.bitsPattern ordinalRead (.bit true) (.bit false)))
    (.call retainedOrdinal (.emit (.field rfl retainedOrdinal))
      (.call (retainedOrdinal.weaken_append [FieldDecl.mk .bits ordinal])
        (.emit (.field rfl (retainedOrdinal.weaken_append [FieldDecl.mk .bits ordinal]))) .done))

private def oldOrdinal : Packet .ordinal := ⟨(1 : Fin 3), (0 : Fin 3)⟩
private def oldBits : Packet .bits := ⟨oldOrdinal, fun _ => true⟩
private def semanticStart : LawfulPackets bitsContext :=
  (initial.snoc (.root : Has [] .root (.read .tri)) oldOrdinal rfl).snoc ordinalRead oldBits rfl
private def newOrdinal : Packet .ordinal := ⟨(1 : Fin 3), (2 : Fin 3)⟩
private def newBits : Packet .bits := ⟨newOrdinal, fun i => if i.val = 0 then true else false⟩

/-- A computed older packet changes the dependent width across three calls.
Both complete ordered packet-data lists distinguish the unrelated old capture from each fresh field. -/
theorem computed_origin_recursive_substitution :
    bitsContext.length = 2 ∧ ordinalContext.length = 1 ∧ recursiveProgram.raw.depth = 3 ∧
      (semanticTable.lift .bits ordinal ordinalRead).data.image 1 = .field 2 ∧
      (Nested.queryDen (recursiveProgram.formed.subst semanticTable) semanticStart 3).map
          (Nested.pullSnapshot (Nested.finalTable recursiveProgram.formed semanticTable)) =
        Nested.queryDen recursiveProgram.formed (Nested.pullSnapshot semanticTable semanticStart) 3 ∧
      (Nested.queryDen (recursiveProgram.formed.subst semanticTable) semanticStart 3).map
          (fun snapshot => (snapshot.root, snapshot.packets)) =
        [(1, (oldOrdinal, (oldBits, (newBits, (newBits, (newBits, ()))))))] ∧
      (Nested.queryDen recursiveProgram.formed (Nested.pullSnapshot semanticTable semanticStart) 3).map
          (fun snapshot => (snapshot.root, snapshot.packets)) =
        [(1, (newOrdinal, (newBits, (newBits, (newBits, ())))))] := by
  refine ⟨rfl, rfl, rfl, by rfl', Nested.queryDen_substitution recursiveProgram.formed semanticTable semanticStart 3,
    ?_, ?_⟩
  · rfl'
  · rfl'

/-- Semantic identity and target-after-source composition retain all root and packet data.
They do not identify arbitrary context-formation certificate presentations. -/
theorem semantic_identity_composition :
    (Nested.pullSnapshot (TypedSubst.id bitsFormed) semanticStart).root = semanticStart.root ∧
      (Nested.pullSnapshot (TypedSubst.id bitsFormed) semanticStart).packets = semanticStart.packets ∧
      (Nested.pullSnapshot (semanticTable.comp (TypedSubst.id ordinalFormed)) semanticStart).root =
        (Nested.pullSnapshot (TypedSubst.id ordinalFormed) (Nested.pullSnapshot semanticTable semanticStart)).root ∧
      (Nested.pullSnapshot (semanticTable.comp (TypedSubst.id ordinalFormed)) semanticStart).packets =
        (Nested.pullSnapshot (TypedSubst.id ordinalFormed) (Nested.pullSnapshot semanticTable semanticStart)).packets := by
  exact ⟨(Nested.pullSnapshot_identity bitsFormed semanticStart).1,
    (Nested.pullSnapshot_identity bitsFormed semanticStart).2,
    (Nested.pullSnapshot_composition semanticTable (TypedSubst.id ordinalFormed) semanticStart).1,
    (Nested.pullSnapshot_composition semanticTable (TypedSubst.id ordinalFormed) semanticStart).2⟩

end Minerva.Affect.DependentCode.NestedCoherenceExamples

/-- info: 'Minerva.Affect.DependentCode.NestedCoherenceExamples.depth_three_nonadjacent_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedCoherenceExamples.depth_three_nonadjacent_projection

/-- info: 'Minerva.Affect.DependentCode.NestedCoherenceExamples.actual_recursive_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedCoherenceExamples.actual_recursive_suffix

/-- info: 'Minerva.Affect.DependentCode.NestedCoherenceExamples.root_middle_chosen_extensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedCoherenceExamples.root_middle_chosen_extensions

/-- info: 'Minerva.Affect.DependentCode.NestedCoherenceExamples.root_middle_restrictions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedCoherenceExamples.root_middle_restrictions

/-- info: 'Minerva.Affect.DependentCode.NestedCoherenceExamples.stopped_clock_keeps_lexical_spine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedCoherenceExamples.stopped_clock_keeps_lexical_spine

/-- info: 'Minerva.Affect.DependentCode.NestedCoherenceExamples.wrong_dictionary_changes_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedCoherenceExamples.wrong_dictionary_changes_inner

/-- info: 'Minerva.Affect.DependentCode.NestedCoherenceExamples.computed_origin_recursive_substitution' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedCoherenceExamples.computed_origin_recursive_substitution

/-- info: 'Minerva.Affect.DependentCode.NestedCoherenceExamples.semantic_identity_composition' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedCoherenceExamples.semantic_identity_composition

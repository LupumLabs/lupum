import Minerva.Integration.DependentCodeDcbpvMinus

/-! Concrete controls for the finite model assembly, with complete input profiles
and source occurrences kept at their respective boundaries. -/

namespace Minerva.Integration.DependentCodeDcbpvMinusExamples

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Minerva.Affect Minerva.Affect.DependentCode
open DependentCodeDcbpvMinus
open scoped Classical

private abbrev ordinalContext : Context := [⟨.ordinal, .root⟩]
private abbrev ordinal : Expr := .pack .ordinal .root (.field 0)
private abbrev bitsContext : Context := ordinalContext ++ [⟨.bits, ordinal⟩]
private def ordinalFormed : CtxOK ordinalContext := .append .nil .root
private def ordinalRead : Has ordinalContext ordinal (.read (.packet .ordinal)) :=
  .pack .root (.field rfl .root)
private def bitsFormed : CtxOK bitsContext := .append ordinalFormed ordinalRead
private def retainedRead : Has bitsContext ordinal (.read (.packet .ordinal)) :=
  ordinalRead.weaken_append [⟨.bits, ordinal⟩]

private def table : TypedSubst bitsContext ordinalContext where
  data := { root := ⟨.root, rfl⟩, images := [⟨.ordinalLast .root, rfl⟩], length := rfl }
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

private def producer : Scheduled.Formed ordinalContext .bits ordinal
    (.choice (.emit 5 (.bitsFill ordinal (.bit true))) (.emit 3 (.bitsFill ordinal (.bit true)))) :=
  .choice (.emit (.bitsFill ordinalRead (.bit true))) (.emit (.bitsFill ordinalRead (.bit true)))
private def suffix : Nested.Formed bitsContext (.call .bits ordinal (.emit 4 (.field 1)) .done) :=
  .call retainedRead (.emit (.field rfl retainedRead)) .done
private def program : Nested.Program ordinalContext where
  raw := .call .bits ordinal
    (.choice (.emit 5 (.bitsFill ordinal (.bit true))) (.emit 3 (.bitsFill ordinal (.bit true))))
    (.call .bits ordinal (.emit 4 (.field 1)) .done)
  context := ordinalFormed
  formed := .call ordinalRead producer suffix

private def oldOrdinal : Packet .ordinal := ⟨(1 : Fin 3), (0 : Fin 3)⟩
private def oldBits : Packet .bits := ⟨oldOrdinal, fun _ => false⟩
private def snapshot : LawfulPackets bitsContext :=
  ((LawfulPackets.nil 1).snoc (.root : Has [] .root (.read .tri)) oldOrdinal rfl).snoc
    ordinalRead oldBits rfl
private def freshOrdinal : Packet .ordinal := ⟨(1 : Fin 3), (2 : Fin 3)⟩
private def freshBits : Packet .bits := ⟨freshOrdinal, fun _ => true⟩
private abbrev rootValues : Nat ⥤ Type := (Functor.const Nat).obj Bool
private abbrev outer : Formation.Tail rootValues := .assignment
private noncomputable def point : (totalFunctor outer.context).Elements :=
  ⟨0, ⟨Behavior.pure false, { app _ _ _ := 7, coherent _ _ _ _ := rfl }⟩⟩

private def delayed : Behavior (Nested.snapshotValues bitsContext outer) point where
  app {y} _ := if 2 ≤ y.1 then {snapshot} else ∅
  transport := by
    intro y z f g value member
    by_cases released : 2 ≤ y.1
    · rw [if_pos released] at member
      have later : 2 ≤ z.1 := Nat.le_trans released (leOfHom g.val)
      rw [if_pos later]
      exact member
    · rw [if_neg released] at member
      exact False.elim (Finset.notMem_empty value member)

/-- A computed substitution changes the actual child width and preserves both ordered occurrences. -/
theorem computed_width_order_duplicates :
    table.data.image 0 = .ordinalLast .root ∧
      List.map
        (fun event : ScheduleBank.Event
          (LawfulPackets ((program.raw.subst table.data).finalContext bitsContext)) =>
          (event.release, event.value.packets)) (Nested.compile (program.formed.subst table) snapshot) =
        [(5, (oldOrdinal, (oldBits, (freshBits, (freshBits, ()))))),
         (4, (oldOrdinal, (oldBits, (freshBits, (freshBits, ())))))] ∧
      (Nested.queryDen (program.formed.subst table) snapshot 5).length = 2 := by
  refine ⟨by rfl', ?_, ?_⟩ <;> rfl'

/-- The nonidentity table commutes on a profile whose current component is empty. -/
theorem delayed_full_substitution :
    delayed.app (𝟙 point) = ∅ ∧
      ((Nested.free (program.formed.subst table) (𝟭 Nat) outer).map.f.app point delayed).map
          (snapshotMap (Nested.finalTable program.formed table) outer).map =
        (Nested.free program.formed (𝟭 Nat) outer).map.f.app point
          (delayed.map (snapshotMap table outer).map) :=
  ⟨rfl, full_square_apply program.formed table (𝟭 Nat) outer point delayed⟩

private noncomputable def futurePoint : (totalFunctor outer.context).Elements :=
  ⟨5, (totalFunctor outer.context).map (homOfLE (show 0 ≤ 5 by decide)) point.2⟩
private noncomputable def futureArrow : point ⟶ futurePoint :=
  CategoryOfElements.homMk _ _ (homOfLE (show 0 ≤ 5 by decide)) rfl

/-- This delayed input produces actual future answers, so the profile control is not bottom. -/
theorem delayed_releases_nonempty :
    (((Nested.free (program.formed.subst table) (𝟭 Nat) outer).map.f.app point delayed).app
      futureArrow).Nonempty := by
  have correct :
      ((Nested.free (program.formed.subst table) (𝟭 Nat) outer).map.f.app point delayed).app
          futureArrow = (Nested.queryDen (program.formed.subst table) snapshot 5).toFinset := by
    change ((((Algebra.homEquiv _ _).symm
      (Nested.signed (program.formed.subst table) (𝟭 Nat) outer).map).f.app point delayed).app
        futureArrow) = _
    rw [Algebra.homEquiv_symm_apply]
    change ((delayed.app futureArrow).image
      (fun value => (Nested.signed (program.formed.subst table) (𝟭 Nat) outer).map.app futurePoint value)).biUnion
        (fun profile => profile.app (𝟙 futurePoint)) = _
    change (({snapshot} : Finset (LawfulPackets bitsContext)).image _).biUnion _ = _
    rw [Finset.image_singleton, Finset.singleton_biUnion]
    exact Nested.signed_future (program.formed.subst table) (𝟭 Nat) outer (𝟙 futurePoint) snapshot
  rw [correct]
  cases answers : Nested.queryDen (program.formed.subst table) snapshot 5 with
  | nil =>
      have count := computed_width_order_duplicates.2.2
      rw [answers] at count
      contradiction
  | cons first rest => exact ⟨first, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩

/-- The model term uses the actual composition comparison on this unequal-width table. -/
theorem computed_model_substitution :
    term (program.formed.subst table) (𝟭 Nat) outer ≫
        ((dcbpvMinus Nat).computations.reindex (inputProjection bitsContext outer)).map
          (snapshotMap (Nested.finalTable program.formed table) outer).free.map ≫
        (substitutionComparison table outer
          (monad.free.obj (Nested.snapshotValues (program.raw.finalContext ordinalContext) outer))).hom =
      (dcbpvMinus Nat).reindexComputationTerm (contextMap table outer)
        (term program.formed (𝟭 Nat) outer) :=
  term_substitution program.formed table (𝟭 Nat) outer

/-- Identity requires the selected certificate; composition retains the exact final certificate. -/
theorem whole_snapshot_identity_composition (contextFormed : CtxOK bitsContext) :
    (Nested.pullSnapshot (TypedSubst.id contextFormed) snapshot = snapshot ↔
      snapshot.formed = contextFormed) ∧
      Nested.pullSnapshot (table.comp (TypedSubst.id ordinalFormed)) snapshot =
        Nested.pullSnapshot (TypedSubst.id ordinalFormed) (Nested.pullSnapshot table snapshot) :=
  ⟨Nested.pullSnapshot_identity_iff contextFormed snapshot,
    Nested.pullSnapshot_composition_eq table (TypedSubst.id ordinalFormed) snapshot⟩

/-- No formation certificate differs from the snapshot's own, so identity has no unaligned case. -/
theorem unaligned_identity_vacuous : ¬ ∃ contextFormed : CtxOK bitsContext,
    snapshot.formed ≠ contextFormed := by
  rintro ⟨contextFormed, different⟩
  exact different (formation_unique _ _)

/-- Done returns the complete current snapshot through the model's actual unit. -/
theorem done_model_unit :
    ((dcbpvMinus Nat).termHomEquiv _ (term (.done : Nested.Formed bitsContext .done) (𝟭 Nat) outer)).app
        ⟨point.1, ⟨point.2, snapshot⟩⟩ PUnit.unit = Behavior.pure snapshot :=
  term_apply .done (𝟭 Nat) outer point snapshot

/-- The same selected boundary is recovered by ordinary model substitution. -/
theorem model_boundary_unit
    (boundary : Body (monad.free.obj (Nested.snapshotValues bitsContext outer))) :
    (dcbpvMinus Nat).termHomEquiv _
        ((dcbpvMinus Nat).reindexComputationTerm (unitLift outer.context)
          (extensionTerm bitsContext outer boundary)) = boundary :=
  extensionTerm_unit bitsContext outer boundary

private def stopped : Nat ⥤ Nat := (Functor.const Nat).obj 0

/-- A stopped clock retains the lexical source while releasing none of these delayed answers. -/
theorem stopped_model_clock :
    program.raw.depth = 2 ∧
      (((dcbpvMinus Nat).termHomEquiv _ (term program.formed stopped outer)).app
        ⟨point.1, ⟨point.2, Nested.pullSnapshot table snapshot⟩⟩ PUnit.unit).app (𝟙 point) = ∅ := by
  constructor
  · rfl
  · rw [term_future]
    rfl'

/-- Parallel world arrows stay distinct under the actual comprehension substitution. -/
theorem parallel_model_arrows {C : Type} [Category C] {A : C ⥤ Type}
    (tail : Formation.Tail A) {x y : (inputContext bitsContext tail).Elements}
    (first second : x ⟶ y) (different : first.val ≠ second.val) :
    (CategoryOfElements.map (contextMap table tail)).map first ≠
      (CategoryOfElements.map (contextMap table tail)).map second := by
  intro same
  exact different (congrArg (fun arrow => arrow.val) same)

private abbrev localWorld := Minerva.Affect.StableAppend.NestedAssignment.retainedContext
  (D := LawfulPackets ordinalContext) outer
private abbrev localClock : localWorld.Elements ⥤ Nat := CategoryOfElements.π localWorld ⋙ 𝟭 Nat
private abbrev localTail : Formation.Tail
    (Minerva.Affect.StableAppend.NestedAssignment.localSource
      (Nested.Child (family := .bits) ordinalRead) outer) :=
  Minerva.Affect.StableAppend.NestedAssignment.localTail (Nested.Child (family := .bits) ordinalRead) outer
private noncomputable abbrev entry :=
  Nested.enter ordinalRead producer outer (Nested.pullSnapshot table snapshot)

/-- The next lexical prefix instantiates the model at the retained local element base. -/
theorem next_prefix_model_future
    (child : Nested.Child (family := .bits) ordinalRead (Nested.pullSnapshot table snapshot))
    {x y : (totalFunctor outer.context).Elements} (arrow : x ⟶ y) :
    (((dcbpvMinus _).termHomEquiv _ (term suffix localClock localTail)).app
      ⟨(entry.obj x).1,
        ⟨(entry.obj x).2,
          Nested.extend ordinalRead (Nested.pullSnapshot table snapshot) child⟩⟩ PUnit.unit).app
        (entry.map arrow) =
      (Nested.queryDen suffix
        (Nested.extend ordinalRead (Nested.pullSnapshot table snapshot) child) y.1).toFinset := by
  exact prefix_term_future
    ((Nested.all_prefixes program.formed (𝟭 Nat) outer (Nested.pullSnapshot table snapshot)).next child) arrow

end Minerva.Integration.DependentCodeDcbpvMinusExamples

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusExamples.computed_width_order_duplicates' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusExamples.computed_width_order_duplicates

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusExamples.delayed_full_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusExamples.delayed_full_substitution

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusExamples.delayed_releases_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusExamples.delayed_releases_nonempty

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusExamples.computed_model_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusExamples.computed_model_substitution

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusExamples.whole_snapshot_identity_composition' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusExamples.whole_snapshot_identity_composition

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusExamples.unaligned_identity_vacuous' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusExamples.unaligned_identity_vacuous

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusExamples.done_model_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusExamples.done_model_unit

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusExamples.model_boundary_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusExamples.model_boundary_unit

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusExamples.stopped_model_clock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusExamples.stopped_model_clock

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusExamples.parallel_model_arrows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusExamples.parallel_model_arrows

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusExamples.next_prefix_model_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusExamples.next_prefix_model_future

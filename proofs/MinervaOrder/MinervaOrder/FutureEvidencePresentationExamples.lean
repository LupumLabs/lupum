import MinervaOrder.FutureEvidencePresentationRepresentation
import MinervaOrder.RestrictedEvidenceExamples

namespace MinervaOrder.FutureEvidence.PresentationExamples

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

private abbrev World := Fin 2
private abbrev arguments : World ⥤ Type :=
  ComposableArrows.mk₁ (↾fun _ : Fin 3 => ())
private abbrev context : World ⥤ Type := (Functor.const _).obj PUnit
private abbrev projection := CategoryOfElements.map (forget arguments)
private abbrev root : context.Elements := ⟨0, PUnit.unit⟩
private abbrev origin (i : Fin 3) : arguments.Elements := ⟨0, i⟩
private abbrev terminalArgument : arguments.Elements := ⟨1, ()⟩

private abbrev point (i : Fin 3) : StructuredArrow root projection :=
  StructuredArrow.mk (Y := origin i)
    (CategoryOfElements.homMk (F := context) _ _ (𝟙 _) rfl)

private abbrev terminalPoint : StructuredArrow root projection :=
  StructuredArrow.mk (Y := terminalArgument)
    (CategoryOfElements.homMk (F := context) _ _ RestrictedEvidence.Examples.step rfl)

private def toTerminal (i : Fin 3) : point i ⟶ terminalPoint :=
  StructuredArrow.homMk
    (CategoryOfElements.homMk (F := arguments) _ _ RestrictedEvidence.Examples.step rfl)
    (Subtype.ext (Subsingleton.elim _ _))

private def generators : Generators projection root 3 where
  point := point
  covers := by
    rintro ⟨_, ⟨w, a⟩, f⟩
    fin_cases w
    · exact ⟨a, ⟨StructuredArrow.homMk
        (CategoryOfElements.homMk (F := arguments) _ _ (𝟙 _) rfl)
        (Subtype.ext (Subsingleton.elim _ _))⟩⟩
    · exact ⟨0, ⟨StructuredArrow.homMk
        (CategoryOfElements.homMk (F := arguments) _ _ RestrictedEvidence.Examples.step (Unit.ext _ _))
        (Subtype.ext (Subsingleton.elim _ _))⟩⟩

private def relation (r : Fin 2) : generators.Relation where
  left := r.castSucc
  right := r.succ
  endpoint := terminalPoint
  leftMap := toTerminal r.castSucc
  rightMap := toTerminal r.succ

private theorem cover_eq {d : StructuredArrow root projection}
    (v w : generators.Cover d) (same : v.1 = w.1) : v = w := by
  rcases v with ⟨i, v⟩
  rcases w with ⟨j, w⟩
  dsimp only at same
  subst j
  exact congrArg (Sigma.mk i)
    (StructuredArrow.hom_ext v w (Subtype.ext (Subsingleton.elim _ _)))

private def presentation : Presentation generators 2 where
  relation := relation
  connected := by
    rintro ⟨leftPoint, ⟨w, a⟩, f⟩ v w'
    fin_cases w
    · have index (x : generators.Cover ⟨leftPoint, ⟨0, a⟩, f⟩) : x.1 = a := by
        have h := x.2.right.property
        change arguments.map x.2.right.val x.1 = a at h
        rw [show x.2.right.val = 𝟙 (0 : World) from Subsingleton.elim _ _] at h
        exact h
      have left := index v
      have right := index w'
      rw [cover_eq v w' (left.trans right.symm)]
      exact Relation.EqvGen.refl _
    · let k : terminalPoint ⟶ ⟨leftPoint, ⟨1, a⟩, f⟩ :=
        StructuredArrow.homMk (CategoryOfElements.homMk (F := arguments) _ _ (𝟙 _) (Unit.ext _ _))
          (Subtype.ext (Subsingleton.elim _ _))
      let cover (i : Fin 3) : generators.Cover ⟨leftPoint, ⟨1, a⟩, f⟩ :=
        ⟨i, toTerminal i ≫ k⟩
      have adjacent (r : Fin 2) :
          Relation.EqvGen (generators.Step relation _) (cover r.castSucc) (cover r.succ) :=
        Relation.EqvGen.rel _ _ ⟨r, k, rfl, rfl⟩
      have fromZero (i : Fin 3) :
          Relation.EqvGen (generators.Step relation _) (cover 0) (cover i) := by
        fin_cases i
        · exact Relation.EqvGen.refl _
        · exact adjacent 0
        · exact Relation.EqvGen.trans _ _ _ (adjacent 0) (adjacent 1)
      rw [cover_eq v (cover v.1) rfl, cover_eq w' (cover w'.1) rfl]
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (fromZero v.1))
        (fromZero w'.1)

private abbrev values : arguments.Elements ⥤ Type := (Functor.const _).obj Bool

private def checkTable (table : Fin 3 → Bool) : Bool :=
  FiniteTable.compare (fun _ (a b : Bool) => decide (a = b))
    (fun r : Fin 2 => table r.castSucc) (fun r => table r.succ)

theorem relation_checks_reflect_compatibility (table : Fin 3 → Bool) :
    checkTable table = true ↔ ∀ r, (presentation.relation r).Holds (B := values) table :=
  presentation.check_eq_true values (Code := fun _ => Bool) (fun _ b => b)
    (fun _ a b => decide (a = b)) (fun _ _ _ => decide_eq_true_iff)
    (fun r => table r.castSucc) (fun r => table r.succ) table (fun _ => rfl) (fun _ => rfl)

theorem relation_checks_reject_incompatible_entries :
    checkTable (Fin.cases false (Fin.cases false (Fin.cases true Fin.elim0))) = false := rfl

theorem checked_entries_construct_actual_product (table : Fin 3 → Bool)
    (accepted : checkTable table = true) :
    ∃ f : ((Algebra.valueDependentProduct (forget arguments)).obj values).obj root,
      ∀ i, Algebra.evaluateGenerators generators f i = table i := by
  have compatible := (relation_checks_reflect_compatibility table).1 accepted
  refine ⟨Algebra.decodePresentation (B := values) presentation
    (Code := fun _ => Bool) (fun _ b => b) table compatible, ?_⟩
  exact Algebra.decodePresentation_entry (B := values) presentation (fun _ b => b) table compatible

theorem comparison_requires_only_coverage (f g : FutureFamily projection values root)
    (same : generators.evaluate f = generators.evaluate g) : f = g :=
  generators.evaluate_injective values same

theorem incompatible_generator_entries_rejected :
    ¬∃ table : presentation.Compatible values, table.val 0 = false ∧ table.val 2 = true := by
  rintro ⟨table, left, right⟩
  have first : table.val 0 = table.val 1 := table.property 0
  have second : table.val 1 = table.val 2 := table.property 1
  have impossible := left.symm.trans ((first.trans second).trans right)
  cases impossible

theorem compatible_entries_construct_actual_product (b : Bool) :
    ∃ f : ((Algebra.valueDependentProduct (forget arguments)).obj values).obj root,
      ∀ i, Algebra.evaluateGenerators generators f i = b := by
  let compatible : ∀ r, (presentation.relation r).Holds (B := values) (fun _ => b) := fun _ => rfl
  refine ⟨Algebra.decodePresentation (B := values) presentation
    (Code := fun _ => Bool) (fun _ b => b) (fun _ => b) compatible, ?_⟩
  intro i
  exact Algebra.decodePresentation_entry (B := values) presentation
    (Code := fun _ => Bool) (fun _ b => b) (fun _ => b) compatible i

theorem transitive_overlap_without_direct_edge :
    (∀ r : Fin 2, ¬((relation r).left = 0 ∧ (relation r).right = 2)) ∧
      ∀ f : FutureFamily projection values root, f.app (point 0).hom = f.app (point 2).hom := by
  refine ⟨by decide, fun f => ?_⟩
  let table := presentation.evaluate f
  have first : table.val 0 = table.val 1 := table.property 0
  have second : table.val 1 = table.val 2 := table.property 1
  simpa only [table, Presentation.evaluate, Generators.evaluate, generators] using first.trans second

private abbrev Payload : Fin 3 → Type :=
  Fin.cases Nat (Fin.cases Unit (Fin.cases Bool Fin.elim0))
private abbrev payloadTotal : World ⥤ Type :=
  ComposableArrows.mk₁ (↾fun _ : Σ i, Payload i => ())

private def payloadProjection : payloadTotal ⟶ arguments :=
  ComposableArrows.homMk₁ (↾Sigma.fst) (𝟙 Unit) rfl

private abbrev dependentValues := fiberFunctor (Over.mk payloadProjection)

private def decodeEntry (i : Fin 3) (b : Payload i) :
    dependentValues.obj (generators.point i).right := ⟨⟨i, b⟩, rfl⟩

private def dependentTable : ∀ i, Payload i :=
  Fin.cases (7 : Nat) (Fin.cases () (Fin.cases true (fun i => i.elim0)))

private theorem dependent_compatible (table : ∀ i, Payload i) :
    ∀ r, (presentation.relation r).Holds (B := dependentValues) (fun i => decodeEntry i (table i)) := by
  intro r
  apply Subtype.ext
  rfl

theorem dependent_entries_construct_actual_product :
    ∃ f : ((Algebra.valueDependentProduct (forget arguments)).obj dependentValues).obj root,
      Algebra.evaluateGenerators generators f 0 = decodeEntry 0 (7 : Nat) ∧
      Algebra.evaluateGenerators generators f 1 = decodeEntry 1 () ∧
      Algebra.evaluateGenerators generators f 2 = decodeEntry 2 true := by
  refine ⟨Algebra.decodePresentation (B := dependentValues) presentation decodeEntry
    dependentTable (dependent_compatible dependentTable), ?_⟩
  exact ⟨Algebra.decodePresentation_entry presentation decodeEntry dependentTable
      (dependent_compatible dependentTable) 0,
    Algebra.decodePresentation_entry presentation decodeEntry dependentTable
      (dependent_compatible dependentTable) 1,
    Algebra.decodePresentation_entry presentation decodeEntry dependentTable
      (dependent_compatible dependentTable) 2⟩

private def selectiveMap : ∀ i, Payload i → Nat :=
  Fin.cases (fun n => n)
    (Fin.cases (fun _ => 0) (Fin.cases (fun b : Bool => if b then 1 else 0) (fun i => i.elim0)))

private abbrev selectiveTotal : World ⥤ Type :=
  ComposableArrows.mk₁ (↾fun p : Σ i, Payload i => selectiveMap p.1 p.2)

private def selectiveProjection : selectiveTotal ⟶ arguments :=
  ComposableArrows.homMk₁ (↾Sigma.fst) (↾fun _ : Nat => ()) rfl

private abbrev selectiveValues := fiberFunctor (Over.mk selectiveProjection)

private def decodeSelectiveEntry (i : Fin 3) (b : Payload i) :
    selectiveValues.obj (generators.point i).right := ⟨⟨i, b⟩, rfl⟩

private def checkSelective (table : ∀ i, Payload i) : Bool :=
  FiniteTable.compare (fun _ (a b : Nat) => decide (a = b))
    (fun r : Fin 2 => selectiveMap r.castSucc (table r.castSucc))
    (fun r => selectiveMap r.succ (table r.succ))

private theorem checkSelective_reflects (table : ∀ i, Payload i) :
    checkSelective table = true ↔ ∀ r, (presentation.relation r).Holds
      (B := selectiveValues) (fun i => decodeSelectiveEntry i (table i)) := by
  apply presentation.check_eq_true selectiveValues (Code := fun _ => Nat)
    (fun _ n => ⟨n, rfl⟩) (fun _ a b => decide (a = b))
  · intro r a b
    rw [decide_eq_true_iff]
    exact ⟨fun same => Subtype.ext same, fun same => congrArg Subtype.val same⟩
  · intro r
    rfl
  · intro r
    rfl

private def selectiveTable : ∀ i, Payload i :=
  Fin.cases (0 : Nat) (Fin.cases () (Fin.cases false (fun i => i.elim0)))

theorem dependent_relation_checks_construct_and_reject :
    (∃ f : ((Algebra.valueDependentProduct (forget arguments)).obj selectiveValues).obj root,
      ∀ i, Algebra.evaluateGenerators generators f i = decodeSelectiveEntry i (selectiveTable i)) ∧
    checkSelective dependentTable = false ∧
    ¬(∀ r, (presentation.relation r).Holds
      (B := selectiveValues) (fun i => decodeSelectiveEntry i (dependentTable i))) := by
  have compatible := (checkSelective_reflects selectiveTable).1 rfl
  refine ⟨⟨Algebra.decodePresentation (B := selectiveValues) presentation decodeSelectiveEntry
    selectiveTable compatible, ?_⟩, rfl, ?_⟩
  · exact Algebra.decodePresentation_entry presentation decodeSelectiveEntry selectiveTable compatible
  · intro incompatible
    have accepted := (checkSelective_reflects dependentTable).2 incompatible
    cases accepted

private abbrev birthArguments := RestrictedEvidence.Examples.growing
private abbrev birthProjection := CategoryOfElements.map (forget birthArguments)
private abbrev birthArgument : birthArguments.Elements := ⟨1, ()⟩
private abbrev birthPoint : StructuredArrow root birthProjection :=
  StructuredArrow.mk (Y := birthArgument)
    (CategoryOfElements.homMk (F := context) _ _ RestrictedEvidence.Examples.step rfl)

private def birthGenerators : Generators birthProjection root 1 where
  point _ := birthPoint
  covers := by
    rintro ⟨_, ⟨w, a⟩, f⟩
    fin_cases w
    · exact a.elim
    · exact ⟨0, ⟨StructuredArrow.homMk
        (CategoryOfElements.homMk (F := birthArguments) _ _ (𝟙 _) (Unit.ext _ _))
        (Subtype.ext (Subsingleton.elim _ _))⟩⟩

private def birthPresentation : Presentation birthGenerators 0 where
  relation := Fin.elim0
  connected _ v w := by
    have same : v = w := by
      rcases v with ⟨i, v⟩
      rcases w with ⟨j, w⟩
      have equal : i = j := Subsingleton.elim _ _
      subst j
      exact congrArg (Sigma.mk i)
        (StructuredArrow.hom_ext v w (Subtype.ext (Subsingleton.elim _ _)))
    rw [same]
    exact Relation.EqvGen.refl _

private abbrev birthValues : birthArguments.Elements ⥤ Type := (Functor.const _).obj Bool

private noncomputable def bornFunction (b : Bool) :
    ((Algebra.valueDependentProduct (forget birthArguments)).obj birthValues).obj root :=
  Algebra.decodePresentation (B := birthValues) birthPresentation
    (Code := fun _ => Bool) (fun _ b => b) (fun _ => b) (fun r => r.elim0)

private theorem bornFunction_entry (b : Bool) (i : Fin 1) :
    Algebra.evaluateGenerators birthGenerators (bornFunction b) i = b :=
  Algebra.decodePresentation_entry (B := birthValues) birthPresentation
    (Code := fun _ => Bool) (fun _ b => b) (fun _ => b) (fun r => r.elim0) i

theorem future_birth_has_distinct_constructed_functions :
    IsEmpty (birthArguments.obj 0) ∧ bornFunction false ≠ bornFunction true := by
  refine ⟨by change IsEmpty Empty; infer_instance, ?_⟩
  intro equal
  have bad := congrArg (fun f => Algebra.evaluateGenerators birthGenerators f 0) equal
  simp only [bornFunction_entry] at bad
  cases bad

theorem future_birth_comparison_uses_realized_answers (a b : Bool) :
    FiniteTable.compare (fun _ (x y : Bool) => decide (x = y))
      (fun _ : Fin 1 => a) (fun _ => b) = true ↔ bornFunction a = bornFunction b :=
  Algebra.compareGenerators_eq_true birthGenerators (Code := fun _ => Bool) (fun _ b => b)
    (fun _ x y => decide (x = y)) (fun _ _ _ => decide_eq_true_iff)
    (fun _ => a) (fun _ => b) (bornFunction a) (bornFunction b)
    (fun i => (bornFunction_entry a i).symm) (fun i => (bornFunction_entry b i).symm)

end MinervaOrder.FutureEvidence.PresentationExamples

/-- info: 'MinervaOrder.FutureEvidence.PresentationExamples.relation_checks_reflect_compatibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PresentationExamples.relation_checks_reflect_compatibility

/-- info: 'MinervaOrder.FutureEvidence.PresentationExamples.relation_checks_reject_incompatible_entries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PresentationExamples.relation_checks_reject_incompatible_entries

/-- info: 'MinervaOrder.FutureEvidence.PresentationExamples.checked_entries_construct_actual_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PresentationExamples.checked_entries_construct_actual_product

/-- info: 'MinervaOrder.FutureEvidence.PresentationExamples.comparison_requires_only_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PresentationExamples.comparison_requires_only_coverage

/-- info: 'MinervaOrder.FutureEvidence.PresentationExamples.incompatible_generator_entries_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PresentationExamples.incompatible_generator_entries_rejected

/-- info: 'MinervaOrder.FutureEvidence.PresentationExamples.compatible_entries_construct_actual_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PresentationExamples.compatible_entries_construct_actual_product

/-- info: 'MinervaOrder.FutureEvidence.PresentationExamples.transitive_overlap_without_direct_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PresentationExamples.transitive_overlap_without_direct_edge

/-- info: 'MinervaOrder.FutureEvidence.PresentationExamples.dependent_entries_construct_actual_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PresentationExamples.dependent_entries_construct_actual_product

/-- info: 'MinervaOrder.FutureEvidence.PresentationExamples.dependent_relation_checks_construct_and_reject' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PresentationExamples.dependent_relation_checks_construct_and_reject

/-- info: 'MinervaOrder.FutureEvidence.PresentationExamples.future_birth_has_distinct_constructed_functions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PresentationExamples.future_birth_has_distinct_constructed_functions

/-- info: 'MinervaOrder.FutureEvidence.PresentationExamples.future_birth_comparison_uses_realized_answers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PresentationExamples.future_birth_comparison_uses_realized_answers

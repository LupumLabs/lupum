import Minerva.Affect.DependentCode.NestedFormation

/-! Every lexical prefix retains the actual earlier signed context. This is a
recursive proof proposition over existing functors and maps, not another packet
or execution carrier. Its suffix is the one consumed by `Nested.signed_call`. -/

namespace Minerva.Affect.DependentCode.Nested

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension Minerva.Affect.StableAppend
open scoped Classical

private def PrefixAt {ctx : Context} {code : Code} (formed : Formed ctx code)
    {R : Type} [Category R] (rootClock : R ⥤ Nat)
    {C : Type} [Category C] (clock : C ⥤ Nat) {A : C ⥤ Type} (outer : Formation.Tail A)
    (snapshot : LawfulPackets ctx)
    (entered : R ⥤ (totalFunctor outer.context).Elements)
    (back : (totalFunctor outer.context).Elements ⥤ R) : Prop :=
  entered ⋙ back = 𝟭 R ∧
  CategoryOfElements.π (totalFunctor outer.context) ⋙ clock = back ⋙ rootClock ∧
  (∀ {x y : R} (f : x ⟶ y),
    ((signed formed clock outer).map.app (entered.obj x) snapshot).app (entered.map f) =
      (queryDen formed snapshot (rootClock.obj y)).toFinset) ∧
  (∀ boundary : Body (monad.free.obj (snapshotValues ctx outer)),
    DependentExtension.extend (snapshotFamily ctx outer).free boundary ≫ (free formed clock outer).map.f =
      DependentExtension.extend (snapshotFamily (code.finalContext ctx) outer).free
        (mapBody (free formed clock outer).map boundary))

/-- All prefixes keep accumulated actual projections, inherited clocks, and the full remaining map. -/
def PrefixCoherence {ctx : Context} {code : Code} (formed : Formed ctx code) :
    ∀ {R : Type} [Category R] (_rootClock : R ⥤ Nat)
      {C : Type} [Category C] (_clock : C ⥤ Nat) {A : C ⥤ Type} (outer : Formation.Tail A)
      (_snapshot : LawfulPackets ctx)
      (_entered : R ⥤ (totalFunctor outer.context).Elements)
      (_back : (totalFunctor outer.context).Elements ⥤ R), Prop := by
  induction formed with
  | done =>
      intro R rootCategory rootClock C category clock A outer snapshot entered back
      exact PrefixAt .done rootClock clock outer snapshot entered back ∧ True
  | @call current calledFamily calledOrigin source continuation annotation producer body ih =>
      intro R rootCategory rootClock C category clock A outer snapshot entered back
      exact PrefixAt (Formed.call annotation producer body) rootClock clock outer snapshot entered back ∧
        (∀ x : (totalFunctor outer.context).Elements,
          (signed (.call annotation producer body) clock outer).map.app x snapshot =
            callProfile annotation producer body clock outer
              (signed body
                (CategoryOfElements.π (NestedAssignment.retainedContext (D := LawfulPackets current) outer) ⋙ clock)
                (NestedAssignment.localTail (Child (family := calledFamily) annotation) outer)) x snapshot) ∧
        (∀ child : Child (family := calledFamily) annotation snapshot,
          ih rootClock
            (CategoryOfElements.π (NestedAssignment.retainedContext (D := LawfulPackets current) outer) ⋙ clock)
            (NestedAssignment.localTail (Child (family := calledFamily) annotation) outer)
            (extend annotation snapshot child)
            (entered ⋙ enter annotation producer outer snapshot)
            (previous annotation outer ⋙ back))

section Accessors

variable {ctx : Context} {code : Code} {formed : Formed ctx code}
  {R : Type} [Category R] {rootClock : R ⥤ Nat}
  {C : Type} [Category C] {clock : C ⥤ Nat} {A : C ⥤ Type} {outer : Formation.Tail A}
  {snapshot : LawfulPackets ctx}
  {entered : R ⥤ (totalFunctor outer.context).Elements}
  {back : (totalFunctor outer.context).Elements ⥤ R}

theorem PrefixCoherence.retained
    (coherent : PrefixCoherence formed rootClock clock outer snapshot entered back) :
    entered ⋙ back = 𝟭 R := by
  cases formed <;> exact coherent.1.1

theorem PrefixCoherence.inherited_clock
    (coherent : PrefixCoherence formed rootClock clock outer snapshot entered back) :
    CategoryOfElements.π (totalFunctor outer.context) ⋙ clock = back ⋙ rootClock := by
  cases formed <;> exact coherent.1.2.1

/-- Endpoint agreement concerns the actual suffix after the accumulated entries. -/
theorem PrefixCoherence.future
    (coherent : PrefixCoherence formed rootClock clock outer snapshot entered back)
    {x y : R} (f : x ⟶ y) :
    ((signed formed clock outer).map.app (entered.obj x) snapshot).app (entered.map f) =
      (queryDen formed snapshot (rootClock.obj y)).toFinset := by
  cases formed <;> exact coherent.1.2.2.1 f

/-- Each earlier prefix has its own chosen extension, preserved by the complete remaining suffix. -/
theorem PrefixCoherence.preserves
    (coherent : PrefixCoherence formed rootClock clock outer snapshot entered back)
    (boundary : Body (monad.free.obj (snapshotValues ctx outer))) :
    DependentExtension.extend (snapshotFamily ctx outer).free boundary ≫ (free formed clock outer).map.f =
      DependentExtension.extend (snapshotFamily (code.finalContext ctx) outer).free
        (mapBody (free formed clock outer).map boundary) := by
  cases formed <;> exact coherent.1.2.2.2 boundary

end Accessors

section Call

variable {ctx : Context} {family : Family} {origin : Expr}
  {source : Scheduled.Code} {continuation : Code}
  {annotation : Has ctx origin (.read family.domain)}
  {producer : Scheduled.Formed ctx family origin source}
  {body : Formed (ctx ++ [FieldDecl.mk family origin]) continuation}
  {R : Type} [Category R] {rootClock : R ⥤ Nat}
  {C : Type} [Category C] {clock : C ⥤ Nat} {A : C ⥤ Type} {outer : Formation.Tail A}
  {snapshot : LawfulPackets ctx}
  {entered : R ⥤ (totalFunctor outer.context).Elements}
  {back : (totalFunctor outer.context).Elements ⥤ R}

/-- The recursively checked next-prefix map is literally the suffix in this call's interpretation. -/
theorem PrefixCoherence.call
    (coherent : PrefixCoherence (.call annotation producer body) rootClock clock outer snapshot entered back)
    (x : (totalFunctor outer.context).Elements) :
    (signed (.call annotation producer body) clock outer).map.app x snapshot =
      callProfile annotation producer body clock outer
        (signed body
          (CategoryOfElements.π (NestedAssignment.retainedContext (D := LawfulPackets ctx) outer) ⋙ clock)
          (NestedAssignment.localTail (Child (family := family) annotation) outer)) x snapshot :=
  coherent.2.1 x

/-- Every actual dependent child extends the whole snapshot before the next proof prefix. -/
theorem PrefixCoherence.next
    (coherent : PrefixCoherence (.call annotation producer body) rootClock clock outer snapshot entered back)
    (child : Child (family := family) annotation snapshot) :
    PrefixCoherence body rootClock
      (CategoryOfElements.π (NestedAssignment.retainedContext (D := LawfulPackets ctx) outer) ⋙ clock)
      (NestedAssignment.localTail (Child (family := family) annotation) outer)
      (extend annotation snapshot child)
      (entered ⋙ enter annotation producer outer snapshot) (previous annotation outer ⋙ back) :=
  coherent.2.2 child

end Call

private theorem at_of {ctx : Context} {code : Code} (formed : Formed ctx code)
    {R : Type} [Category R] (rootClock : R ⥤ Nat)
    {C : Type} [Category C] (clock : C ⥤ Nat) {A : C ⥤ Type} (outer : Formation.Tail A)
    (snapshot : LawfulPackets ctx)
    (entered : R ⥤ (totalFunctor outer.context).Elements)
    (back : (totalFunctor outer.context).Elements ⥤ R)
    (retains : entered ⋙ back = 𝟭 R)
    (clocks : CategoryOfElements.π (totalFunctor outer.context) ⋙ clock = back ⋙ rootClock) :
    PrefixAt formed rootClock clock outer snapshot entered back := by
  refine ⟨retains, clocks, ?_, preserves_extension formed clock outer⟩
  intro x y f
  rw [signed_future]
  have endpoint := congrArg (fun clock => clock.obj (entered.obj y)) clocks
  change clock.obj (entered.obj y).1 = rootClock.obj (back.obj (entered.obj y)) at endpoint
  have same := congrArg (fun functor => functor.obj y) retains
  change back.obj (entered.obj y) = y at same
  rw [same] at endpoint
  rw [endpoint]

private theorem coherent_of {ctx : Context} {code : Code} (formed : Formed ctx code) :
    ∀ {R : Type} [Category R] (rootClock : R ⥤ Nat)
      {C : Type} [Category C] (clock : C ⥤ Nat) {A : C ⥤ Type} (outer : Formation.Tail A)
      (snapshot : LawfulPackets ctx)
      (entered : R ⥤ (totalFunctor outer.context).Elements)
      (back : (totalFunctor outer.context).Elements ⥤ R),
      entered ⋙ back = 𝟭 R →
      CategoryOfElements.π (totalFunctor outer.context) ⋙ clock = back ⋙ rootClock →
      PrefixCoherence formed rootClock clock outer snapshot entered back := by
  induction formed with
  | done =>
      intro R rootCategory rootClock C category clock A outer snapshot entered back retains clocks
      exact ⟨at_of .done rootClock clock outer snapshot entered back retains clocks, True.intro⟩
  | @call current calledFamily calledOrigin source continuation annotation producer body ih =>
      intro R rootCategory rootClock C category clock A outer snapshot entered back retains clocks
      refine ⟨at_of (.call annotation producer body) rootClock clock outer snapshot entered back retains clocks,
        (fun x => signed_call annotation producer body clock outer x snapshot), ?_⟩
      intro child
      apply ih
      · change entered ⋙ (enter annotation producer outer snapshot ⋙ previous annotation outer) ⋙ back = 𝟭 R
        rw [enter_previous]
        exact retains
      · change previous annotation outer ⋙
            (CategoryOfElements.π (totalFunctor outer.context) ⋙ clock) =
          (previous annotation outer ⋙ back) ⋙ rootClock
        rw [clocks]
        rfl

/-- Syntax constructs the entire finite prefix proof, starting from the original actual signed base. -/
theorem all_prefixes {ctx : Context} {code : Code} (formed : Formed ctx code)
    {C : Type} [Category C] (clock : C ⥤ Nat) {A : C ⥤ Type} (outer : Formation.Tail A)
    (snapshot : LawfulPackets ctx) :
    PrefixCoherence formed (CategoryOfElements.π (totalFunctor outer.context) ⋙ clock) clock outer snapshot
      (𝟭 (totalFunctor outer.context).Elements) (𝟭 (totalFunctor outer.context).Elements) :=
  coherent_of formed _ clock outer snapshot _ _ rfl rfl

end Minerva.Affect.DependentCode.Nested

/-- info: 'Minerva.Affect.DependentCode.Nested.PrefixCoherence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.PrefixCoherence

/-- info: 'Minerva.Affect.DependentCode.Nested.PrefixCoherence.retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.PrefixCoherence.retained

/-- info: 'Minerva.Affect.DependentCode.Nested.PrefixCoherence.inherited_clock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.PrefixCoherence.inherited_clock

/-- info: 'Minerva.Affect.DependentCode.Nested.PrefixCoherence.future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.PrefixCoherence.future

/-- info: 'Minerva.Affect.DependentCode.Nested.PrefixCoherence.preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.PrefixCoherence.preserves

/-- info: 'Minerva.Affect.DependentCode.Nested.PrefixCoherence.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.PrefixCoherence.call

/-- info: 'Minerva.Affect.DependentCode.Nested.PrefixCoherence.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.PrefixCoherence.next

/-- info: 'Minerva.Affect.DependentCode.Nested.all_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.all_prefixes

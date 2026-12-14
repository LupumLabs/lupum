import Minerva.Affect.DependentCode.NestedOccurrences

/-! Independently supplied inner producers are indexed by outer source sites
before querying. Compatibility concerns every Nat endpoint at the actual whole
prefix and the fixed second-call annotation. Canonical recovery is a separate,
stronger exact compiler equation. No profile selects or synthesizes a source. -/

namespace Minerva.Affect.DependentCode.Nested

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension Minerva.Affect.StableAppend
open Minerva.Affect.ScheduleBank
open scoped Classical

variable {ctx : Context} {outerFamily innerFamily : Family} {outerOrigin innerOrigin : Expr}
  {outerCode innerCode : Scheduled.Code}

/-- The supplied source is formed at the actual extended context. The existing
second annotation fixes insertion and all its dependent whole-packet indices. -/
structure InnerTable
    (outerAnnotation : Has ctx outerOrigin (.read outerFamily.domain))
    (outerProducer : Scheduled.Formed ctx outerFamily outerOrigin outerCode)
    (innerAnnotation : Has (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain))
    (prescribed : Scheduled.Formed (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode)
    (snapshot : LawfulPackets ctx) where
  source : (site : Scheduled.Site outerCode) →
    Scheduled.Program (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin
  compatible : ∀ (site : Scheduled.Site outerCode) (endpoint : Nat),
    (queryDen (.call innerAnnotation (source site).formed .done)
      (extendAt outerAnnotation outerProducer snapshot site) endpoint).toFinset =
    (queryDen (.call innerAnnotation prescribed .done)
      (extendAt outerAnnotation outerProducer snapshot site) endpoint).toFinset

variable {outerAnnotation : Has ctx outerOrigin (.read outerFamily.domain)}
  {outerProducer : Scheduled.Formed ctx outerFamily outerOrigin outerCode}
  {innerAnnotation : Has (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)}
  {prescribed : Scheduled.Formed (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode}
  {snapshot : LawfulPackets ctx}

def InnerTable.Trace (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :=
  (site : Scheduled.Site outerCode) × Scheduled.Site (table.source site).raw

def InnerTable.final (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) : LawfulPackets ((ctx ++ [⟨outerFamily, outerOrigin⟩]) ++ [⟨innerFamily, innerOrigin⟩]) :=
  extendAt innerAnnotation (table.source trace.1).formed
    (extendAt outerAnnotation outerProducer snapshot trace.1) trace.2

/-- Parent selection uses the retained occurrence, including when values agree. -/
def InnerTable.parent (_table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : _table.Trace) : Scheduled.Site outerCode := trace.1

def InnerTable.bank (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :
    Bank table.Trace :=
  Bank.flatten (Bank.map (fun site =>
    Bank.map (Sigma.mk site) (siteBank (table.source site).raw)) (siteBank outerCode))

def InnerTable.canonical
    (outerAnnotation : Has ctx outerOrigin (.read outerFamily.domain))
    (outerProducer : Scheduled.Formed ctx outerFamily outerOrigin outerCode)
    (innerAnnotation : Has (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain))
    (prescribed : Scheduled.Formed (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode)
    (snapshot : LawfulPackets ctx) :
    InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot where
  source site := ⟨innerCode, (extendAt outerAnnotation outerProducer snapshot site).formed,
    innerAnnotation, prescribed⟩
  compatible _ _ := rfl

/-- Universal endpoint compatibility gives equality of the complete prescribed
profile at the actual inserted prefix and inherited current signed context. -/
theorem InnerTable.complete_profile
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    {C : Type} [Category C] (clock : C ⥤ Nat) {A : C ⥤ Type} (outer : Formation.Tail A)
    (x : (totalFunctor outer.context).Elements) (site : Scheduled.Site outerCode) :
    let inheritedClock := CategoryOfElements.π
      (NestedAssignment.retainedContext (D := LawfulPackets ctx) outer) ⋙ clock
    let current := NestedAssignment.localTail (Child outerAnnotation) outer
    let inserted := (enter outerAnnotation outerProducer outer snapshot).obj x
    (signed (.call innerAnnotation (table.source site).formed .done) inheritedClock current).map.app
        inserted (extendAt outerAnnotation outerProducer snapshot site) =
      (signed (.call innerAnnotation prescribed .done) inheritedClock current).map.app
        inserted (extendAt outerAnnotation outerProducer snapshot site) := by
  dsimp only
  apply Behavior.ext
  intro y arrow
  rw [signed_future, signed_future]
  exact table.compatible site _

def InnerTable.release
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) : Nat := max trace.1.release trace.2.release

theorem two_call_query (outerAnnotation : Has ctx outerOrigin (.read outerFamily.domain))
    (outerProducer : Scheduled.Formed ctx outerFamily outerOrigin outerCode)
    (innerAnnotation : Has (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain))
    (prescribed : Scheduled.Formed (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode)
    (snapshot : LawfulPackets ctx) (endpoint : Nat) :
    queryDen (.call outerAnnotation outerProducer (.call innerAnnotation prescribed .done)) snapshot endpoint =
      ((siteBank outerCode).query endpoint).flatMap (fun site =>
        queryDen (.call innerAnnotation prescribed .done)
          (extendAt outerAnnotation outerProducer snapshot site) endpoint) := by
  rw [queryDen, ← query_siteBank_children outerAnnotation outerProducer snapshot endpoint,
    List.flatMap_map]
  rfl

/-- Every returned pair retains the actual chosen outer site and inner site. -/
theorem InnerTable.query_final
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) (endpoint : Nat) :
    ((table.bank).query endpoint).map table.final =
      ((siteBank outerCode).query endpoint).flatMap (fun site =>
        queryDen (code := .call innerFamily innerOrigin (table.source site).raw .done)
          (.call innerAnnotation (table.source site).formed .done)
          (extendAt outerAnnotation outerProducer snapshot site) endpoint) := by
  rw [InnerTable.bank, Bank.query_flatten, Bank.query_map, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro site _
  rw [Bank.query_map, List.map_map]
  exact query_one_call innerAnnotation (table.source site).formed
    (extendAt outerAnnotation outerProducer snapshot site) endpoint

/-- Complete endpoint compatibility composes without replacing order or parent data
in the supplied table by its coarser support. -/
theorem InnerTable.compatible_support
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) (endpoint : Nat) :
    (((table.bank).query endpoint).map table.final).toFinset =
      (queryDen (.call outerAnnotation outerProducer (.call innerAnnotation prescribed .done))
        snapshot endpoint).toFinset := by
  rw [table.query_final, two_call_query]
  apply List.toFinset.ext
  intro answer
  constructor
  · intro returned
    obtain ⟨site, member, inner⟩ := List.mem_flatMap.mp returned
    exact List.mem_flatMap.mpr ⟨site, member,
      (List.toFinset.ext_iff.mp (table.compatible site endpoint) answer).mp inner⟩
  · intro returned
    obtain ⟨site, member, inner⟩ := List.mem_flatMap.mp returned
    exact List.mem_flatMap.mpr ⟨site, member,
      (List.toFinset.ext_iff.mp (table.compatible site endpoint) answer).mpr inner⟩

private theorem map_flatten {A B : Type} (f : A → B) (outer : Bank (Bank A)) :
    Bank.map f (Bank.flatten outer) = Bank.flatten (Bank.map (Bank.map f) outer) := by
  simp only [Bank.map, Bank.flatten, Bank.raiseTime, List.map_flatMap, List.flatMap_map, List.map_map]
  rfl

/-- Canonical recovery uses exactly the source body already present in the call,
and gives equality of complete ordered banks before querying or support. -/
theorem InnerTable.canonical_erasure
    (outerAnnotation : Has ctx outerOrigin (.read outerFamily.domain))
    (outerProducer : Scheduled.Formed ctx outerFamily outerOrigin outerCode)
    (innerAnnotation : Has (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain))
    (prescribed : Scheduled.Formed (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode)
    (snapshot : LawfulPackets ctx) :
    let table := InnerTable.canonical outerAnnotation outerProducer innerAnnotation prescribed snapshot
    Bank.map table.final table.bank =
      compile (.call outerAnnotation outerProducer (.call innerAnnotation prescribed .done)) snapshot := by
  dsimp only
  rw [InnerTable.bank, map_flatten]
  rw [compile, ← siteBank_children outerAnnotation outerProducer snapshot]
  simp only [Bank.map, List.map_map, Function.comp_def]
  apply congrArg Bank.flatten
  apply List.map_inj_left.mpr
  intro event _
  apply congrArg (Event.mk event.release)
  change Bank.map (extendAt innerAnnotation prescribed
    (extendAt outerAnnotation outerProducer snapshot event.value)) (siteBank innerCode) = _
  exact one_call_bank innerAnnotation prescribed
    (extendAt outerAnnotation outerProducer snapshot event.value)

/-- The full composed signed behavior compares every represented future endpoint;
the supplied table remains occurrence data, not a new signed semantic dictionary. -/
theorem InnerTable.composed_future
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    {C : Type} [Category C] (clock : C ⥤ Nat) {A : C ⥤ Type} (outer : Formation.Tail A)
    {x y : (totalFunctor outer.context).Elements} (arrow : x ⟶ y) :
    (((table.bank).query (clock.obj y.1)).map table.final).toFinset =
      ((signed (.call outerAnnotation outerProducer (.call innerAnnotation prescribed .done)) clock outer).map.app
        x snapshot).app arrow := by
  rw [signed_future]
  exact table.compatible_support _

end Minerva.Affect.DependentCode.Nested


/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.Trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.Trace

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.final

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.parent

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.bank

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.canonical

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.complete_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.complete_profile

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.release

/-- info: 'Minerva.Affect.DependentCode.Nested.two_call_query' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.two_call_query

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.query_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.query_final

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.compatible_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.compatible_support

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.canonical_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.canonical_erasure

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.composed_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.composed_future

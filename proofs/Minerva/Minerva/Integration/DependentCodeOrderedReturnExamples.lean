import Minerva.Integration.DependentCodeOrderedReturn

/-! Actual source programs distinguish parent incidence when their complete
erased values agree. The selected view uses all retained parent data, including
future differences. These examples confer no native execution authority. -/

namespace Minerva.Integration.DependentCodeOrderedReturnExamples

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Minerva.Affect.DependentCode Minerva.Affect.DependentCode.Nested
open Minerva.Affect.ScheduleBank DependentCodeOrderedReturn OrderedReturnKernel
open scoped Classical

private def initial : LawfulPackets [] := .nil 1
private abbrev zero : Expr := .ordinalZero .root
private abbrev last : Expr := .ordinalLast .root
private abbrev afterParent : Context := [⟨.ordinal, .root⟩]
private def afterParentFormed : CtxOK afterParent := .append .nil .root
private def outerAnnotation : Has [] .root (.read .tri) := .root
private def innerAnnotation : Has afterParent .root (.read .tri) := .root
private abbrev parents (delay : Nat) : Scheduled.Code := .choice (.emit 0 zero) (.emit delay zero)
private def parentsFormed (delay : Nat) : Scheduled.Formed [] .ordinal .root (parents delay) :=
  .choice (.emit (.ordinalZero .root)) (.emit (.ordinalZero .root))
private abbrev single : Scheduled.Code := .emit 2 zero
private abbrev double : Scheduled.Code := .choice single single
private def singleFormed : Scheduled.Formed afterParent .ordinal .root single := .emit (.ordinalZero .root)
private def doubleFormed : Scheduled.Formed afterParent .ordinal .root double := .choice singleFormed singleFormed
private def singleProgram : Scheduled.Program afterParent .ordinal .root :=
  ⟨single, afterParentFormed, innerAnnotation, singleFormed⟩
private def doubleProgram : Scheduled.Program afterParent .ordinal .root :=
  ⟨double, afterParentFormed, innerAnnotation, doubleFormed⟩

private theorem extension_eval_eq {context : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (annotation : Has context origin (.read family.domain))
    (first : Scheduled.Formed context family origin firstCode)
    (second : Scheduled.Formed context family origin secondCode) (current : LawfulPackets context)
    (left : Scheduled.Site firstCode) (right : Scheduled.Site secondCode)
    (same : Scheduled.evalSite first current.env () left = Scheduled.evalSite second current.env () right) :
    extendAt annotation first current left = extendAt annotation second current right := by
  have complete := (whole_childAt annotation first current left).trans
    (same.trans (whole_childAt annotation second current right).symm)
  exact congrArg (extend annotation current) (eq_of_heq (Sigma.mk.inj complete).2)

private theorem duplicate_support (current : LawfulPackets afterParent) (endpoint : Nat) :
    (queryDen (.call (family := .ordinal) innerAnnotation doubleFormed .done) current endpoint).toFinset =
      (queryDen (.call (family := .ordinal) innerAnnotation singleFormed .done) current endpoint).toFinset := by
  rw [← query_one_call, ← query_one_call, ← Bank.query_map, ← Bank.query_map]
  have doubleValues : Bank.map (extendAt innerAnnotation doubleFormed current) (siteBank double) =
      [⟨2, extendAt innerAnnotation singleFormed current .emit⟩,
        ⟨2, extendAt innerAnnotation singleFormed current .emit⟩] := by
    simp only [siteBank, double, single, Scheduled.sites, Bank.map, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, Scheduled.Site.release]
    rw [extension_eval_eq innerAnnotation doubleFormed singleFormed current (.left .emit) .emit rfl,
      extension_eval_eq innerAnnotation doubleFormed singleFormed current (.right .emit) .emit rfl]
  have singleValue : Bank.map (extendAt innerAnnotation singleFormed current) (siteBank single) =
      [⟨2, extendAt innerAnnotation singleFormed current .emit⟩] := by rfl'
  rw [doubleValues, singleValue]
  change (Bank.query [⟨2, extendAt innerAnnotation singleFormed current .emit⟩,
      ⟨2, extendAt innerAnnotation singleFormed current .emit⟩] endpoint).toFinset =
    (Bank.query [⟨2, extendAt innerAnnotation singleFormed current .emit⟩] endpoint).toFinset
  by_cases released : 2 ≤ endpoint <;> simp [released]

private def policy (delay : Nat) (swapped : Bool) : InnerTable
    (outerFamily := .ordinal) (innerFamily := .ordinal)
    outerAnnotation (parentsFormed delay) innerAnnotation singleFormed initial where
  source site := match site with
    | .left _ => if swapped then doubleProgram else singleProgram
    | .right _ => if swapped then singleProgram else doubleProgram
  compatible site endpoint := by
    cases site with
    | left child =>
        cases child
        cases swapped with
        | false => rfl
        | true => exact duplicate_support _ endpoint
    | right child =>
        cases child
        cases swapped with
        | false => exact duplicate_support _ endpoint
        | true => rfl

private def parentFlag {first second : Scheduled.Code} : Scheduled.Site (.choice first second) → Bool
  | .left _ => false
  | .right _ => true

private theorem policy_parent (delay : Nat) (swapped : Bool) (site : Scheduled.Site (parents delay)) :
    parentValue (policy delay swapped) site = parentValue (policy delay swapped) (.left .emit) := by
  cases site with
  | left child => cases child; rfl'
  | right child => cases child; rfl'

private theorem policy_survives (delay : Nat) (swapped : Bool) (trace : (policy delay swapped).Trace) :
    Survives (policy delay swapped) trace := by
  intro event member
  obtain ⟨original, _, same⟩ := List.mem_map.mp member
  exact (congrArg Event.value same).symm.trans
    ((policy_parent delay swapped original.value).trans (policy_parent delay swapped trace.1).symm)

private theorem selected_policy (delay : Nat) (swapped : Bool) :
    selected (policy delay swapped) = (policy delay swapped).bank := by
  unfold selected
  apply List.filter_eq_self.mpr
  intro event _
  simpa only [decide_eq_true_eq] using policy_survives delay swapped event.value

/-- Swapping the actual single/duplicate Programs preserves every complete
output value while changing the second occurrence's actual parent. -/
theorem same_values_different_second_parent :
    ((selected (policy 0 false)).query 2).map (value (policy 0 false)) =
      ((selected (policy 0 true)).query 2).map (value (policy 0 true)) ∧
    ((selected (policy 0 false)).query 2).map (fun trace => parentFlag trace.1) = [false, true, true] ∧
    ((selected (policy 0 true)).query 2).map (fun trace => parentFlag trace.1) = [false, false, true] ∧
    (((selected (policy 0 false)).query 2).map (fun trace => parentFlag trace.1))[1]? ≠
      (((selected (policy 0 true)).query 2).map (fun trace => parentFlag trace.1))[1]? ∧
    (displayedQuery (policy 0 false) 2).length = 3 := by
  rw [selected_policy, selected_policy]
  refine ⟨by rfl', by rfl', by rfl', ?_, ?_⟩
  · have first : ((policy 0 false).bank.query 2).map (fun trace => parentFlag trace.1) = [false, true, true] := by rfl'
    have second : ((policy 0 true).bank.query 2).map (fun trace => parentFlag trace.1) = [false, false, true] := by rfl'
    rw [first, second]
    intro same
    cases same
  · rw [displayedQuery, List.length_map, List.length_attach, selected_policy]
    rfl'

/-- The source-selected display erases to the actual selected extension at
every Nat future, using the computational prescribed dictionary. -/
theorem source_selected_extension (delay : Nat) (swapped : Bool) {anchor endpoint : Nat}
    (future : anchor ⟶ endpoint) :
    (displayedQuery (policy delay swapped) endpoint).toFinset =
      ((DependentExtension.extend (ReturnDisplay.positiveFamily (Bank.valueMap (Prod.fst :
        OutputData afterParent .ordinal → ParentData afterParent)))
        (dictionary (policy delay swapped)).body).app
          (bankPoint (parentBank (policy delay swapped)) anchor) PUnit.unit).app
            (bankArrow (parentBank (policy delay swapped)) future) :=
  displayedQuery_extend (policy delay swapped) future

/-- An unreleased parent retains its source position; its actual children are
clamped by both releases rather than renumbered when another row appears. -/
theorem delayed_parent_clamps_children :
    List.map Event.release (policy 3 false).bank = [2, 3, 3] ∧
    ((selected (policy 3 false)).query 2).map (fun trace => parentFlag trace.1) = [false] ∧
    ((selected (policy 3 false)).query 3).map (fun trace => parentFlag trace.1) = [false, true, true] ∧
    (Supplied.ofInnerTable (policy 3 false)).prefixSnapshot
        (Supplied.innerTableEquiv (policy 3 false) ⟨.right .emit, .left .emit⟩) 1 =
      parentPrefix (policy 3 false) (.right .emit) := by
  rw [selected_policy]
  exact ⟨by rfl', by rfl', by rfl', Supplied.innerTable_prefix _ _⟩

private abbrev laterParents : Scheduled.Code := .choice (.emit 0 zero) (.emit 7 last)
private def laterParentsFormed : Scheduled.Formed [] .ordinal .root laterParents :=
  .choice (.emit (.ordinalZero .root)) (.emit (.ordinalLast .root))
private def laterTable := InnerTable.canonical (outerFamily := .ordinal) (innerFamily := .ordinal)
  outerAnnotation laterParentsFormed innerAnnotation singleFormed initial
private def leftParent : Scheduled.Site laterParents := .left .emit
private def rightParent : Scheduled.Site laterParents := .right .emit

private theorem later_parents_differ : parentValue laterTable leftParent ≠ parentValue laterTable rightParent := by
  intro same
  have values := congrArg (fun data : ParentData afterParent => data.2.1.2.val) same
  change 0 = 2 at values
  cases values

private theorem later_no_survivor (trace : laterTable.Trace) : ¬ Survives laterTable trace := by
  intro survives
  have bank : parentBank laterTable =
      [⟨0, parentValue laterTable leftParent⟩, ⟨7, parentValue laterTable rightParent⟩] := by rfl'
  have first := survives ⟨0, parentValue laterTable leftParent⟩ (by
    rw [bank]
    exact List.mem_cons_self)
  have second := survives ⟨7, parentValue laterTable rightParent⟩ (by
    rw [bank]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _))
  exact later_parents_differ (first.trans second.symm)

private theorem selected_later_empty : selected laterTable = [] := by
  unfold selected
  apply List.filter_eq_nil_iff.mpr
  intro event _
  simpa only [decide_eq_true_eq] using later_no_survivor event.value

/-- A distinct later parent rules out displayed singleton evidence even when
the present parent support contains exactly one value and a raw child exists. -/
theorem later_parent_blocks_selected_output :
    (parentBank laterTable).query 2 = [parentValue laterTable leftParent] ∧
    (laterTable.bank.query 2).length = 1 ∧
    (parentBank laterTable).behavior 2 ≠ Behavior.pure (parentValue laterTable leftParent) ∧
    selected laterTable = [] := by
  refine ⟨by rfl', by rfl', ?_, selected_later_empty⟩
  intro singleton
  exact later_no_survivor ⟨leftParent, .emit⟩
    ((behavior_eq_pure_iff (parentBank laterTable) 2 (parentValue laterTable leftParent)).mp singleton).2

private abbrev badSource : Scheduled.Code := .choice single (.emit 7 last)
private def badFormed : Scheduled.Formed afterParent .ordinal .root badSource :=
  .choice singleFormed (.emit (.ordinalLast .root))
private def badProgram : Scheduled.Program afterParent .ordinal .root :=
  ⟨badSource, afterParentFormed, innerAnnotation, badFormed⟩
private def actualPrefix := parentPrefix (policy 0 false) (.left .emit)
private def zeroOutput := extendAt innerAnnotation badFormed actualPrefix (.left .emit)
private def laterOutput := extendAt innerAnnotation badFormed actualPrefix (.right .emit)

private theorem later_child_differs :
    (queryDen (.call (family := .ordinal) innerAnnotation badFormed .done) actualPrefix 7).toFinset ≠
      (queryDen (.call (family := .ordinal) innerAnnotation singleFormed .done) actualPrefix 7).toFinset := by
  intro same
  have actual : queryDen (.call (family := .ordinal) innerAnnotation badFormed .done) actualPrefix 7 =
      [zeroOutput, laterOutput] := by rfl'
  have expected : queryDen (.call (family := .ordinal) innerAnnotation singleFormed .done) actualPrefix 7 =
      [zeroOutput] := by rfl'
  rw [actual, expected] at same
  have member := (List.toFinset.ext_iff.mp same laterOutput).mp (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have equality := List.mem_singleton.mp member
  have values := congrArg (fun current => (current.lookup .ordinal 1 .root rfl).2.val) equality
  change 2 = 0 at values
  cases values

/-- A third value appearing later cannot replace the prescribed complete row,
despite matching its present support at the actual whole parent prefix. -/
theorem later_child_rejects_row_compatibility :
    (queryDen (.call (family := .ordinal) innerAnnotation badFormed .done) actualPrefix 2).toFinset =
      (queryDen (.call (family := .ordinal) innerAnnotation singleFormed .done) actualPrefix 2).toFinset ∧
    ¬ HeadCompatible (family := .ordinal) innerAnnotation singleFormed actualPrefix badProgram := by
  refine ⟨by rfl', ?_⟩
  intro compatible
  exact later_child_differs (compatible 7)

private def emptyTable := InnerTable.canonical (outerFamily := .ordinal) (innerFamily := .ordinal)
  outerAnnotation (Scheduled.Formed.empty (ctx := []) (family := .ordinal) (origin := .root))
    innerAnnotation singleFormed initial

/-- An empty outer producer succeeds with no complete traces or displayed
answers; the recursive embedding still retains the original zero-call prefix. -/
theorem empty_source_has_no_selected_answers :
    emptyTable.bank = [] ∧ selected emptyTable = [] ∧ displayedQuery emptyTable 5 = [] ∧
    ((Supplied.ofInnerTable emptyTable).take 0).final () = initial := by
  exact ⟨by rfl', by rfl', by rfl', rfl⟩

end Minerva.Integration.DependentCodeOrderedReturnExamples

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnExamples.same_values_different_second_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnExamples.same_values_different_second_parent

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnExamples.source_selected_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnExamples.source_selected_extension

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnExamples.delayed_parent_clamps_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnExamples.delayed_parent_clamps_children

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnExamples.later_parent_blocks_selected_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnExamples.later_parent_blocks_selected_output

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnExamples.later_child_rejects_row_compatibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnExamples.later_child_rejects_row_compatibility

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnExamples.empty_source_has_no_selected_answers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnExamples.empty_source_has_no_selected_answers

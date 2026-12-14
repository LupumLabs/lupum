import Minerva.Integration.OrderedReturnKernel
import Minerva.Affect.DependentCode.NestedSuppliedOccurrences

/-! A site-indexed source dictionary realizes the existing displayed-return
section. Coarse values retain the root and every packet, excluding formation
presentations. The raw source bank remains unchanged; a separate finite filter
implements complete-profile singleton survival. Logical sites create no native
return, execution permission or custody. No general selected substitution law
is asserted for value maps that can create new singleton profiles. -/

namespace Minerva.Integration.DependentCodeOrderedReturn

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Minerva.Affect.DependentCode Minerva.Affect.DependentCode.Nested
open Minerva.Affect.ScheduleBank OrderedReturnKernel
open scoped Classical

set_option backward.isDefEq.respectTransparency false

/-- Observable snapshot data do not inspect a Type-valued formation certificate. -/
abbrev ParentData (ctx : Context) := Fin 3 × PacketData ctx

/-- The complete old prefix and the fresh whole packet encode the new prefix. -/
abbrev OutputData (ctx : Context) (family : Family) := ParentData ctx × Packet family

def snapshotData {ctx : Context} (snapshot : LawfulPackets ctx) : ParentData ctx :=
  ⟨snapshot.root, snapshot.packets⟩

def outputData {ctx : Context} {family : Family} (origin : Expr)
    (value : OutputData ctx family) : ParentData (ctx ++ [⟨family, origin⟩]) :=
  ⟨value.1.1, value.1.2.snoc ⟨family, origin⟩ value.2⟩

variable {ctx : Context} {outerFamily innerFamily : Family} {outerOrigin innerOrigin : Expr}
  {outerCode innerCode : Scheduled.Code}
  {outerAnnotation : Has ctx outerOrigin (.read outerFamily.domain)}
  {outerProducer : Scheduled.Formed ctx outerFamily outerOrigin outerCode}
  {innerAnnotation : Has (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)}
  {prescribed : Scheduled.Formed (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode}
  {snapshot : LawfulPackets ctx}

def parentPrefix (_table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (site : Scheduled.Site outerCode) : LawfulPackets (ctx ++ [⟨outerFamily, outerOrigin⟩]) :=
  extendAt outerAnnotation outerProducer snapshot site

def parentValue (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (site : Scheduled.Site outerCode) : ParentData (ctx ++ [⟨outerFamily, outerOrigin⟩]) :=
  snapshotData (parentPrefix table site)

def parentBank (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :=
  Bank.map (parentValue table) (siteBank outerCode)

/-- The source record retains the actual dependent parent and child sites. -/
def value (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) : OutputData (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily :=
  ⟨parentValue table trace.1,
    Scheduled.evalSite (table.source trace.1).formed (parentPrefix table trace.1).env () trace.2⟩

def actualRow (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (site : Scheduled.Site outerCode) :=
  Bank.map (fun child => value table ⟨site, child⟩) (siteBank (table.source site).raw)

/-- This value-indexed row is compiled from the prescribed source in the raw
data environment. It neither chooses nor reconstructs an actual row Program. -/
def dictionary (_table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :
    OrderedRows (Prod.fst : OutputData (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily →
      ParentData (ctx ++ [⟨outerFamily, outerOrigin⟩])) where
  rows a := Bank.map (Prod.mk a) (Scheduled.compile prescribed (a.2.env a.1) ())
  over a event member := by
    obtain ⟨original, _, same⟩ := List.mem_map.mp member
    exact (congrArg (fun item => item.value.1) same).symm

theorem value_parent (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) : (value table trace).1 = parentValue table trace.1 := rfl

/-- Reconstruction retains the root, every earlier packet and the actual fresh
whole packet; it does not compare arbitrary formation presentations. -/
theorem value_output_data (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) : outputData innerOrigin (value table trace) = snapshotData (table.final trace) := by
  change (⟨(parentPrefix table trace.1).root,
      (parentPrefix table trace.1).packets.snoc ⟨innerFamily, innerOrigin⟩
        (Scheduled.evalSite (table.source trace.1).formed (parentPrefix table trace.1).env () trace.2)⟩ :
        ParentData ((ctx ++ [⟨outerFamily, outerOrigin⟩]) ++ [⟨innerFamily, innerOrigin⟩])) = _
  change _ = (⟨(parentPrefix table trace.1).root,
    (parentPrefix table trace.1).packets.snoc ⟨innerFamily, innerOrigin⟩
      (whole innerAnnotation (parentPrefix table trace.1)
        (childAt innerAnnotation (table.source trace.1).formed (parentPrefix table trace.1) trace.2))⟩ :
      ParentData ((ctx ++ [⟨outerFamily, outerOrigin⟩]) ++ [⟨innerFamily, innerOrigin⟩]))
  rw [whole_childAt]

private theorem siteBank_values {context : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (formed : Scheduled.Formed context family origin code)
    (env : BareEnv context Unit) :
    Bank.map (Scheduled.evalSite formed env ()) (siteBank code) = Scheduled.compile formed env () := by
  simpa only [siteBank, Scheduled.occurrences, Bank.map, List.map_map, Function.comp_def]
    using Scheduled.erase_occurrences formed env ()

private theorem fresh_index (context : Context) (declaration : FieldDecl) :
    (context ++ [declaration])[context.length]? = some declaration := by simp

private theorem inserted_row {context : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (annotation : Has context origin (.read family.domain))
    (formed : Scheduled.Formed context family origin code) (current : LawfulPackets context) (endpoint : Nat) :
    (queryDen (.call annotation formed .done) current endpoint).map
      (fun final => (snapshotData current,
        final.lookup family context.length origin (fresh_index context ⟨family, origin⟩))) =
      (Bank.map (Prod.mk (snapshotData current)) (Scheduled.compile formed current.env ())).query endpoint := by
  rw [← query_one_call, ← siteBank_values formed current.env, Bank.query_map, Bank.query_map, List.map_map,
    List.map_map]
  apply List.map_congr_left
  intro site _
  exact congrArg (Prod.mk (snapshotData current))
    (extendAt_packet annotation formed current site (fresh_index context ⟨family, origin⟩))

private theorem mapped_support {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (items : List α) :
    (items.map f).toFinset = items.toFinset.image f := by
  ext item
  simp

/-- Whole inserted-prefix compatibility entails every endpoint of the actual
site row agrees with the computational prescribed value row. -/
theorem actualRow_support (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (site : Scheduled.Site outerCode) (endpoint : Nat) :
    ((actualRow table site).query endpoint).toFinset =
      (((dictionary table).rows (parentValue table site)).query endpoint).toFinset := by
  let project : LawfulPackets ((ctx ++ [⟨outerFamily, outerOrigin⟩]) ++ [⟨innerFamily, innerOrigin⟩]) →
      OutputData (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily := fun final =>
    (parentValue table site, final.lookup innerFamily
      (ctx ++ [(⟨outerFamily, outerOrigin⟩ : FieldDecl)]).length innerOrigin (fresh_index _ _))
  have projected := congrArg (Finset.image project) (table.compatible site endpoint)
  have mapped := (mapped_support project
    (queryDen (.call innerAnnotation (table.source site).formed .done) (parentPrefix table site) endpoint)).trans
      (projected.trans (mapped_support project
        (queryDen (.call innerAnnotation prescribed .done) (parentPrefix table site) endpoint)).symm)
  have actual : actualRow table site =
      Bank.map (Prod.mk (snapshotData (parentPrefix table site)))
        (Scheduled.compile (table.source site).formed (parentPrefix table site).env ()) := by
    rw [← siteBank_values]
    simp only [actualRow, value, parentValue, Bank.map, List.map_map, Function.comp_def]
  calc
    _ = ((queryDen (.call innerAnnotation (table.source site).formed .done)
        (parentPrefix table site) endpoint).map project).toFinset := by
      rw [actual]
      exact congrArg List.toFinset
        (inserted_row innerAnnotation (table.source site).formed (parentPrefix table site) endpoint).symm
    _ = ((queryDen (.call innerAnnotation prescribed .done)
        (parentPrefix table site) endpoint).map project).toFinset := mapped
    _ = _ := congrArg List.toFinset
      (inserted_row innerAnnotation prescribed (parentPrefix table site) endpoint)

theorem raw_query (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (endpoint : Nat) : table.bank.query endpoint =
      ((siteBank outerCode).query endpoint).flatMap (fun site =>
        ((siteBank (table.source site).raw).query endpoint).map (Sigma.mk site)) := by
  exact Bank.query_bindSigma (siteBank outerCode) (fun site => siteBank (table.source site).raw) endpoint

theorem mem_raw_query (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) (endpoint : Nat) : trace ∈ table.bank.query endpoint ↔
      trace.1 ∈ (siteBank outerCode).query endpoint ∧
        trace.2 ∈ (siteBank (table.source trace.1).raw).query endpoint := by
  rw [raw_query]
  constructor
  · intro member
    obtain ⟨site, outer, childMember⟩ := List.mem_flatMap.mp member
    obtain ⟨child, inner, same⟩ := List.mem_map.mp childMember
    have parents := congrArg Sigma.fst same
    cases parents
    have children := eq_of_heq (Sigma.mk.inj same).2
    cases children
    exact ⟨outer, inner⟩
  · rintro ⟨outer, inner⟩
    exact List.mem_flatMap.mpr ⟨trace.1, outer, List.mem_map.mpr ⟨trace.2, inner, rfl⟩⟩

private theorem parent_available
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (endpoint : Nat) (trace : table.Trace) (member : trace ∈ table.bank.query endpoint) :
    (value table trace).1 ∈ (parentBank table).query endpoint := by
  rw [parentBank, Bank.query_map]
  exact List.mem_map.mpr ⟨trace.1, ((mem_raw_query table trace endpoint).mp member).1, rfl⟩

/-- All retained parent data, including delayed ones, must equal this parent.
This is a finite source condition, not a current-support approximation. -/
@[reducible]
def Survives (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) : Prop :=
  OrderedReturnKernel.SourceView.Survives (parentBank table) (value table) Prod.fst trace

/-- Selection is a separate view; the original table bank and source records
remain available with their original order and complete admission domain. -/
@[reducible]
noncomputable def selected (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :
    Bank table.Trace := OrderedReturnKernel.SourceView.selected (parentBank table) table.bank (value table) Prod.fst

theorem selected_query (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (endpoint : Nat) : (selected table).query endpoint =
      (table.bank.query endpoint).filter (fun trace => decide (Survives table trace)) :=
  OrderedReturnKernel.SourceView.selected_query (parentBank table) table.bank (value table) Prod.fst endpoint

theorem mem_selected_query (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) (endpoint : Nat) : trace ∈ (selected table).query endpoint ↔
      trace ∈ table.bank.query endpoint ∧ Survives table trace :=
  OrderedReturnKernel.SourceView.mem_selected_query (parentBank table) table.bank (value table) Prod.fst trace endpoint

theorem selected_sublist (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :
    (selected table).Sublist table.bank :=
  OrderedReturnKernel.SourceView.selected_sublist (parentBank table) table.bank (value table) Prod.fst

theorem selected_query_sublist (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (endpoint : Nat) : ((selected table).query endpoint).Sublist (table.bank.query endpoint) :=
  OrderedReturnKernel.SourceView.selected_query_sublist (parentBank table) table.bank (value table) Prod.fst endpoint

theorem selected_singleton (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) (endpoint : Nat) (member : trace ∈ (selected table).query endpoint) :
    (parentBank table).behavior endpoint = Behavior.pure (parentValue table trace.1) :=
  OrderedReturnKernel.SourceView.selected_singleton (parentBank table) table.bank (value table) Prod.fst
    (parent_available table) trace endpoint member

/-- This finite selected view realizes the prescribed value dictionary at every
endpoint, while its records retain the actual site-indexed sources. -/
theorem selected_values_mem (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (endpoint : Nat) (answer : OutputData (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily) :
    answer ∈ ((selected table).query endpoint).map (value table) ↔
      answer ∈ ((dictionary table).rows answer.1).query endpoint ∧
        (parentBank table).behavior endpoint = Behavior.pure answer.1 := by
  constructor
  · intro member
    obtain ⟨trace, retained, same⟩ := List.mem_map.mp member
    subst answer
    have raw := ((mem_selected_query table trace endpoint).mp retained).1
    have actual : value table trace ∈ (actualRow table trace.1).query endpoint := by
      rw [actualRow, Bank.query_map]
      exact List.mem_map.mpr ⟨trace.2, ((mem_raw_query table trace endpoint).mp raw).2, rfl⟩
    exact ⟨(List.toFinset.ext_iff.mp (actualRow_support table trace.1 endpoint) _).mp actual,
      selected_singleton table trace endpoint retained⟩
  · rintro ⟨row, singleton⟩
    obtain ⟨current, allParents⟩ := (behavior_eq_pure_iff (parentBank table) endpoint answer.1).mp singleton
    rw [parentBank, Bank.query_map] at current
    obtain ⟨site, outer, sameParent⟩ := List.mem_map.mp current
    have actual : answer ∈ (actualRow table site).query endpoint :=
      (List.toFinset.ext_iff.mp (actualRow_support table site endpoint) answer).mpr (sameParent ▸ row)
    rw [actualRow, Bank.query_map] at actual
    obtain ⟨child, inner, same⟩ := List.mem_map.mp actual
    let trace : table.Trace := ⟨site, child⟩
    have survives : Survives table trace := by
      intro event member
      exact (allParents event member).trans sameParent.symm
    exact List.mem_map.mpr ⟨trace,
      (mem_selected_query table trace endpoint).mpr
        ⟨(mem_raw_query table trace endpoint).mpr ⟨outer, inner⟩, survives⟩, same⟩

/-- The displayed proof is constructed from this actual selected source record. -/
noncomputable def display (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (endpoint : Nat) (trace : { trace : table.Trace // trace ∈ (selected table).query endpoint }) :
    (ReturnDisplay.totalFamily (Bank.valueMap (Prod.fst :
      OutputData (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily → _))).obj
        (bankPoint (parentBank table) endpoint) :=
  OrderedReturnKernel.SourceView.display (parentBank table) table.bank (value table) Prod.fst
    (parent_available table) endpoint trace

/-- Attaching the displayed proof preserves actual source order and duplicates. -/
noncomputable def displayedQuery (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (endpoint : Nat) := ((selected table).query endpoint).attach.map (display table endpoint)

theorem displayedQuery_mem (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (endpoint : Nat) (answer : (ReturnDisplay.totalFamily (Bank.valueMap (Prod.fst :
      OutputData (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily → _))).obj
        (bankPoint (parentBank table) endpoint)) :
    answer ∈ displayedQuery table endpoint ↔
      answer.val ∈ ((selected table).query endpoint).map (value table) :=
  OrderedReturnKernel.SourceView.displayedQuery_mem (parentBank table) table.bank (value table) Prod.fst
    (parent_available table) endpoint answer

/-- Typed erasure agrees with the independently constructed complete-profile
section at every actual Nat future, including its singleton evidence. -/
theorem displayedQuery_future (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    {anchor endpoint : Nat} (future : anchor ⟶ endpoint) :
    (displayedQuery table endpoint).toFinset =
      (((dictionary table).profileSection).app (bankPoint (parentBank table) anchor) PUnit.unit).app
        (bankArrow (parentBank table) future) := by
  apply Finset.ext
  intro answer
  rw [List.mem_toFinset, displayedQuery_mem, (dictionary table).profileSection_mem]
  constructor
  · intro member
    exact ((selected_values_mem table endpoint answer.val).mp member).1
  · intro member
    exact (selected_values_mem table endpoint answer.val).mpr ⟨member, answer.property⟩

/-- The source-selected view is the actual selected dependent extension, by
the core algebraicity and exact original boundary theorem. -/
theorem displayedQuery_extend (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    {anchor endpoint : Nat} (future : anchor ⟶ endpoint) :
    (displayedQuery table endpoint).toFinset =
      ((DependentExtension.extend (ReturnDisplay.positiveFamily (Bank.valueMap (Prod.fst :
        OutputData (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily → _)))
        (dictionary table).body).app (bankPoint (parentBank table) anchor) PUnit.unit).app
          (bankArrow (parentBank table) future) := by
  rw [← (dictionary table).profileSection_eq_extend]
  exact displayedQuery_future table future

/-- Displayed erasure keeps the exact root and all original and freshly
inserted packet data in the original actual source order. -/
theorem displayedQuery_output_data (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (endpoint : Nat) :
    (displayedQuery table endpoint).map (fun answer => outputData innerOrigin answer.val) =
      ((selected table).query endpoint).map (fun trace => snapshotData (table.final trace)) := by
  rw [displayedQuery, List.map_map]
  change ((selected table).query endpoint).attach.map
      (fun trace => outputData innerOrigin (value table trace.val)) = _
  calc
    _ = ((selected table).query endpoint).attach.map
        (fun trace => snapshotData (table.final trace.val)) := by
      apply List.map_congr_left
      intro trace _
      exact value_output_data table trace.val
    _ = _ := List.attach_map_val (l := (selected table).query endpoint)
      (f := fun trace => snapshotData (table.final trace))

/-- The selected view embeds into the existing recursive witness by its actual
source equivalence. No second witness carrier or source reconstruction is used. -/
theorem selected_supplied_bank (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :
    Bank.map (Supplied.innerTableEquiv table) (selected table) =
      (Supplied.ofInnerTable table).bank.filter (fun event =>
        decide (Survives table ((Supplied.innerTableEquiv table).symm event.value))) := by
  change Bank.map (Supplied.innerTableEquiv table)
      (OrderedReturnKernel.SourceView.selected (parentBank table) table.bank (value table) Prod.fst) =
    OrderedReturnKernel.SourceView.selected (parentBank table) (Supplied.ofInnerTable table).bank
      (fun token => value table ((Supplied.innerTableEquiv table).symm token)) Prod.fst
  rw [← Supplied.innerTable_bank]
  exact OrderedReturnKernel.SourceView.selected_map (parentBank table) table.bank (value table)
    (fun token => value table ((Supplied.innerTableEquiv table).symm token)) Prod.fst Prod.fst
    (Supplied.innerTableEquiv table) (fun trace => by rw [Equiv.symm_apply_apply])

end Minerva.Integration.DependentCodeOrderedReturn

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.ParentData' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.ParentData

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.OutputData' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.OutputData

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.snapshotData' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.snapshotData

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.outputData' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.outputData

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.parentPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.parentPrefix

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.parentValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.parentValue

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.parentBank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.parentBank

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.value

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.actualRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.actualRow

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.dictionary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.dictionary

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.value_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.value_parent

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.value_output_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.value_output_data

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.actualRow_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.actualRow_support

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.raw_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.raw_query

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.mem_raw_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.mem_raw_query

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.Survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.Survives

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.selected

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.selected_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.selected_query

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.mem_selected_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.mem_selected_query

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.selected_sublist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.selected_sublist

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.selected_query_sublist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.selected_query_sublist

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.selected_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.selected_singleton

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.selected_values_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.selected_values_mem

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.display' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.display

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.displayedQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.displayedQuery

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.displayedQuery_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.displayedQuery_mem

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.displayedQuery_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.displayedQuery_future

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.displayedQuery_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.displayedQuery_extend

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.displayedQuery_output_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.displayedQuery_output_data

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.selected_supplied_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.selected_supplied_bank

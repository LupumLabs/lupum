import Minerva.Integration.OrderedReturnKernel

/-! Controls for actual displayed-return transport. Row branching and retained
duplicates are separate from upward singleton-survival/deletion. The relabeling
control refutes an unrestricted value-map square; it changes no TypedSubst API. -/

namespace Minerva.Integration.OrderedReturnKernelExamples

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Minerva.Affect.ScheduleBank OrderedReturnKernel
open scoped Classical

set_option backward.isDefEq.respectTransparency false

private def identityRows (A : Type) : OrderedRows (id : A → A) where
  rows a := [⟨0, a⟩]
  over a event member := by
    have same : event = ⟨0, a⟩ := List.mem_singleton.mp member
    exact same ▸ rfl

private def emptyRows {A Y : Type} (ρ : Y → A) : OrderedRows ρ where
  rows _ := []
  over _ _ member := False.elim (List.not_mem_nil member)

private def branching : OrderedRows (Prod.fst : Bool × Fin 2 → Bool) where
  rows a := if a then [⟨3, (true, 0)⟩, ⟨1, (true, 1)⟩, ⟨3, (true, 0)⟩] else []
  over a event member := by
    cases a with
    | false => exact False.elim (List.not_mem_nil member)
    | true =>
        change event ∈ [⟨3, (true, 0)⟩, ⟨1, (true, 1)⟩, ⟨3, (true, 0)⟩] at member
        rcases List.mem_cons.mp member with same | member
        · exact same ▸ rfl
        rcases List.mem_cons.mp member with same | member
        · exact same ▸ rfl
        exact List.mem_singleton.mp member ▸ rfl

private noncomputable def selected {A Y : Type} {ρ : Y → A}
    (rows : OrderedRows ρ) (bank : Bank A) (endpoint : Nat) : Finset Y :=
  ((rows.profileSection.app (bankPoint bank 0) PUnit.unit).app
    (bankArrow bank (homOfLE (Nat.zero_le endpoint)))).image Subtype.val

private theorem selected_mem {A Y : Type} {ρ : Y → A}
    (rows : OrderedRows ρ) (bank : Bank A) (endpoint : Nat) (value : Y) :
    value ∈ selected rows bank endpoint ↔
      value ∈ (rows.rows (ρ value)).query endpoint ∧
        ρ value ∈ bank.query endpoint ∧ ∀ event ∈ bank, event.value = ρ value :=
  rows.profileSection_bank_values bank (homOfLE (Nat.zero_le endpoint)) value

private theorem identity_selected_mem {A : Type} (bank : Bank A) (endpoint : Nat) (value : A) :
    value ∈ selected (identityRows A) bank endpoint ↔
      value ∈ bank.query endpoint ∧ ∀ event ∈ bank, event.value = value := by
  rw [selected_mem]
  have retained : value ∈ ((identityRows A).rows value).query endpoint := by
    exact Bank.mem_query.mpr ⟨⟨0, value⟩, List.mem_singleton_self _, Nat.zero_le endpoint, rfl⟩
  exact and_iff_right retained

/-- Empty finite rows produce no displayed value at any actual future point. -/
theorem empty_rows_all_futures {A Y : Type} (ρ : Y → A)
    (x : (totalFunctor (ReturnDisplay.tail (values A))).Elements) :
    ((emptyRows ρ).profileSection.app x PUnit.unit) = Behavior.empty := by
  apply Behavior.ext
  intro y future
  apply Finset.eq_empty_of_forall_notMem
  intro value member
  exact List.not_mem_nil ((emptyRows ρ).profileSection_mem future value |>.mp member)

/-- The source row retains its three positions and 3,1,3 release order; only
the native kernel's support forgets the repeated complete output. -/
theorem duplicate_outputs_mixed_releases :
    (branching.rows true).query 0 = [] ∧
      (branching.rows true).query 1 = [(true, 1)] ∧
      (branching.rows true).query 3 = [(true, 0), (true, 1), (true, 0)] ∧
      (branching.kernel.map.app 0 true).app (homOfLE (show 0 ≤ 3 by decide)) =
        ({(true, 0), (true, 1)} : Finset (Bool × Fin 2)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [branching.kernel_future]
  rw [show (branching.rows true).query 3 = [(true, 0), (true, 1), (true, 0)] from rfl]
  ext value
  simp only [List.mem_toFinset, List.mem_cons, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-- Duplication is retained by the row, while the actual complete-profile
section has precisely the released semantic support at every endpoint. -/
theorem branching_selected_support (endpoint : Nat) (value : Bool × Fin 2) :
    value ∈ selected branching [⟨0, true⟩] endpoint ↔
      value ∈ (branching.rows true).query endpoint := by
  rw [selected_mem]
  constructor
  · rintro ⟨row, _, all⟩
    have same : true = value.1 := all ⟨0, true⟩ (List.mem_singleton_self _)
    exact same.symm ▸ row
  · intro row
    have same : value.1 = true := by
      obtain ⟨event, retained, _, output⟩ := Bank.mem_query.mp row
      exact output ▸ branching.over true event retained
    refine ⟨same.symm ▸ row, ?_, ?_⟩
    · exact same.symm ▸ Bank.mem_query.mpr
        ⟨⟨0, true⟩, List.mem_singleton_self _, Nat.zero_le endpoint, rfl⟩
    · intro event retained
      exact (congrArg Event.value (List.mem_singleton.mp retained)).trans same.symm

private def delayed : Bank Bool := [⟨3, true⟩]

/-- All eventual values agree, but complete purity and output availability
begin only at the first parent release. -/
theorem delayed_first_release :
    (∀ event ∈ delayed, event.value = true) ∧
      delayed.behavior 0 ≠ Behavior.pure true ∧
      selected (identityRows Bool) delayed 0 = ∅ ∧
      selected (identityRows Bool) delayed 3 = {true} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro event retained
    exact congrArg Event.value (List.mem_singleton.mp retained)
  · intro same
    have current := ((behavior_eq_pure_iff delayed 0 true).mp same).1
    exact List.not_mem_nil current
  · apply Finset.eq_empty_of_forall_notMem
    intro value member
    exact List.not_mem_nil ((identity_selected_mem delayed 0 value).mp member).1
  · apply Finset.ext
    intro value
    rw [identity_selected_mem]
    cases value <;> decide

private def single : Bank Bool := [⟨0, true⟩]
private def laterDistinct : Bank Bool := [⟨0, true⟩, ⟨4, false⟩]

private theorem laterDistinct_not_pure (n : Nat) (a : Bool) :
    laterDistinct.behavior n ≠ Behavior.pure a := by
  intro same
  have all := ((behavior_eq_pure_iff laterDistinct n a).mp same).2
  have first : true = a := all ⟨0, true⟩ (by simp [laterDistinct])
  have second : false = a := all ⟨4, false⟩ (by simp [laterDistinct])
  exact Bool.noConfusion (first.trans second.symm)

private theorem laterDistinct_selected_empty (endpoint : Nat) :
    selected (identityRows Bool) laterDistinct endpoint = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro value member
  have inside := (identity_selected_mem laterDistinct endpoint value).mp member
  exact laterDistinct_not_pure endpoint value
    ((behavior_eq_pure_iff laterDistinct endpoint value).mpr inside)

/-- An identical current row cannot distinguish a pure complete profile from
one with a different value scheduled later. The selected operation does. -/
theorem equal_current_rows_different_complete_outputs :
    single.query 0 = laterDistinct.query 0 ∧
      selected (identityRows Bool) single 0 = {true} ∧
      selected (identityRows Bool) laterDistinct 0 = ∅ := by
  refine ⟨rfl, ?_, laterDistinct_selected_empty 0⟩
  apply Finset.ext
  intro value
  rw [identity_selected_mem]
  cases value <;> decide

private noncomputable def strictPoint :
    (tailContext (ReturnDisplay.tail (values Bool))).Elements :=
  ⟨0, ⟨⟨Behavior.pure true, laterDistinct.behavior 0,
    singleton_included (laterDistinct.behavior 0) true
      (List.mem_toFinset.mpr (Bank.mem_query.mpr
        ⟨⟨0, true⟩, by simp [laterDistinct], Nat.le_refl 0, rfl⟩))⟩, PUnit.unit⟩⟩

private noncomputable def lowerSeed :
    (ReturnDisplay.lowerFamily (Bank.valueMap (id : Bool → Bool))).obj strictPoint :=
  ⟨true, rfl⟩

private noncomputable def lowerProfile : Behavior
    (ReturnDisplay.totalFamily (Bank.valueMap (id : Bool → Bool)))
    ((CategoryOfElements.map
      (smallerTail (ReturnDisplay.tail (values Bool)) (ReturnDisplay.negative (values Bool)))).obj
      strictPoint) := Behavior.pure lowerSeed

/-- The actual chosen upward map sends a nonbottom singleton to bottom at
this strict inclusion. It is not constant identity transport. -/
theorem actual_upward_transport_deletes :
    lowerProfile ≠ Behavior.empty ∧
      (ReturnDisplay.positiveFamily (Bank.valueMap (id : Bool → Bool))).transport.f.app
        strictPoint lowerProfile = Behavior.empty := by
  constructor
  · intro same
    have member : lowerSeed ∈ lowerProfile.app (𝟙 _) := by
      exact Finset.mem_singleton.mpr (Subtype.ext rfl)
    rw [same] at member
    exact Finset.notMem_empty _ member
  · apply Behavior.ext
    intro y future
    apply Finset.eq_empty_of_forall_notMem
    intro value _
    have same : laterDistinct.behavior y.1 = y.2.1 := congrArg Sigma.fst future.property
    exact laterDistinct_not_pure y.1 value.val (same.trans value.property)

/-- A noninjective value map creates singleton outputs. Mapping old selected
outputs therefore fails to commute with re-running the selected operation;
this is a negative control, not an assumed TypedSubst comparison. -/
theorem noninjective_relabeling_creates_outputs :
    (false : Bool) ≠ true ∧ (fun _ : Bool => ()) false = (fun _ : Bool => ()) true ∧
      (selected (identityRows Bool) laterDistinct 0).image (fun _ => ()) = ∅ ∧
      selected (identityRows Unit) (Bank.map (fun _ : Bool => ()) laterDistinct) 0 = {()} ∧
      (selected (identityRows Bool) laterDistinct 0).image (fun _ => ()) ≠
        selected (identityRows Unit) (Bank.map (fun _ : Bool => ()) laterDistinct) 0 := by
  have old : (selected (identityRows Bool) laterDistinct 0).image (fun _ => ()) = ∅ := by
    rw [laterDistinct_selected_empty]
    rfl
  have new : selected (identityRows Unit) (Bank.map (fun _ : Bool => ()) laterDistinct) 0 = {()} := by
    apply Finset.ext
    intro value
    cases value
    rw [identity_selected_mem]
    decide
  refine ⟨by decide, rfl, old, new, ?_⟩
  rw [old, new]
  decide

open OrderedReturnKernel.SourceView

private def witnessBank : Bank (Fin 3) := [⟨3, 0⟩, ⟨1, 1⟩, ⟨3, 2⟩]
private def witnessParent (_ : Fin 3) : Bool := true
private def coarseWitness (witness : Fin 3) : Bool × Fin 2 :=
  (true, if witness.val = 1 then 1 else 0)

private theorem witness_available (endpoint : Nat) (witness : Fin 3)
    (_member : witness ∈ witnessBank.query endpoint) : witnessParent witness ∈ single.query endpoint :=
  Bank.mem_query.mpr ⟨⟨0, true⟩, List.mem_singleton_self _, Nat.zero_le endpoint, rfl⟩

private theorem witness_selected :
    OrderedReturnKernel.SourceView.selected single witnessBank id witnessParent = witnessBank := by
  apply List.filter_eq_self.mpr
  intro event _
  apply decide_eq_true
  intro parent retained
  exact congrArg Event.value (List.mem_singleton.mp retained)

/-- Identity observations retain sites that the coarse output maps to duplicate values. -/
theorem witness_and_coarse_display_orders :
    (displayedQuery single witnessBank id witnessParent witness_available 3).map Subtype.val =
        ([0, 1, 2] : List (Fin 3)) ∧
      (displayedQuery single witnessBank coarseWitness Prod.fst witness_available 3).map Subtype.val =
        [(true, 0), (true, 1), (true, 0)] := by
  constructor
  · rw [displayedQuery_values, witness_selected]
    rfl
  · rw [displayedQuery_values]
    change ((OrderedReturnKernel.SourceView.selected single witnessBank id witnessParent).query 3).map coarseWitness = _
    rw [witness_selected]
    rfl

private theorem mapped_available (endpoint : Nat) (witness : Unit × Fin 3)
    (_member : witness ∈ (Bank.map (fun site => ((), site)) witnessBank).query endpoint) :
    true ∈ single.query endpoint :=
  Bank.mem_query.mpr ⟨⟨0, true⟩, List.mem_singleton_self _, Nat.zero_le endpoint, rfl⟩

/-- A witness map may change the displayed type without erasing any source site. -/
theorem exact_display_across_witness_types (endpoint : Nat) :
    (displayedQuery single witnessBank id witnessParent witness_available endpoint).map
        (fun answer => ((), answer.val)) =
      (displayedQuery single (Bank.map (fun site => ((), site)) witnessBank) id
        (fun _ => true) mapped_available endpoint).map Subtype.val := by
  have left := displayedQuery_values single witnessBank id witnessParent witness_available endpoint
  have right := displayedQuery_values single (Bank.map (fun site => ((), site)) witnessBank) id
    (fun _ => true) mapped_available endpoint
  have mapped := selected_map single witnessBank id (id : Unit × Fin 3 → Unit × Fin 3)
    witnessParent (fun _ => true) (fun site => ((), site)) (fun _ => rfl)
  change (displayedQuery single witnessBank id witnessParent witness_available endpoint).map
      (fun answer => (answer.val : Fin 3)) =
    ((OrderedReturnKernel.SourceView.selected single witnessBank id witnessParent).query endpoint).map id at left
  change (displayedQuery single (Bank.map (fun site => ((), site)) witnessBank) id
    (fun _ => true) mapped_available endpoint).map (fun answer => (answer.val : Unit × Fin 3)) =
    ((OrderedReturnKernel.SourceView.selected single (Bank.map (fun site => ((), site)) witnessBank) id
      (fun _ => true)).query endpoint).map id at right
  calc
    _ = ((OrderedReturnKernel.SourceView.selected single witnessBank id witnessParent).query endpoint).map
        (fun site => ((), site)) := by
      simpa only [List.map_map, List.map_id, Function.comp_def] using
        congrArg (List.map (fun site : Fin 3 => ((), site))) left
    _ = _ := by
      rw [← Bank.query_map, mapped]
      exact (right.trans (List.map_id _)).symm

private theorem later_witness_available (endpoint : Nat) (witness : Fin 3)
    (_member : witness ∈ witnessBank.query endpoint) : witnessParent witness ∈ laterDistinct.query endpoint :=
  Bank.mem_query.mpr ⟨⟨0, true⟩, List.mem_cons_self, Nat.zero_le endpoint, rfl⟩

private theorem later_witness_selected_empty :
    OrderedReturnKernel.SourceView.selected laterDistinct witnessBank id witnessParent = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro event _
  simp only [decide_eq_true_eq]
  intro survives
  have impossible : false = true := survives ⟨4, false⟩
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  cases impossible

/-- A delayed distinct parent blocks a released witness despite singleton current support. -/
theorem delayed_parent_blocks_witness_view :
    witnessBank.query 1 = [1] ∧ laterDistinct.query 1 = [true] ∧
      OrderedReturnKernel.SourceView.selected laterDistinct witnessBank id witnessParent = [] ∧
      displayedQuery laterDistinct witnessBank id witnessParent later_witness_available 1 = [] := by
  refine ⟨rfl, rfl, later_witness_selected_empty, ?_⟩
  apply List.eq_nil_of_length_eq_zero
  simp [later_witness_selected_empty]

end Minerva.Integration.OrderedReturnKernelExamples

/-- info: 'Minerva.Integration.OrderedReturnKernelExamples.empty_rows_all_futures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernelExamples.empty_rows_all_futures

/-- info: 'Minerva.Integration.OrderedReturnKernelExamples.duplicate_outputs_mixed_releases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernelExamples.duplicate_outputs_mixed_releases

/-- info: 'Minerva.Integration.OrderedReturnKernelExamples.branching_selected_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernelExamples.branching_selected_support

/-- info: 'Minerva.Integration.OrderedReturnKernelExamples.delayed_first_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernelExamples.delayed_first_release

/-- info: 'Minerva.Integration.OrderedReturnKernelExamples.equal_current_rows_different_complete_outputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernelExamples.equal_current_rows_different_complete_outputs

/-- info: 'Minerva.Integration.OrderedReturnKernelExamples.actual_upward_transport_deletes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernelExamples.actual_upward_transport_deletes

/-- info: 'Minerva.Integration.OrderedReturnKernelExamples.noninjective_relabeling_creates_outputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernelExamples.noninjective_relabeling_creates_outputs

/-- info: 'Minerva.Integration.OrderedReturnKernelExamples.witness_and_coarse_display_orders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernelExamples.witness_and_coarse_display_orders

/-- info: 'Minerva.Integration.OrderedReturnKernelExamples.exact_display_across_witness_types' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernelExamples.exact_display_across_witness_types

/-- info: 'Minerva.Integration.OrderedReturnKernelExamples.delayed_parent_blocks_witness_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernelExamples.delayed_parent_blocks_witness_view

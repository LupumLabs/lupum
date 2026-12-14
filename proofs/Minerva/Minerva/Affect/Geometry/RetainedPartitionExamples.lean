import Minerva.Affect.Geometry.RetainedPartition

/-! Retained terminal tags and partial-bit observations preserve complete evidence. -/

namespace Minerva.Affect.Geometry.RetainedPartition.Examples

open CategoryTheory MinervaOrder.FutureEvidence
open Contextual

abbrev World := Bool
local instance : Category World := Preorder.smallCategory World

/-- Three immutable terminal tags accompany a payload; the tag alone is not that payload. -/
abbrev TaggedContext (Payload : Type) : World ⥤ Type :=
  (Functor.const World).obj (Fin 3 × Payload)

def terminalTag (Payload : Type) : Readout (TaggedContext Payload) 3 :=
  ofEvaluation (fun _ value => value.1) (fun _ _ => rfl)

theorem terminal_tag_cell (Payload : Type) (label : Fin 3)
    (c : (TaggedContext Payload).Elements) :
    (cell (terminalTag Payload) label).holds c ↔ c.2.1 = label :=
  cell_holds _ _ _

/-- Reconstruction recovers the full algebra carrier, including any retained payload evidence. -/
theorem terminal_reconstruction (Payload : Type)
    (X : Algebra (TaggedContext Payload).Elements) (c : (TaggedContext Payload).Elements)
    (x : X.A.obj c) :
    (partitionEquiv (terminalTag Payload) X c).symm
      ((partitionEquiv (terminalTag Payload) X c) x) = x :=
  (partitionEquiv (terminalTag Payload) X c).symm_apply_apply x

/-- Classification itself merges distinct payloads; the fixed parts must still retain full evidence. -/
theorem terminal_tag_forgets_payload :
    let left : (TaggedContext Bool).Elements := ⟨false, 0, false⟩
    let right : (TaggedContext Bool).Elements := ⟨false, 0, true⟩
    left ≠ right ∧ tag (terminalTag Bool) left = tag (terminalTag Bool) right := by
  dsimp only
  constructor
  · intro same
    have impossible := congrArg (fun c : (TaggedContext Bool).Elements => c.2.2) same
    cases impossible
  · rfl

/-- The three successful partial-bit observations can be retained as distinct finite labels. -/
def optionTag : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

theorem optionTag_injective : Function.Injective optionTag := by
  intro left right same
  cases left with
  | none => cases right with
    | none => rfl
    | some b => cases b <;> cases same
  | some a => cases right with
    | none => cases a <;> cases same
    | some b => cases a <;> cases b <;> (first | rfl | cases same)

/-- A supplied natural partial-bit readout gives the exact transport proof for its finite tags. -/
def partialBitReadout {Γ : World ⥤ Type}
    (read : Γ ⟶ (Functor.const World).obj (ULift (Option Bool))) : Readout Γ 3 :=
  ofEvaluation (fun c value => optionTag ((read.app c value).down)) (by
    intro c d f value
    exact congrArg (fun result => optionTag result.down) (read.naturality_apply f value))

theorem partial_bit_cell {Γ : World ⥤ Type}
    (read : Γ ⟶ (Functor.const World).obj (ULift (Option Bool)))
    (result : Option Bool) (c : Γ.Elements) :
    (cell (partialBitReadout read) (optionTag result)).holds c ↔
      (read.app c.1 c.2).down = result := by
  rw [cell_holds]
  change optionTag ((read.app c.1 c.2).down) = optionTag result ↔ _
  exact optionTag_injective.eq_iff

abbrev UnitContext : World ⥤ Type := (Functor.const World).obj Unit

def onlyZero : Readout UnitContext 3 :=
  ofEvaluation (fun _ _ => 0) (fun _ _ => rfl)

def noTags : Fin 3 → Bool := fun _ => false

def onlyTwo : Fin 3 → Bool := fun k => decide (k = 2)

theorem unseen_masks_distinct : noTags ≠ onlyTwo := by
  intro same
  have impossible := congrFun same 2
  change false = true at impossible
  cases impossible

/-- A syntactically different mask of an unobserved tag has the same cut on every algebra. -/
theorem unseen_mask_cut_equal (X : Algebra UnitContext.Elements) :
    (phase onlyZero noTags).cutHom X = (phase onlyZero onlyTwo).cutHom X :=
  mask_same_on_image onlyZero noTags onlyTwo (fun _ => rfl) X

abbrev UnitValues : (TaggedContext Unit).Elements ⥤ Type := (Functor.const _).obj Unit

/-- Every retained tag occurs and the inhabited free algebra supplies nonbottom realizations. -/
theorem complete_tags_free_masks_faithful : Function.Injective
    (fun keep : Fin 3 → Bool =>
      (phase (terminalTag Unit) keep).cutHom (monad.free.obj UnitValues)) := by
  apply mask_operator_injective
  intro label
  let c : (TaggedContext Unit).Elements := ⟨false, label, ()⟩
  obtain ⟨x, nonbottom⟩ := PersistentObservation.free_nonbottom
    UnitValues (fun _ => ⟨()⟩) c
  exact ⟨c, x, rfl, nonbottom⟩

/-- Zero labels do not silently assume a default branch: an inhabited context rules out such a readout. -/
theorem zero_labels_require_empty_context (o : Readout UnitContext 0) : False :=
  Fin.elim0 (tag o ⟨false, ()⟩)

end Minerva.Affect.Geometry.RetainedPartition.Examples

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.World' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.World

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.TaggedContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.TaggedContext

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.terminalTag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.terminalTag

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.terminal_tag_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.terminal_tag_cell

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.terminal_reconstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.terminal_reconstruction

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.terminal_tag_forgets_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.terminal_tag_forgets_payload

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.optionTag' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.optionTag

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.optionTag_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.optionTag_injective

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.partialBitReadout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.partialBitReadout

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.partial_bit_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.partial_bit_cell

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.UnitContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.UnitContext

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.onlyZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.onlyZero

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.noTags' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.noTags

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.onlyTwo' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.onlyTwo

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.unseen_masks_distinct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.unseen_masks_distinct

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.unseen_mask_cut_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.unseen_mask_cut_equal

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.UnitValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.UnitValues

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.complete_tags_free_masks_faithful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.complete_tags_free_masks_faithful

/-- info: 'Minerva.Affect.Geometry.RetainedPartition.Examples.zero_labels_require_empty_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.RetainedPartition.Examples.zero_labels_require_empty_context

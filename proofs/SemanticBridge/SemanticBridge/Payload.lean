import DependentPayload.Evaluation
import DependentPayload.Admission

namespace SemanticBridge.Payload

open Aeneas Aeneas.Std Result dependent_payload

abbrev Packet := List (List (List Nat))

def encodeBits (bits : List Bool) : List Nat := bits.map fun bit => if bit then 1 else 0

def encodeRegion (region : Region) : List (List Nat) :=
  region.clauses.val.map fun clause => clause.atoms.val.map (fun n : Usize => n.val)

def encodeOperands (world : Slice Bool) (index : Index) (payload : Payload) : Packet :=
  [[encodeBits world.val], encodeRegion index.lower, encodeRegion index.extension,
    encodeRegion payload.input, [encodeBits payload.bits.val]]

def encodeInput (world : Slice Bool) (index : Index) (payload : Payload) (budget : Usize) : Packet :=
  [[budget.val]] :: encodeOperands world index payload

def encodeSeal : Seal → Nat
  | .Empty => 0
  | .Lower => 1
  | .UpperInput => 2

def encodeModel : DependentPayload.Outcome Record → Packet
  | (.Ok record, remaining) => [[0, encodeSeal record.tag, remaining]] ::
      encodeOperands record.world record.index record.payload
  | (.Err .WorkBudget, remaining) => [[[1, 0, remaining]]]
  | (.Err (.Name atom), remaining) => [[[1, 1, atom.val, remaining]]]
  | (.Err .NotAdmitted, remaining) => [[[1, 2, remaining]]]

def encodeReturn (out : core.result.Result Record PackError × Usize) : Packet :=
  encodeModel (DependentPayload.observe out)

def CallAt (world : Slice Bool) (index : Index) (payload : Payload) (budget : Usize)
    (inputCode outputCode : Packet) : Prop :=
  encodeInput world index payload budget = inputCode ∧
    ∃ out, dependent_payload.pack world index payload budget = ok out ∧
      encodeReturn out = outputCode

def checkAt (world : Slice Bool) (index : Index) (payload : Payload) (budget : Usize)
    (inputCode outputCode : Packet) : Bool :=
  encodeInput world index payload budget == inputCode &&
    encodeModel (DependentPayload.packModel world index payload budget.val) == outputCode

theorem checkAt_iff (world : Slice Bool) (index : Index) (payload : Payload) (budget : Usize)
    (inputCode outputCode : Packet) :
    checkAt world index payload budget inputCode outputCode = true ↔
      CallAt world index payload budget inputCode outputCode := by
  obtain ⟨actual, returned, model⟩ := DependentPayload.pack world index payload budget
  simp only [checkAt, Bool.and_eq_true, beq_iff_eq, CallAt]
  constructor
  · rintro ⟨input, output⟩
    exact ⟨input, actual, returned, by simpa only [encodeReturn, model] using output⟩
  · rintro ⟨input, out, run, output⟩
    have same := Result.ok.inj (returned.symm.trans run)
    subst out
    exact ⟨input, by simpa only [encodeReturn, model] using output⟩

theorem checkAt_complete (world : Slice Bool) (index : Index) (payload : Payload) (budget : Usize) :
    ∃ out, dependent_payload.pack world index payload budget = ok out ∧
      checkAt world index payload budget (encodeInput world index payload budget)
        (encodeReturn out) = true := by
  obtain ⟨out, returned, _⟩ := DependentPayload.pack world index payload budget
  exact ⟨out, returned, (checkAt_iff _ _ _ _ _ _).mpr ⟨rfl, out, returned, rfl⟩⟩

def CheckedCall (inputCode outputCode : Packet) : Prop :=
  ∃ world index payload budget, CallAt world index payload budget inputCode outputCode

theorem checkAt_sound {world : Slice Bool} {index : Index} {payload : Payload} {budget : Usize}
    {inputCode outputCode : Packet}
    (accepted : checkAt world index payload budget inputCode outputCode = true) :
    CheckedCall inputCode outputCode :=
  ⟨world, index, payload, budget, (checkAt_iff _ _ _ _ _ _).mp accepted⟩

private theorem map_injective {A B : Type} {f : A → B} (injective : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro left right same
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons head tail ih =>
      cases right with
      | nil => simp at same
      | cons other rest =>
          simp only [List.map_cons, List.cons.injEq] at same
          exact congrArg₂ List.cons (injective same.1) (ih same.2)

theorem bits_injective : Function.Injective encodeBits := by
  apply map_injective
  intro left right same
  cases left <;> cases right <;> simp_all

theorem region_injective : Function.Injective encodeRegion := by
  intro left right same
  have atoms : Function.Injective (fun clause : Clause => clause.atoms.val.map (fun n : Usize => n.val)) := by
    intro a b equal
    have values := map_injective (f := fun n : Usize => n.val) (fun _ _ => UScalar.eq_of_val_eq) equal
    cases a with | mk a => cases b with | mk b =>
      cases a; cases b; congr
  have clauses := map_injective atoms same
  cases left with | mk left => cases right with | mk right =>
    cases left; cases right; congr

theorem operands_injective {world otherWorld : Slice Bool} {index otherIndex : Index}
    {payload otherPayload : Payload}
    (same : encodeOperands world index payload = encodeOperands otherWorld otherIndex otherPayload) :
    world = otherWorld ∧ index = otherIndex ∧ payload = otherPayload := by
  simp only [encodeOperands, List.cons.injEq, and_true] at same
  obtain ⟨worldCode, lowerCode, extensionCode, inputCode, bitsCode⟩ := same
  have hw := bits_injective worldCode
  have hl := region_injective lowerCode
  have he := region_injective extensionCode
  have hi := region_injective inputCode
  have hb := bits_injective bitsCode
  refine ⟨?_, ?_, ?_⟩
  · cases world; cases otherWorld; congr
  · cases index; cases otherIndex; congr
  · cases payload with | mk input bits => cases otherPayload with | mk otherInput otherBits =>
      cases bits; cases otherBits; congr

theorem input_injective {world otherWorld : Slice Bool} {index otherIndex : Index}
    {payload otherPayload : Payload} {budget otherBudget : Usize}
    (same : encodeInput world index payload budget = encodeInput otherWorld otherIndex otherPayload otherBudget) :
    world = otherWorld ∧ index = otherIndex ∧ payload = otherPayload ∧ budget = otherBudget := by
  simp only [encodeInput, List.cons.injEq, and_true] at same
  obtain ⟨hw, hi, hp⟩ := operands_injective same.2
  exact ⟨hw, hi, hp, UScalar.eq_of_val_eq same.1⟩

theorem model_encoding_injective : Function.Injective encodeModel := by
  rintro ⟨left, remaining⟩ ⟨right, otherRemaining⟩ same
  cases left <;> cases right <;> simp only [encodeModel, List.cons.injEq, and_true] at same
  case Ok.Ok left right =>
    obtain ⟨header, operands⟩ := same
    simp only [true_and] at header
    obtain ⟨tag, rfl⟩ := header
    have tags : left.tag = right.tag := by
      cases h : left.tag <;> cases k : right.tag <;> simp_all [encodeSeal]
    obtain ⟨hw, hi, hp⟩ := operands_injective operands
    cases left; cases right; congr
  case Ok.Err record error => cases error <;> simp at same
  case Err.Ok error record => cases error <;> simp at same
  case Err.Err left right =>
    cases left <;> cases right <;> simp_all
    exact UScalar.eq_of_val_eq same.1

theorem return_encoding_injective : Function.Injective encodeReturn := by
  intro left right same
  have observed := model_encoding_injective same
  have result : left.1 = right.1 := congrArg (fun out : DependentPayload.Outcome Record => out.1) observed
  have remaining : left.2.val = right.2.val := congrArg (fun out : DependentPayload.Outcome Record => out.2) observed
  exact Prod.ext result (UScalar.eq_of_val_eq remaining)

theorem accepted_return {world : Slice Bool} {index : Index} {payload : Payload} {budget : Usize}
    {inputCode outputCode : Packet} {out : core.result.Result Record PackError × Usize}
    (checked : CallAt world index payload budget inputCode outputCode)
    (code : encodeReturn out = outputCode) :
    dependent_payload.pack world index payload budget = ok out := by
  obtain ⟨_, actual, returned, encoded⟩ := checked
  exact (return_encoding_injective (encoded.trans code.symm)) ▸ returned

theorem accepted_success {world : Slice Bool} {index : Index} {payload : Payload}
    {budget remaining : Usize} {record : Record} {inputCode : Packet}
    (checked : CallAt world index payload budget inputCode (encodeReturn (.Ok record, remaining))) :
    DependentPayload.ValidInputs world.val.length index payload ∧
      budget.val = remaining.val + DependentPayload.work index payload ∧
      ∃ tag, DependentPayload.chooseSeal payload.bits.val
        (DependentPayload.regionValue world.val index.lower.clauses.val)
        (DependentPayload.regionValue world.val index.extension.clauses.val)
        (DependentPayload.regionValue world.val payload.input.clauses.val) = .Ok tag ∧
        record = ⟨world, index, payload, tag⟩ :=
  DependentPayload.pack_success
    ((DependentPayload.pack_outcome_iff _ _ _ _ _).mp (accepted_return checked rfl)).symm

end SemanticBridge.Payload

/-- info: 'SemanticBridge.Payload.checkAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.checkAt_iff
/-- info: 'SemanticBridge.Payload.checkAt_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.checkAt_complete
/-- info: 'SemanticBridge.Payload.checkAt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.checkAt_sound
/-- info: 'SemanticBridge.Payload.bits_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.bits_injective
/-- info: 'SemanticBridge.Payload.region_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.region_injective
/-- info: 'SemanticBridge.Payload.operands_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.operands_injective
/-- info: 'SemanticBridge.Payload.input_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.input_injective
/-- info: 'SemanticBridge.Payload.model_encoding_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.model_encoding_injective
/-- info: 'SemanticBridge.Payload.return_encoding_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.return_encoding_injective
/-- info: 'SemanticBridge.Payload.accepted_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.accepted_return
/-- info: 'SemanticBridge.Payload.accepted_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Payload.accepted_success

import DependentPayload.Types
import MinervaOrder.FutureEvidenceFiniteRelationExamples

/-! The finite Rust payload carrier represents the full dependent total space. -/

namespace DependentPayload.Collection

open dependent_payload.collection

abbrev SemanticPayload := MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.Payload

def inputValue : Input → Fin 3
  | .Zero => 0
  | .One => 1
  | .Two => 2

def encodeInput (n : Fin 3) : Input :=
  if n.val = 0 then .Zero else if n.val = 1 then .One else .Two

theorem input_decode_encode (n : Fin 3) : inputValue (encodeInput n) = n := by
  fin_cases n <;> rfl

theorem input_encode_decode (input : Input) : encodeInput (inputValue input) = input := by
  cases input <;> rfl

def inputEquiv : Input ≃ Fin 3 where
  toFun := inputValue
  invFun := encodeInput
  left_inv := input_encode_decode
  right_inv := input_decode_encode

def decode : Payload → SemanticPayload
  | .Zero => ⟨0, 0⟩
  | .One false => ⟨1, 0⟩
  | .One true => ⟨1, 1⟩
  | .Two .Zero => ⟨2, 0⟩
  | .Two .One => ⟨2, 1⟩
  | .Two .Two => ⟨2, 2⟩

def encode (p : SemanticPayload) : Payload :=
  if p.1.val = 0 then .Zero
  else if p.1.val = 1 then .One (p.2.val != 0)
  else .Two (if p.2.val = 0 then .Zero else if p.2.val = 1 then .One else .Two)

theorem decode_encode (p : SemanticPayload) : decode (encode p) = p := by
  rcases p with ⟨witness, payload⟩
  fin_cases witness <;> fin_cases payload <;> rfl

theorem encode_decode (p : Payload) : encode (decode p) = p := by
  rcases p with _ | b | t
  · rfl
  · cases b <;> rfl
  · cases t <;> rfl

def payloadEquiv : Payload ≃ SemanticPayload where
  toFun := decode
  invFun := encode
  left_inv := encode_decode
  right_inv := decode_encode

end DependentPayload.Collection

/-- info: 'DependentPayload.Collection.SemanticPayload' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.SemanticPayload

/-- info: 'DependentPayload.Collection.inputValue' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.inputValue

/-- info: 'DependentPayload.Collection.decode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.decode

/-- info: 'DependentPayload.Collection.encode' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.encode

/-- info: 'DependentPayload.Collection.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.decode_encode

/-- info: 'DependentPayload.Collection.encode_decode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.encode_decode

/-- info: 'DependentPayload.Collection.payloadEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.payloadEquiv

/-- info: 'DependentPayload.Collection.encodeInput' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.encodeInput

/-- info: 'DependentPayload.Collection.input_decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.input_decode_encode

/-- info: 'DependentPayload.Collection.input_encode_decode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.input_encode_decode

/-- info: 'DependentPayload.Collection.inputEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.inputEquiv

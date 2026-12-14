import SemanticBridge.PayloadTransform

namespace SemanticBridge.PayloadTransform

open Aeneas Aeneas.Std dependent_payload
open DependentPayload.Transform
open Payload

def encodeBuffers (buffers : Buffers) : Packet :=
  [[buffers.1.val.map (·.val)], [buffers.2.1.val.map (·.val)], [encodeBits buffers.2.2.val]]

def encodeState (state : State) : Packet :=
  [[[state.clauses, state.usedAtoms, state.usedBits, state.remaining]],
    [state.ends], [state.atoms.map (·.val)], [encodeBits state.bits]]

def encodeFailure : transform.Error → Nat
  | .WorkBudget => 0
  | .ClauseCapacity => 1
  | .AtomCapacity => 2
  | .BitCapacity => 3

def encodeOrigin (world : Slice Bool) (index : Index) (tag : Seal) : Packet :=
  [[[0, encodeSeal tag]], [encodeBits world.val], encodeRegion index.lower, encodeRegion index.extension]

def encodeOutput (out : Output) : Packet :=
  (match out.1 with
    | .Ok value => encodeOrigin value.world value.index value.tag
    | .Err (.pack .WorkBudget) => [[[1, 0]]]
    | .Err (.pack (.Name atom)) => [[[1, 1, atom.val]]]
    | .Err (.pack .NotAdmitted) => [[[1, 2]]]
    | .Err (.transform refusal) => [[[2, encodeFailure refusal.kind]]]) ++ encodeState (outputState out)

def encodeModel (source : Record) (out : Outcome) : Packet :=
  (match out.1 with
    | .Ok _ => encodeOrigin source.world source.index source.tag
    | .Err error => [[[2, encodeFailure error]]]) ++ encodeState out.2

theorem encode_ofTransform {source : Record} {out : RawOutput} (bound : Bound source out) :
    encodeOutput (ofTransform out) = encodeModel source (observe out) := by
  rcases out with ⟨result, buffers, rest⟩
  cases result with
  | Err error => rfl
  | Ok value =>
    obtain ⟨world, index, tag, _⟩ := bound
    change encodeOrigin value.world value.index value.tag ++ _ =
      encodeOrigin source.world source.index source.tag ++ _
    rw [world, index, tag]
    rfl

/-- Complete actual-return evidence; packet equality alone does not assert execution. -/
def EncodedAt (world future : Slice Bool) (index : Index) (payload : dependent_payload.Payload)
    (ends atoms : Slice Usize) (bits : Slice Bool) (budget : Usize) (bufferCode outputCode : Packet) : Prop :=
  encodeBuffers (ends, atoms, bits) = bufferCode ∧
    ∃ out, run world future index payload ends atoms bits budget = .ok out ∧ encodeOutput out = outputCode

theorem encoded_of_return {world future : Slice Bool} {index : Index} {payload : dependent_payload.Payload}
    {ends atoms : Slice Usize} {bits : Slice Bool} {budget : Usize} {out : Output} {bufferCode code : Packet}
    (input : encodeBuffers (ends, atoms, bits) = bufferCode)
    (returned : run world future index payload ends atoms bits budget = .ok out)
    (encoded : encodeOutput out = code) : EncodedAt world future index payload ends atoms bits budget bufferCode code :=
  ⟨input, out, returned, encoded⟩

end SemanticBridge.PayloadTransform

/-- info: 'SemanticBridge.PayloadTransform.encode_ofTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.encode_ofTransform

/-- info: 'SemanticBridge.PayloadTransform.encoded_of_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.encoded_of_return

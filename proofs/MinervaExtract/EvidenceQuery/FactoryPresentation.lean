import EvidenceQuery.FactoryOutput
import MinervaOrder.OccurrencePresentation

namespace EvidenceQuery.Factory

open Aeneas Aeneas.Std Result evidence_query

def Payload : factory.Witness → Type
  | .Merged => Origin
  | .Left => Unit
  | .Empty => Empty

abbrev Answer (requests : Slice factory.Request) :=
  (position : Fin requests.val.length) × Payload requests.val[position.val].witness

def encodePayload (witness : factory.Witness) : Payload witness → factory.Evidence :=
  match witness with
  | .Merged => fun origin => .Merged origin
  | .Left => fun _ => .Left
  | .Empty => Empty.elim

def encode (requests : Slice factory.Request) (answer : Answer requests) : factory.Occurrence :=
  ⟨(tokenAt requests answer.1).position, encodePayload requests.val[answer.1.val].witness answer.2⟩

theorem encodePayload_injective (witness : factory.Witness) :
    Function.Injective (encodePayload witness) := by
  cases witness with
  | Merged => intro a b equal; exact factory.Evidence.Merged.inj equal
  | Left => intro a b _; cases a; cases b; rfl
  | Empty => intro a; exact Empty.elim a

theorem encode_injective (requests : Slice factory.Request) : Function.Injective (encode requests) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ equal
  have positions : i = j := Fin.ext (congrArg (fun entry => entry.producer.val) equal)
  subst j
  have payloads : a = b := encodePayload_injective _ (congrArg factory.Occurrence.evidence equal)
  subst b
  rfl

theorem select_sound (witness : factory.Witness) (seed : Seed) (evidence : factory.Evidence)
    (selected : select witness seed = some evidence) :
    ∃ payload : Payload witness, encodePayload witness payload = evidence := by
  cases witness <;> cases seed <;> simp [select] at selected <;>
    subst evidence <;> simp [Payload, encodePayload]

theorem select_covers (witness : factory.Witness) (payload : Payload witness) :
    ∃ seed, select witness seed = some (encodePayload witness payload) := by
  cases witness with
  | Merged => cases payload <;> first | exact ⟨.Left, rfl⟩ | exact ⟨.Right, rfl⟩
  | Left => exact ⟨.Left, rfl⟩
  | Empty => exact Empty.elim payload

theorem requestPrefix_sound (rows : Slice Predecessor) (requests : Slice factory.Request)
    (entry : factory.Occurrence) (member : entry ∈ requestPrefix rows requests requests.val.length) :
    ∃ answer : Answer requests, encode requests answer = entry := by
  obtain ⟨position, _, member⟩ := List.mem_flatMap.mp member
  obtain ⟨row, _, selected⟩ := List.mem_filterMap.mp member
  cases selection : select (tokenAt requests position).witness row.seed with
  | none => simp [selection] at selected
  | some evidence =>
    simp only [selection, Option.map_some, Option.some.injEq] at selected
    subst entry
    obtain ⟨payload, encoded⟩ := select_sound _ _ _ selection
    change encodePayload requests.val[position.val].witness payload = evidence at encoded
    exact ⟨⟨position, payload⟩, by simp only [encode, encoded]⟩

theorem requestPrefix_covers (rows : Slice Predecessor) (requests : Slice factory.Request)
    (covered : Covered rows.val false false) (answer : Answer requests) :
    encode requests answer ∈ requestPrefix rows requests requests.val.length := by
  obtain ⟨seed, selected⟩ := select_covers requests.val[answer.1.val].witness answer.2
  obtain ⟨row, _, seedEq⟩ := (presentation rows covered).cover seed
  apply List.mem_flatMap.mpr
  refine ⟨answer.1, ?_, ?_⟩
  · have whole : (List.finRange requests.val.length).take requests.val.length =
        List.finRange requests.val.length := List.take_of_length_le (by simp)
    simp only [whole]
    exact List.mem_finRange _
  · apply List.mem_filterMap.mpr
    refine ⟨row.val, by simpa using row.property, ?_⟩
    change row.val.seed = seed at seedEq
    simp only [tokenAt, seedEq, selected, Option.map_some, encode]

/-- The representation proof rules out mismatches; the evidence supplies the payload. -/
def decodePayload (witness : factory.Witness) (evidence : factory.Evidence)
    (represented : ∃ payload : Payload witness, encodePayload witness payload = evidence) : Payload witness :=
  match witness, evidence with
  | .Merged, .Merged origin => origin
  | .Left, .Left => ()
  | .Merged, .Left => False.elim (by obtain ⟨payload, equal⟩ := represented; cases equal)
  | .Left, .Merged _ => False.elim (by obtain ⟨payload, equal⟩ := represented; cases equal)
  | .Empty, _ => False.elim (by obtain ⟨payload, _⟩ := represented; exact Empty.elim payload)

theorem decodePayload_encode (witness : factory.Witness) (evidence : factory.Evidence)
    (represented : ∃ payload : Payload witness, encodePayload witness payload = evidence) :
    encodePayload witness (decodePayload witness evidence represented) = evidence := by
  cases witness <;> cases evidence <;> try rfl
  all_goals obtain ⟨payload, equal⟩ := represented
  · cases equal
  · cases equal
  · exact Empty.elim payload
  · exact Empty.elim payload

def decodeOccurrence (requests : Slice factory.Request) (entry : factory.Occurrence)
    (represented : ∃ answer : Answer requests, encode requests answer = entry) : Answer requests :=
  let position : Fin requests.val.length := ⟨entry.producer.val, by
    obtain ⟨answer, equal⟩ := represented
    have positions : answer.1.val = entry.producer.val :=
      congrArg (fun occurrence => occurrence.producer.val) equal
    exact positions ▸ answer.1.isLt⟩
  ⟨position, decodePayload requests.val[position.val].witness entry.evidence (by
    obtain ⟨⟨index, payload⟩, equal⟩ := represented
    have positions : index = position := Fin.ext (congrArg (fun occurrence => occurrence.producer.val) equal)
    exact positions ▸ (show ∃ value : Payload requests.val[index.val].witness,
      encodePayload requests.val[index.val].witness value = entry.evidence from
      ⟨payload, congrArg factory.Occurrence.evidence equal⟩))⟩

theorem decodeOccurrence_position (requests : Slice factory.Request) (entry : factory.Occurrence)
    (represented : ∃ answer : Answer requests, encode requests answer = entry) :
    (decodeOccurrence requests entry represented).1.val = entry.producer.val := rfl

theorem decodeOccurrence_encode (requests : Slice factory.Request) (entry : factory.Occurrence)
    (represented : ∃ answer : Answer requests, encode requests answer = entry) :
    encode requests (decodeOccurrence requests entry represented) = entry := by
  dsimp only [decodeOccurrence, encode]
  congr 1
  exact decodePayload_encode _ _ _

theorem encode_decodeOccurrence (requests : Slice factory.Request) (answer : Answer requests)
    (represented : ∃ other : Answer requests, encode requests other = encode requests answer) :
    decodeOccurrence requests (encode requests answer) represented = answer :=
  encode_injective requests (decodeOccurrence_encode requests (encode requests answer) represented)

/-- Admission and the complete source return suffice; no replacement execution state is supplied. -/
def scheduledPresentation (rows : Slice Predecessor) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩))
    (requests : Slice factory.Request) (output buffer : Slice factory.Occurrence)
    (budgets : Slice Std.Usize) (last : Option (core.result.Result factory.Report factory.Refusal))
    (used : Std.Usize)
    (returned : factory.controls.resume_many ⟨rows⟩ requests output budgets = ok ((last, some used), buffer)) :
    MinervaOrder.FinitePresentation {entry // entry ∈ buffer.val.take used.val} (Answer requests) where
  occurrences := (buffer.val.take used.val).attach
  decode entry := decodeOccurrence requests entry.val
    (requestPrefix_sound rows requests entry.val (by
      rw [← (resume_many_completed_output ⟨rows⟩ requests output buffer budgets last used returned).1]
      exact entry.property))
  cover answer := by
    have member : encode requests answer ∈ buffer.val.take used.val := by
      rw [(resume_many_completed_output ⟨rows⟩ requests output buffer budgets last used returned).1]
      exact requestPrefix_covers rows requests (admitted_of_returned rows rowBudget accepted).2 answer
    refine ⟨⟨encode requests answer, member⟩, List.mem_attach _ _, ?_⟩
    apply encode_injective requests
    exact decodeOccurrence_encode _ _ _

theorem scheduledPresentation_length (rows : Slice Predecessor) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩))
    (requests : Slice factory.Request) (output buffer : Slice factory.Occurrence)
    (budgets : Slice Std.Usize) (last : Option (core.result.Result factory.Report factory.Refusal))
    (used : Std.Usize)
    (returned : factory.controls.resume_many ⟨rows⟩ requests output budgets = ok ((last, some used), buffer)) :
    (scheduledPresentation rows rowBudget accepted requests output buffer budgets last used returned).occurrences.length =
      used.val := by
  obtain ⟨written, count, _, _⟩ := resume_many_completed_output ⟨rows⟩ requests output buffer budgets last used returned
  change (buffer.val.take used.val).attach.length = used.val
  rw [List.length_attach, written]
  exact count.symm

/-- Re-encoding the semantic answers recovers every actual occurrence in its original order. -/
theorem scheduledPresentation_trace (rows : Slice Predecessor) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩))
    (requests : Slice factory.Request) (output buffer : Slice factory.Occurrence)
    (budgets : Slice Std.Usize) (last : Option (core.result.Result factory.Report factory.Refusal))
    (used : Std.Usize)
    (returned : factory.controls.resume_many ⟨rows⟩ requests output budgets = ok ((last, some used), buffer)) :
    let result := scheduledPresentation rows rowBudget accepted requests output buffer budgets last used returned
    result.occurrences.map (fun code => encode requests (result.decode code)) = buffer.val.take used.val := by
  simp only [scheduledPresentation, decodeOccurrence_encode, List.attach_map_subtype_val]

end EvidenceQuery.Factory

/-- info: 'EvidenceQuery.Factory.Payload' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.Payload

/-- info: 'EvidenceQuery.Factory.Answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.Answer

/-- info: 'EvidenceQuery.Factory.encodePayload' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.encodePayload

/-- info: 'EvidenceQuery.Factory.encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.encode

/-- info: 'EvidenceQuery.Factory.encodePayload_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.encodePayload_injective

/-- info: 'EvidenceQuery.Factory.encode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.encode_injective

/-- info: 'EvidenceQuery.Factory.select_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.select_sound

/-- info: 'EvidenceQuery.Factory.select_covers' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.select_covers

/-- info: 'EvidenceQuery.Factory.requestPrefix_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.requestPrefix_sound

/-- info: 'EvidenceQuery.Factory.requestPrefix_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.requestPrefix_covers

/-- info: 'EvidenceQuery.Factory.decodePayload' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.decodePayload

/-- info: 'EvidenceQuery.Factory.decodePayload_encode' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.decodePayload_encode

/-- info: 'EvidenceQuery.Factory.decodeOccurrence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.decodeOccurrence

/-- info: 'EvidenceQuery.Factory.decodeOccurrence_position' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.decodeOccurrence_position

/-- info: 'EvidenceQuery.Factory.decodeOccurrence_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.decodeOccurrence_encode

/-- info: 'EvidenceQuery.Factory.encode_decodeOccurrence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.encode_decodeOccurrence

/-- info: 'EvidenceQuery.Factory.scheduledPresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.scheduledPresentation

/-- info: 'EvidenceQuery.Factory.scheduledPresentation_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.scheduledPresentation_length

/-- info: 'EvidenceQuery.Factory.scheduledPresentation_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.scheduledPresentation_trace

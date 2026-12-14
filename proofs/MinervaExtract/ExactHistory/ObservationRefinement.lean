import ExactHistory.ObservationState
import MinervaOrder.CommunicationLifetimes

/-! Raw endpoint activity agrees with the validated communication configuration. -/

namespace ExactHistory.Observation

open Aeneas Aeneas.Std Result exact_history physical observation
open MinervaOrder CommunicationHistory Configuration

abbrev PhysicalEndpoint (tables : Tables) :=
  Fin (Physical.space tables).outputs.val ⊕ Fin (Physical.space tables).inputs.val

def encodeEndpoint (tables : Tables) : PhysicalEndpoint tables → EndpointId
  | .inl output => .Output (Communication.index output)
  | .inr input => .Input (Communication.index input)

theorem endpoint_valid (tables : Tables) (endpoint : PhysicalEndpoint tables) :
    EndpointValid tables (encodeEndpoint tables endpoint) := by
  cases endpoint with
  | inl output => exact output.isLt
  | inr input => exact input.isLt

private theorem index_eq {n : Std.Usize} (id : Fin n.val) (raw : Std.Usize) :
    Communication.index id = raw ↔ id.val = raw.val := by
  constructor
  · intro h; simpa using congrArg UScalar.val h
  · intro h; exact UScalar.eq_of_val_eq (by simpa using h)

private theorem consumes_selected (tables : Tables) (selection : Selection)
    (valid : Physical.SelectionValid tables.outputs tables.inputs selection)
    (endpoint : PhysicalEndpoint tables) :
    consumes (encodeEndpoint tables endpoint) selection = true ↔
      match endpoint with
      | .inl output => (Physical.selected tables.outputs tables.inputs selection valid).map Prod.fst = some output
      | .inr input => (Physical.selected tables.outputs tables.inputs selection valid).map Prod.snd = some input := by
  cases endpoint <;> cases selection <;>
    simp only [encodeEndpoint, consumes, decide_eq_true_eq, Bool.false_eq_true,
      Physical.selected, Option.map_none, Option.map_some, reduceCtorEq, index_eq]
  all_goals
    constructor
    · intro equal
      exact congrArg some (Fin.ext equal.symm)
    · intro equal
      exact (congrArg Fin.val (Option.some.inj equal)).symm

theorem consumes_encoded (tables : Tables) (valid : Physical.Valid tables)
    (endpoint : PhysicalEndpoint tables) (event : Replay.Event tables) :
    consumes (encodeEndpoint tables endpoint) tables.events.val[event.val] = true ↔
      (Physical.configuration tables valid).ConsumesEndpoint event endpoint := by
  let C := Physical.configuration tables valid
  have raw : Physical.selected tables.outputs tables.inputs tables.events.val[event.val]
      (valid.2.2.1 _ (List.getElem_mem event.isLt)) = C.selected event := rfl
  have checked := consumes_selected tables tables.events.val[event.val]
    (valid.2.2.1 _ (List.getElem_mem event.isLt)) endpoint
  rw [raw] at checked
  convert checked using 1
  cases endpoint <;> rfl

theorem used_encoded (tables : Tables) (valid : Physical.Valid tables)
    (word : List (Replay.Event tables)) (endpoint : PhysicalEndpoint tables) :
    Used tables.events (Replay.encode tables word) (encodeEndpoint tables endpoint) ↔
      ∃ event ∈ word, (Physical.configuration tables valid).ConsumesEndpoint event endpoint := by
  simp only [Used, Replay.encode, List.mem_map, exists_exists_and_eq_and]
  constructor
  · rintro ⟨event, member, used⟩
    refine ⟨event, member, (consumes_encoded tables valid endpoint event).mp ?_⟩
    change consumes (encodeEndpoint tables endpoint)
      (tables.events.val[(Communication.index event).val]?.getD .Silent) = true at used
    rw [Communication.index_val, List.getElem?_eq_getElem event.isLt, Option.getD_some] at used
    exact used
  · rintro ⟨event, member, used⟩
    refine ⟨event, member, ?_⟩
    rw [Communication.index_val, List.getElem?_eq_getElem event.isLt, Option.getD_some]
    exact (consumes_encoded tables valid endpoint event).mpr used

theorem active_encoded (tables : Tables) (valid : Physical.Valid tables)
    (word : List (Replay.Event tables)) (endpoint : PhysicalEndpoint tables) :
    Active tables.events (Replay.encode tables word) (encodeEndpoint tables endpoint)
        (endpointRow tables _ (endpoint_valid tables endpoint)).birth ↔
      (Physical.configuration tables valid).activeEndpoint word.toFinset endpoint := by
  rw [Active, used_encoded tables valid, activeEndpoint_iff]
  have birth_valid : Physical.BirthValid tables.events.val.length
      (endpointRow tables _ (endpoint_valid tables endpoint)).birth := by
    cases endpoint with
    | inl output => exact valid.1 _ (List.getElem_mem output.isLt)
    | inr input => exact valid.2.1 _ (List.getElem_mem input.isLt)
  rw [Replay.born_encoded tables word _ birth_valid]
  have same_birth : Physical.birth tables.events.val.length
      (endpointRow tables _ (endpoint_valid tables endpoint)).birth birth_valid =
      (Physical.configuration tables valid).endpointBirth endpoint := by
    cases endpoint <;> rfl
  rw [same_birth]
  simp

theorem endpoint_semantic (observer : Observer) (valid : Physical.Valid observer.tables)
    (legal : Replay.Legal observer.tables observer.word.val) (end_ budget : Std.Usize)
    (bound : end_.val ≤ observer.word.val.length) (endpoint : PhysicalEndpoint observer.tables) :
    ∃ r, Observer.endpoint observer end_ (encodeEndpoint observer.tables endpoint) budget = ok r ∧
      EndpointChecked r ((Physical.configuration observer.tables valid).endpointSubject endpoint)
        ((Physical.configuration observer.tables valid).activeEndpoint
          ((Replay.decode observer.tables observer.word.val legal).take end_.val).toFinset endpoint)
        (1 + end_.val) budget.val := by
  have events_bound : ∀ event ∈ observer.word.val.take end_.val,
      event.val < observer.tables.events.val.length := by
    intro event member
    exact Replay.legal_bound observer.tables observer.word.val legal event
      (List.mem_of_mem_take member)
  obtain ⟨r, hr, hp⟩ := Observation.endpoint observer end_ budget _
    (endpoint_valid observer.tables endpoint) bound events_bound
  have encoded : Replay.encode observer.tables
      ((Replay.decode observer.tables observer.word.val legal).take end_.val) =
      observer.word.val.take end_.val := by
    rw [Replay.encode, List.map_take, ← Replay.encode, Replay.encode_decode]
  have active := active_encoded observer.tables valid
    ((Replay.decode observer.tables observer.word.val legal).take end_.val) endpoint
  rw [encoded] at active
  have subject : (endpointRow observer.tables _ (endpoint_valid observer.tables endpoint)).subject =
      (Physical.configuration observer.tables valid).endpointSubject endpoint := by
    cases endpoint <;> rfl
  refine ⟨r, hr, ?_⟩
  cases r with
  | Err error => exact hp
  | Ok pair =>
      rcases pair with ⟨state, remaining⟩
      exact ⟨hp.1.trans subject, hp.2.1.trans active, hp.2.2⟩

end ExactHistory.Observation


/-- info: 'ExactHistory.Observation.endpoint_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.endpoint_valid

/-- info: 'ExactHistory.Observation.consumes_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.consumes_encoded

/-- info: 'ExactHistory.Observation.used_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.used_encoded

/-- info: 'ExactHistory.Observation.active_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.active_encoded

/-- info: 'ExactHistory.Observation.endpoint_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.endpoint_semantic

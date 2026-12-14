import SemanticBridge.Contact

open Aeneas Aeneas.Std Result
open semantic_bridge

namespace SemanticBridge.Encoding

def encodeBits : List Bool → List Nat
  | [] => []
  | false :: rest => 0 :: encodeBits rest
  | true :: rest => 1 :: encodeBits rest

def decodeBits : Nat → List Nat → Option (List Bool)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, 0 :: rest => (false :: ·) <$> decodeBits fuel rest
  | fuel + 1, 1 :: rest => (true :: ·) <$> decodeBits fuel rest
  | _ + 1, _ :: _ => none

theorem bits_roundtrip (bits : List Bool) (fuel : Nat) (within : bits.length ≤ fuel) :
    decodeBits fuel (encodeBits bits) = some bits := by
  induction bits generalizing fuel with
  | nil => simp [encodeBits, decodeBits]
  | cons bit rest ih =>
      cases fuel with
      | zero => simp at within
      | succ fuel =>
          cases bit <;> simp [encodeBits, decodeBits, ih fuel (by simpa using within)]

theorem bits_decoded {fuel : Nat} {words : List Nat} {bits : List Bool}
    (read : decodeBits fuel words = some bits) :
    encodeBits bits = words ∧ bits.length ≤ fuel := by
  induction fuel generalizing words bits with
  | zero =>
      cases words <;> simp [decodeBits] at read
      subst bits
      simp [encodeBits]
  | succ fuel ih =>
      cases words with
      | nil => simp [decodeBits] at read; subst bits; simp [encodeBits]
      | cons word rest =>
          cases word with
          | zero =>
              simp [decodeBits] at read
              obtain ⟨tail, decoded, rfl⟩ := read
              obtain ⟨code, bound⟩ := ih decoded
              simp [encodeBits, code, bound]
          | succ word =>
              cases word with
              | zero =>
                  simp [decodeBits] at read
                  obtain ⟨tail, decoded, rfl⟩ := read
                  obtain ⟨code, bound⟩ := ih decoded
                  simp [encodeBits, code, bound]
              | succ _ => simp [decodeBits] at read

def stateAdmitted (state : State) : Prop := state.occupied.val.length ≤ 1024

def encodeState (state : State) : List Nat :=
  state.attempts.val :: encodeBits state.occupied.val

def decodeState : List Nat → Option State
  | [] => none
  | attempt :: words =>
      if counter : attempt < 256 then
        match decoded : decodeBits 1024 words with
        | none => none
        | some bits => some {
            occupied := ⟨bits, by have := (bits_decoded decoded).2; scalar_tac⟩
            attempts := U8.ofNatCore attempt counter }
      else none

theorem state_roundtrip (state : State) (within : stateAdmitted state) :
    decodeState (encodeState state) = some state := by
  have counter : state.attempts.val < 256 := state.attempts.hmax
  have bits := bits_roundtrip state.occupied.val 1024 within
  simp only [encodeState, decodeState, dif_pos counter]
  split
  next empty => simp [bits] at empty
  next values decoded =>
    have same : values = state.occupied.val := by simpa [bits] using decoded.symm
    subst values
    congr 1

theorem state_decoded {words : List Nat} {state : State}
    (read : decodeState words = some state) :
    encodeState state = words ∧ stateAdmitted state := by
  cases words with
  | nil => simp [decodeState] at read
  | cons attempt words =>
      simp only [decodeState] at read
      split at read
      next counter =>
        split at read
        next => simp at read
        next bits decoded =>
          cases read
          obtain ⟨code, bound⟩ := bits_decoded decoded
          simpa [encodeState, stateAdmitted] using And.intro (congrArg (attempt :: ·) code) bound
      next => simp at read

abbrev Computation := MinervaExtract.ResultModel.State.Computation Usize Full State

def outcomeAdmitted : Computation → Prop
  | .ok (.Ok index, state) => index.val < 1024 ∧ stateAdmitted state
  | .ok (.Err full, state) => full.capacity.val ≤ 1024 ∧ stateAdmitted state
  | .fail .panic => True
  | _ => False

def encodeOutcome : Computation → Option (List Nat)
  | .ok (.Ok index, state) => some (0 :: index.val :: encodeState state)
  | .ok (.Err full, state) => some (1 :: full.capacity.val :: full.attempt.val :: encodeState state)
  | .fail .panic => some [2]
  | _ => none

def decodeOutcome : List Nat → Option Computation
  | 0 :: index :: words =>
      if bound : index < 1024 then
        (fun state => ok (.Ok (Usize.ofNatCore index (by scalar_tac)), state)) <$> decodeState words
      else none
  | 1 :: capacity :: attempt :: words =>
      if bound : capacity ≤ 1024 ∧ attempt < 256 then
        (fun state => ok (.Err ⟨Usize.ofNatCore capacity (by scalar_tac),
          U8.ofNatCore attempt bound.2⟩, state)) <$> decodeState words
      else none
  | [2] => some (fail .panic)
  | _ => none

theorem outcome_roundtrip (outcome : Computation) (within : outcomeAdmitted outcome) :
    ∃ words, encodeOutcome outcome = some words ∧ decodeOutcome words = some outcome := by
  cases outcome with
  | ok pair =>
      rcases pair with ⟨result, state⟩
      cases result with
      | Ok index =>
          obtain ⟨bound, admitted⟩ := within
          refine ⟨_, rfl, ?_⟩
          simp only [decodeOutcome, dif_pos bound, state_roundtrip state admitted]
          rfl
      | Err full =>
          obtain ⟨bound, admitted⟩ := within
          have limits : full.capacity.val ≤ 1024 ∧ full.attempt.val < 256 := ⟨bound, full.attempt.hmax⟩
          refine ⟨_, rfl, ?_⟩
          simp only [decodeOutcome, dif_pos limits, state_roundtrip state admitted]
          rfl
  | fail error => cases error <;> simp_all [outcomeAdmitted, encodeOutcome, decodeOutcome]
  | div => cases within

theorem outcome_decoded {words : List Nat} {outcome : Computation}
    (read : decodeOutcome words = some outcome) :
    encodeOutcome outcome = some words ∧ outcomeAdmitted outcome := by
  fun_cases decodeOutcome words <;> simp_all [decodeOutcome]
  case case1 index words bound =>
    obtain ⟨state, decoded, rfl⟩ := read
    obtain ⟨code, admitted⟩ := state_decoded decoded
    simp [encodeOutcome, outcomeAdmitted, code, bound, admitted]
  case case3 capacity attempt words bounds =>
    obtain ⟨state, decoded, rfl⟩ := read
    obtain ⟨code, admitted⟩ := state_decoded decoded
    simp [encodeOutcome, outcomeAdmitted, code, bounds.1, admitted]
  case case5 =>
    subst outcome
    trivial

theorem state_encoding_injective {left right : State}
    (leftAdmitted : stateAdmitted left) (rightAdmitted : stateAdmitted right)
    (same : encodeState left = encodeState right) : left = right := by
  have decoded := congrArg decodeState same
  simpa [state_roundtrip left leftAdmitted, state_roundtrip right rightAdmitted] using decoded

theorem outcome_encoding_injective {left right : Computation}
    (leftAdmitted : outcomeAdmitted left) (rightAdmitted : outcomeAdmitted right)
    (same : encodeOutcome left = encodeOutcome right) : left = right := by
  obtain ⟨words, encoded, decoded⟩ := outcome_roundtrip left leftAdmitted
  obtain ⟨other, encodedOther, decodedOther⟩ := outcome_roundtrip right rightAdmitted
  have equalWords : words = other := Option.some.inj (encoded.symm.trans (same.trans encodedOther))
  exact Option.some.inj (decoded.symm.trans (equalWords ▸ decodedOther))

/-- Both decoders and the actual generated call share these word indices. -/
def CheckedCall (inputWords outputWords : List Nat) : Prop :=
  ∃ input, decodeState inputWords = some input ∧
    decodeOutcome outputWords = some (reserve_owned input)

theorem checkedCall_exact {inputWords outputWords : List Nat}
    (checked : CheckedCall inputWords outputWords) :
    ∃ input, encodeState input = inputWords ∧ stateAdmitted input ∧
      encodeOutcome (reserve_owned input) = some outputWords ∧
      outcomeAdmitted (reserve_owned input) := by
  obtain ⟨input, inputRead, outputRead⟩ := checked
  exact ⟨input, (state_decoded inputRead).1, (state_decoded inputRead).2,
    outcome_decoded outputRead⟩

theorem allocation_checked : CheckedCall [254, 1, 0, 1] [0, 1, 255, 1, 1, 1] := by
  refine ⟨initial, rfl, ?_⟩
  rw [allocated]
  rfl

theorem refusal_checked : CheckedCall [7, 1, 1] [1, 2, 8, 8, 1, 1] := by
  refine ⟨fullInput, rfl, ?_⟩
  rw [refused]
  rfl

theorem overflow_checked : CheckedCall [255, 1, 1, 1] [2] := by
  refine ⟨filled, rfl, ?_⟩
  rw [overflow]
  rfl

theorem empty_checked : CheckedCall [0] [1, 0, 1, 1] := by
  refine ⟨emptyInput, rfl, ?_⟩
  rw [empty_refused]
  rfl

end SemanticBridge.Encoding

/-- info: 'SemanticBridge.Encoding.bits_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Encoding.bits_roundtrip
/-- info: 'SemanticBridge.Encoding.bits_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Encoding.bits_decoded
/-- info: 'SemanticBridge.Encoding.state_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Encoding.state_roundtrip
/-- info: 'SemanticBridge.Encoding.state_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Encoding.state_decoded
/-- info: 'SemanticBridge.Encoding.outcome_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Encoding.outcome_roundtrip
/-- info: 'SemanticBridge.Encoding.outcome_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Encoding.outcome_decoded
/-- info: 'SemanticBridge.Encoding.state_encoding_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Encoding.state_encoding_injective
/-- info: 'SemanticBridge.Encoding.outcome_encoding_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Encoding.outcome_encoding_injective
/-- info: 'SemanticBridge.Encoding.checkedCall_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Encoding.checkedCall_exact

/-- info: 'SemanticBridge.Encoding.allocation_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Encoding.allocation_checked
/-- info: 'SemanticBridge.Encoding.refusal_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Encoding.refusal_checked
/-- info: 'SemanticBridge.Encoding.overflow_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Encoding.overflow_checked
/-- info: 'SemanticBridge.Encoding.empty_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Encoding.empty_checked

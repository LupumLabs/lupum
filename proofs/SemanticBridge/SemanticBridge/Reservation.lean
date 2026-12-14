import SemanticBridge.Encoding

open Aeneas Aeneas.Std Result ControlFlow
open semantic_bridge

namespace SemanticBridge.Reservation

inductive FirstFree : List Bool → Nat → List Bool → Prop
  | here {rest} : FirstFree (false :: rest) 0 (true :: rest)
  | skip {before after index} (first : FirstFree before index after) :
      FirstFree (true :: before) (index + 1) (true :: after)

inductive AllOccupied : List Bool → Prop
  | nil : AllOccupied []
  | cons {rest} (all : AllOccupied rest) : AllOccupied (true :: rest)

inductive Search (before : List Bool) where
  | found (index : Nat) (after : List Bool) (first : FirstFree before index after)
  | exhausted (all : AllOccupied before)

def search : (before : List Bool) → Search before
  | [] => .exhausted .nil
  | false :: rest => .found 0 (true :: rest) .here
  | true :: rest =>
      match search rest with
      | .found index after first => .found (index + 1) (true :: after) (.skip first)
      | .exhausted all => .exhausted (.cons all)

theorem FirstFree.bounds {before after : List Bool} {index : Nat}
    (first : FirstFree before index after) : index < before.length ∧ after.length = before.length := by
  induction first with
  | here => simp
  | skip _ ih => simp_all

theorem FirstFree.scan {before after : List Bool} {index : Nat}
    (first : FirstFree before index after) (v : alloc.vec.Vec Bool) (attempt : U8)
    (prior : List Bool) (start : Usize)
    (shape : v.val = prior ++ before) (position : start.val = prior.length) :
    ∃ (selected : Usize) (updated : alloc.vec.Vec Bool), selected.val = prior.length + index ∧
      updated.val = prior ++ after ∧ Scan v attempt start (.Ok selected, updated) := by
  induction first generalizing prior start with
  | here =>
      have inside : start.val < v.val.length := by simp [shape, position]
      have read : v.index_usize start = ok false := by
        simp [alloc.vec.Vec.index_usize, shape, position]
      have step : reserve_first_loop.body v attempt start =
          ok (.done (.Ok start, v.set start true)) := by
        simp [reserve_first_loop.body, inside, read, alloc.vec.Vec.index_mut_usize]
      refine ⟨start, v.set start true, by simp [position], ?_, .done step⟩
      simp [alloc.vec.Vec.set, shape, position]
  | @skip before after index first ih =>
      have inside : start.val < v.val.length := by simp [shape, position]
      have read : v.index_usize start = ok true := by
        simp [alloc.vec.Vec.index_usize, shape, position]
      have nextSpec := UScalar.add_spec (x := start) (y := 1#usize) (by scalar_tac)
      obtain ⟨next, increment, nextVal⟩ := WP.spec_imp_exists nextSpec
      have nextPosition : next.val = (prior ++ [true]).length := by simp at nextVal ⊢; omega
      have nextShape : v.val = (prior ++ [true]) ++ before := by simpa using shape
      obtain ⟨selected, updated, selectedVal, updatedVal, tail⟩ :=
        ih (prior ++ [true]) next nextShape nextPosition
      have step : reserve_first_loop.body v attempt start = ok (.cont next) := by
        simp [reserve_first_loop.body, inside, read, increment]
      refine ⟨selected, updated, ?_, ?_, .next step tail⟩
      · simp at selectedVal ⊢; omega
      · simpa using updatedVal

theorem AllOccupied.scan {before : List Bool} (all : AllOccupied before)
    (v : alloc.vec.Vec Bool) (attempt : U8) (prior : List Bool) (start : Usize)
    (shape : v.val = prior ++ before) (position : start.val = prior.length) :
    Scan v attempt start (.Err ⟨v.len, attempt⟩, v) := by
  induction all generalizing prior start with
  | nil =>
      apply Scan.done
      have ended : ¬ start.val < v.val.length := by simp_all
      simp [reserve_first_loop.body, ended]
  | @cons rest all ih =>
      have inside : start.val < v.val.length := by simp [shape, position]
      have read : v.index_usize start = ok true := by
        simp [alloc.vec.Vec.index_usize, shape, position]
      have nextSpec := UScalar.add_spec (x := start) (y := 1#usize) (by scalar_tac)
      obtain ⟨next, increment, nextVal⟩ := WP.spec_imp_exists nextSpec
      have nextPosition : next.val = (prior ++ [true]).length := by simp at nextVal ⊢; omega
      have nextShape : v.val = (prior ++ [true]) ++ rest := by simpa using shape
      apply Scan.next (next := next)
      · simp [reserve_first_loop.body, inside, read, increment]
      · exact ih (prior ++ [true]) next nextShape nextPosition

def Search.result {v : alloc.vec.Vec Bool} (attempt : U8) :
    Search v.val → core.result.Result Usize Full × alloc.vec.Vec Bool
  | .found index after first =>
      (.Ok (Usize.ofNatCore index (by have := first.bounds; scalar_tac)),
        ⟨after, by rw [first.bounds.2]; exact v.property⟩)
  | .exhausted _ => (.Err ⟨v.len, attempt⟩, v)

theorem Search.scan {v : alloc.vec.Vec Bool} (attempt : U8) (run : Search v.val) :
    Scan v attempt 0#usize (run.result attempt) := by
  cases run with
  | found index after first =>
      obtain ⟨selected, updated, selectedVal, updatedVal, scan⟩ :=
        first.scan v attempt [] 0#usize (by simp) (by simp)
      have same : (.Ok selected, updated) = Search.result attempt (.found index after first) := by
        apply Prod.ext
        · apply congrArg core.result.Result.Ok
          apply UScalar.val_eq_imp
          simpa [Search.result] using selectedVal
        · apply Subtype.ext
          simpa [Search.result] using updatedVal
      simpa [same] using scan
  | exhausted all =>
      exact all.scan v attempt [] 0#usize (by simp) (by simp)

theorem loop_result (v : alloc.vec.Vec Bool) (attempt : U8) :
    reserve_first_loop v attempt 0#usize = ok ((search v.val).result attempt) :=
  scan_exact ((search v.val).scan attempt)

theorem counter_success (attempt : U8) (bounded : attempt.val < 255) :
    U8.checked_add attempt 1#u8 = some (U8.ofNatCore (attempt.val + 1) (by scalar_tac)) := by
  have spec := U8.checked_add_bv_spec attempt 1#u8
  cases add : U8.checked_add attempt 1#u8 with
  | none => simp [add] at spec; scalar_tac
  | some next =>
      simp only [add] at spec
      congr 1
      apply UScalar.val_eq_imp
      simpa using spec.2.1

theorem counter_overflow (attempt : U8) (overflowed : ¬ attempt.val < 255) :
    U8.checked_add attempt 1#u8 = none := by
  have full : attempt = 255#u8 := UScalar.val_eq_imp _ _ (by have := attempt.hmax; scalar_tac)
  subst attempt
  rfl

def evaluate (input : State) : Encoding.Computation :=
  if bounded : input.attempts.val < 255 then
    let attempt := U8.ofNatCore (input.attempts.val + 1) (by scalar_tac)
    let (result, slots) := (search input.occupied.val).result attempt
    ok (result, ⟨slots, attempt⟩)
  else fail .panic

theorem reserve_owned_eq (input : State) : reserve_owned input = evaluate input := by
  unfold evaluate
  split
  next bounded =>
    simp only [reserve_owned, reserve_first, counter_success input.attempts bounded,
      lift, bind_tc_ok, loop_result]
    cases (search input.occupied.val).result
      (U8.ofNatCore (input.attempts.val + 1) (by scalar_tac))
    rfl
  next overflowed =>
    simp [reserve_owned, reserve_first, counter_overflow input.attempts overflowed, lift]

inductive Contract (input : State) : Encoding.Computation → Prop
  | allocation {selected : Usize} {updated : alloc.vec.Vec Bool} {attempt : U8}
      (first : FirstFree input.occupied.val selected.val updated.val)
      (counter : attempt.val = input.attempts.val + 1) :
      Contract input (ok (.Ok selected, ⟨updated, attempt⟩))
  | refusal {attempt : U8} (all : AllOccupied input.occupied.val)
      (counter : attempt.val = input.attempts.val + 1) :
      Contract input (ok (.Err ⟨input.occupied.len, attempt⟩, ⟨input.occupied, attempt⟩))
  | overflow (counter : input.attempts.val = 255) : Contract input (fail .panic)

theorem evaluate_contract (input : State) : Contract input (evaluate input) := by
  unfold evaluate
  split
  next bounded =>
    cases search input.occupied.val with
    | found index after first => exact .allocation first rfl
    | exhausted all => exact .refusal all rfl
  next overflowed =>
    exact .overflow (by have := input.attempts.hmax; scalar_tac)

theorem reserve_owned_contract (input : State) : Contract input (reserve_owned input) := by
  rw [reserve_owned_eq]
  exact evaluate_contract input

theorem Contract.admitted {input : State} {outcome : Encoding.Computation}
    (contract : Contract input outcome) (valid : Encoding.stateAdmitted input) :
    Encoding.outcomeAdmitted outcome := by
  cases contract with
  | allocation first counter =>
      obtain ⟨indexBound, lengthEq⟩ := first.bounds
      exact ⟨by dsimp [Encoding.stateAdmitted] at valid; omega,
        by simpa [Encoding.stateAdmitted, lengthEq] using valid⟩
  | refusal all counter => exact ⟨valid, valid⟩
  | overflow => trivial

theorem reserve_owned_encoded (input : State) (valid : Encoding.stateAdmitted input) :
    ∃ words, Encoding.encodeOutcome (reserve_owned input) = some words ∧
      Encoding.CheckedCall (Encoding.encodeState input) words := by
  obtain ⟨words, encoded, decoded⟩ :=
    Encoding.outcome_roundtrip _ ((reserve_owned_contract input).admitted valid)
  exact ⟨words, encoded, input, Encoding.state_roundtrip input valid, decoded⟩

def checkWords (inputWords outputWords : List Nat) : Bool :=
  match Encoding.decodeState inputWords with
  | none => false
  | some input => Encoding.encodeOutcome (evaluate input) == some outputWords

theorem checkWords_iff (inputWords outputWords : List Nat) :
    checkWords inputWords outputWords = true ↔ Encoding.CheckedCall inputWords outputWords := by
  unfold checkWords
  cases decoded : Encoding.decodeState inputWords with
  | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨input, read, _⟩
      simp [decoded] at read
  | some input =>
      simp only [beq_iff_eq]
      constructor
      · intro code
        have valid := (Encoding.state_decoded decoded).2
        obtain ⟨words, encoded, read⟩ :=
          Encoding.outcome_roundtrip _ ((evaluate_contract input).admitted valid)
        have same : words = outputWords := Option.some.inj (encoded.symm.trans code)
        refine ⟨input, decoded, ?_⟩
        simpa [same, reserve_owned_eq] using read
      · rintro ⟨other, readInput, readOutput⟩
        have same : other = input := Option.some.inj (readInput.symm.trans decoded)
        subst other
        simpa [reserve_owned_eq] using (Encoding.outcome_decoded readOutput).1

theorem checkWords_sound {inputWords outputWords : List Nat}
    (accepted : checkWords inputWords outputWords = true) :
    Encoding.CheckedCall inputWords outputWords := (checkWords_iff _ _).mp accepted

theorem checkWords_complete (input : State) (valid : Encoding.stateAdmitted input) :
    ∃ words, checkWords (Encoding.encodeState input) words = true := by
  obtain ⟨words, _, checked⟩ := reserve_owned_encoded input valid
  exact ⟨words, (checkWords_iff _ _).mpr checked⟩

end SemanticBridge.Reservation

/-- info: 'SemanticBridge.Reservation.FirstFree.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.FirstFree.bounds
/-- info: 'SemanticBridge.Reservation.FirstFree.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.FirstFree.scan
/-- info: 'SemanticBridge.Reservation.AllOccupied.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.AllOccupied.scan
/-- info: 'SemanticBridge.Reservation.Search.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.Search.scan
/-- info: 'SemanticBridge.Reservation.loop_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.loop_result
/-- info: 'SemanticBridge.Reservation.counter_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.counter_success
/-- info: 'SemanticBridge.Reservation.counter_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.counter_overflow
/-- info: 'SemanticBridge.Reservation.reserve_owned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.reserve_owned_eq
/-- info: 'SemanticBridge.Reservation.evaluate_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.evaluate_contract
/-- info: 'SemanticBridge.Reservation.reserve_owned_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.reserve_owned_contract
/-- info: 'SemanticBridge.Reservation.Contract.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.Contract.admitted
/-- info: 'SemanticBridge.Reservation.reserve_owned_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.reserve_owned_encoded
/-- info: 'SemanticBridge.Reservation.checkWords_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.checkWords_iff
/-- info: 'SemanticBridge.Reservation.checkWords_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.checkWords_sound
/-- info: 'SemanticBridge.Reservation.checkWords_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Reservation.checkWords_complete

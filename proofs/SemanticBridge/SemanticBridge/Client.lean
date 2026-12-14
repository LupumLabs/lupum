import SemanticBridge.Reservation

open Aeneas Aeneas.Std Result
open semantic_bridge

namespace SemanticBridge.Client

open MinervaExtract.ResultModel.State

def run (input : State) : Encoding.Computation :=
  chain (reserve_owned input) (fun _ state => reserve_owned state)

def evaluate (input : State) : Encoding.Computation :=
  chain (Reservation.evaluate input) (fun _ state => Reservation.evaluate state)

theorem run_eq (input : State) : run input = evaluate input := by
  simp only [run, evaluate, Reservation.reserve_owned_eq]

theorem chain_admitted {input : State} {outcome : Encoding.Computation}
    (contract : Reservation.Contract input outcome) (valid : Encoding.stateAdmitted input) :
    Encoding.outcomeAdmitted (chain outcome (fun _ state => reserve_owned state)) := by
  cases contract with
  | @allocation selected updated attempt first counter =>
      rw [chain_return]
      apply (Reservation.reserve_owned_contract _).admitted
      simpa [Encoding.stateAdmitted, first.bounds.2] using valid
  | refusal all counter =>
      rw [chain_refusal]
      exact ⟨valid, valid⟩
  | overflow counter => trivial

theorem run_admitted (input : State) (valid : Encoding.stateAdmitted input) :
    Encoding.outcomeAdmitted (run input) :=
  chain_admitted (Reservation.reserve_owned_contract input) valid

def CheckedCall (inputWords firstWords finalWords : List Nat) : Prop :=
  ∃ input, Encoding.decodeState inputWords = some input ∧
    Encoding.decodeOutcome firstWords = some (reserve_owned input) ∧
    Encoding.decodeOutcome finalWords = some (run input)

def checkWords (inputWords firstWords finalWords : List Nat) : Bool :=
  match Encoding.decodeState inputWords with
  | none => false
  | some input => Encoding.encodeOutcome (Reservation.evaluate input) == some firstWords &&
      Encoding.encodeOutcome (evaluate input) == some finalWords

theorem checkWords_iff (inputWords firstWords finalWords : List Nat) :
    checkWords inputWords firstWords finalWords = true ↔ CheckedCall inputWords firstWords finalWords := by
  unfold checkWords
  cases decoded : Encoding.decodeState inputWords with
  | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨input, read, _⟩
      simp [decoded] at read
  | some input =>
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨firstCode, code⟩
        have firstAccepted : Reservation.checkWords inputWords firstWords = true := by
          simp [Reservation.checkWords, decoded, firstCode]
        obtain ⟨other, readInput, readFirst⟩ := Reservation.checkWords_sound firstAccepted
        have sameInput : other = input := Option.some.inj (readInput.symm.trans decoded)
        subst other
        have valid := (Encoding.state_decoded decoded).2
        obtain ⟨words, encoded, read⟩ := Encoding.outcome_roundtrip _ (run_admitted input valid)
        have same : words = finalWords := Option.some.inj
          (encoded.symm.trans (by simpa [run_eq] using code))
        exact ⟨input, decoded, readFirst, by simpa [same] using read⟩
      · rintro ⟨other, readInput, readFirst, readOutput⟩
        have same : other = input := Option.some.inj (readInput.symm.trans decoded)
        subst other
        exact ⟨by simpa [Reservation.reserve_owned_eq] using (Encoding.outcome_decoded readFirst).1,
          by simpa [run_eq] using (Encoding.outcome_decoded readOutput).1⟩

theorem checkWords_sound {inputWords firstWords finalWords : List Nat}
    (accepted : checkWords inputWords firstWords finalWords = true) :
    CheckedCall inputWords firstWords finalWords := (checkWords_iff _ _ _).mp accepted

theorem checkWords_complete (input : State) (valid : Encoding.stateAdmitted input) :
    ∃ firstWords words, checkWords (Encoding.encodeState input) firstWords words = true := by
  obtain ⟨firstWords, _, readFirst⟩ := Encoding.outcome_roundtrip _
    ((Reservation.reserve_owned_contract input).admitted valid)
  obtain ⟨words, _, decoded⟩ := Encoding.outcome_roundtrip _ (run_admitted input valid)
  exact ⟨firstWords, words, (checkWords_iff _ _ _).mpr
    ⟨input, Encoding.state_roundtrip input valid, readFirst, decoded⟩⟩

end SemanticBridge.Client

/-- info: 'SemanticBridge.Client.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Client.run_eq
/-- info: 'SemanticBridge.Client.chain_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Client.chain_admitted
/-- info: 'SemanticBridge.Client.run_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Client.run_admitted
/-- info: 'SemanticBridge.Client.checkWords_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Client.checkWords_iff
/-- info: 'SemanticBridge.Client.checkWords_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Client.checkWords_sound
/-- info: 'SemanticBridge.Client.checkWords_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.Client.checkWords_complete

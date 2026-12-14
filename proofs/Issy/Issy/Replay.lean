import Issy.Subject

/-! Fixed arity-two evidence tables; transport parsing and Isabelle provenance are separate. -/

namespace Issy.Replay

open Aeneas Aeneas.Std Result vav_core Vav
open MinervaExtract.ResultModel

/-- Each input pair has one mandatory result, so coverage is structural. -/
structure Outcomes where
  ff : Bool
  ft : Bool
  tf : Bool
  tt : Bool
  deriving DecidableEq

def Outcomes.get (table : Outcomes) (first second : Bool) : Bool :=
  match first, second with
  | false, false => table.ff
  | false, true => table.ft
  | true, false => table.tf
  | true, true => table.tt

def expected : Outcomes := ⟨false, true, false, true⟩

theorem outcomes_exact (table : Outcomes) :
    table = expected ↔ ∀ first second, table.get first second = second := by
  constructor
  · rintro rfl first second
    cases first <;> cases second <;> rfl
  · intro complete
    have ff := complete false false
    have ft := complete false true
    have tf := complete true false
    have tt := complete true true
    cases table
    simp only [Outcomes.get] at ff ft tf tt
    cases ff; cases ft; cases tf; cases tt
    rfl

structure Certificate where
  arity : Usize
  bytes : Slice U8
  outcomes : Outcomes

inductive Error where
  | subject : check.EncodingError → Error
  | outcomes : Error

def validate (candidate : Certificate) : Dependent.Computation Unit Error :=
  Dependent.chain
    (Dependent.mapError Error.subject
      (check.validate Subject.lowered.body 2#usize candidate.arity candidate.bytes))
    (fun _ => if candidate.outcomes = expected then ok (.Ok ()) else ok (.Err .outcomes))

theorem validate_accepts (candidate : Certificate) :
    validate candidate = ok (.Ok ()) ↔
      check.validate Subject.lowered.body 2#usize candidate.arity candidate.bytes = ok (.Ok ()) ∧
      ∀ first second, candidate.outcomes.get first second = second := by
  unfold validate
  cases result : check.validate Subject.lowered.body 2#usize candidate.arity candidate.bytes with
  | ok inner =>
      cases inner with
      | Ok value =>
          cases value
          simp only [Dependent.mapError, Dependent.chain]
          split <;> simp_all [outcomes_exact]
      | Err error => simp [Dependent.mapError, Dependent.chain]
  | fail error => simp [Dependent.mapError, Dependent.chain]
  | div => simp [Dependent.mapError, Dependent.chain]

theorem validate_total (candidate : Certificate) :
    ∃ result, validate candidate = ok result := by
  obtain ⟨result, returned⟩ := Checker.validate_total
    Subject.lowered.body 2#usize candidate.arity candidate.bytes
  unfold validate
  rw [returned]
  cases result with
  | Ok value =>
      cases value
      simp only [Dependent.mapError, Dependent.chain]
      split <;> exact ⟨_, rfl⟩
  | Err error => exact ⟨_, rfl⟩

/-- The indexed lowering belongs to these actual checked bytes and declared arity. -/
structure Checked (candidate : Certificate) where
  lowering : CheckedLowering Subject.quotation.source.body ⟨2, by decide⟩
    Subject.lowered.body candidate.arity candidate.bytes
  complete : ∀ first second, candidate.outcomes.get first second = second

def ofAccepted (candidate : Certificate) (accepted : validate candidate = ok (.Ok ())) :
    Checked candidate :=
  let facts := (validate_accepts candidate).mp accepted
  ⟨CheckedLowering.ofResults _ _ _ _ _ (by change 1 < 2; decide)
    Subject.checked.lowered facts.1, facts.2⟩

def replay (candidate : Certificate) : Dependent.Computation (Checked candidate) Error :=
  Dependent.chain
    (Dependent.certifyType (fun _ : Unit => Checked candidate) (validate candidate)
      (fun value accepted => by cases value; exact ofAccepted candidate accepted))
    (fun result => ok (.Ok result.2))

theorem replay_erases (candidate : Certificate) :
    Dependent.chain (replay candidate) (fun _ => ok (.Ok ())) = validate candidate := by
  unfold replay
  rw [Dependent.chain_assoc]
  exact Dependent.certifyType_erases _ _ _

theorem replay_return (candidate : Certificate) (accepted : validate candidate = ok (.Ok ())) :
    replay candidate = ok (.Ok (ofAccepted candidate accepted)) := by
  unfold replay
  rw [Dependent.certifyType_of_return _ _ _ _ accepted]
  rfl

theorem replay_accepts (candidate : Certificate) :
    (∃ checked, replay candidate = ok (.Ok checked)) ↔ validate candidate = ok (.Ok ()) := by
  constructor
  · rintro ⟨checked, returned⟩
    have erased := replay_erases candidate
    simpa only [returned, Dependent.chain] using erased.symm
  · intro accepted
    exact ⟨_, replay_return candidate accepted⟩

theorem replay_refusal (candidate : Certificate) (error : Error)
    (refused : validate candidate = ok (.Err error)) :
    replay candidate = ok (.Err error) := by
  have erased := replay_erases candidate
  rw [refused] at erased
  cases returned : replay candidate with
  | ok inner => cases inner <;> simp_all [Dependent.chain]
  | fail | div => simp_all [Dependent.chain]

theorem replay_total (candidate : Certificate) :
    ∃ result, replay candidate = ok result := by
  obtain ⟨result, returned⟩ := validate_total candidate
  cases result with
  | Ok value =>
      cases value
      exact ⟨_, replay_return candidate returned⟩
  | Err error => exact ⟨_, replay_refusal candidate error returned⟩

theorem checked_execution (candidate : Certificate) (checked : Checked candidate)
    (first second : Bool) :
    Subject.run first second = ok (.Ok (candidate.outcomes.get first second)) := by
  rw [Subject.run_return, checked.complete]

theorem subject_refusal (candidate : Certificate) (error : check.EncodingError)
    (refused : check.validate Subject.lowered.body 2#usize candidate.arity candidate.bytes =
      ok (.Err error)) : validate candidate = ok (.Err (.subject error)) := by
  simp only [validate, refused, Dependent.mapError, Dependent.chain]

theorem outcomes_refusal (candidate : Certificate)
    (accepted : check.validate Subject.lowered.body 2#usize candidate.arity candidate.bytes =
      ok (.Ok ())) (wrong : candidate.outcomes ≠ expected) :
    validate candidate = ok (.Err .outcomes) := by
  simp only [validate, accepted, Dependent.mapError, Dependent.chain, if_neg wrong]

def canonical : Certificate := ⟨2#usize, alloc.vec.Vec.deref Subject.bytes, expected⟩

theorem canonical_accepted : validate canonical = ok (.Ok ()) :=
  (validate_accepts canonical).mpr ⟨Subject.encoding_accepted, (outcomes_exact expected).mp rfl⟩

theorem canonical_replayed : replay canonical = ok (.Ok (ofAccepted canonical canonical_accepted)) :=
  replay_return canonical canonical_accepted

theorem incorrect_case_refused :
    validate { canonical with outcomes := ⟨false, false, false, true⟩ } =
      ok (.Err .outcomes) :=
  outcomes_refusal _ Subject.encoding_accepted (by decide)

theorem wrong_arity_refused :
    validate { canonical with arity := 3#usize } =
      ok (.Err (.subject { kind := .Arity, offset := 0#usize })) :=
  subject_refusal _ _ (Checker.arity_refused _ _ _ _
    (by change 20 ≤ 262144; decide) (by decide))

def wrongSlot : Certificate :=
  ⟨2#usize, ⟨targetCanonicalBytes (.Parameter 0#usize), by change 13 ≤ Usize.max; scalar_tac⟩,
    expected⟩

private theorem token_width {bytes expected : List U8} {start finish : Nat}
    (spelling : Checker.Lexes bytes start expected finish) : start + expected.length ≤ finish := by
  obtain ⟨beginning, whitespace, _, atom⟩ := spelling
  have length := congrArg List.length atom.text
  have lower := whitespace.lower
  have positive := atom.positive
  have bounded := atom.bounded
  simp only [List.slice, List.length_take, List.length_drop] at length
  omega

theorem wrong_slot_rejected : validate wrongSlot ≠ ok (.Ok ()) := by
  intro accepted
  have checked := ((validate_accepts wrongSlot).mp accepted).1
  obtain ⟨finish, ⟨opened, named, indexed, opens, names, indices, closes⟩, _⟩ :=
    Checker.accepted_parameter_spells 1#usize 2#usize wrongSlot.arity wrongSlot.bytes checked
  obtain ⟨prefixed, zeroed, prefixProof, zero, suffix⟩ := indices
  obtain ⟨successorOpen, successorName, successorOpens, successorNames, prefixEnd⟩ := prefixProof
  change prefixed = successorName at prefixEnd
  subst prefixed
  obtain ⟨successorClose, successorCloses, suffixEnd⟩ := suffix
  change indexed = successorClose at suffixEnd
  subst indexed
  have openWidth := token_width opens
  have nameWidth := token_width names
  have successorOpenWidth := token_width successorOpens
  have successorNameWidth := token_width successorNames
  have zeroWidth := token_width zero
  have successorCloseWidth := token_width successorCloses
  have closeWidth := token_width closes
  have limit := closes.bounds.2
  change finish ≤ 13 at limit
  simp only [List.length_cons, List.length_nil] at *
  omega

theorem wrong_slot_not_replayed : ¬ ∃ checked, replay wrongSlot = ok (.Ok checked) := by
  rw [replay_accepts]
  exact wrong_slot_rejected

end Issy.Replay

/-- info: 'Issy.Replay.Outcomes' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Replay.Outcomes

/-- info: 'Issy.Replay.Outcomes.get' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Replay.Outcomes.get

/-- info: 'Issy.Replay.expected' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Replay.expected

/-- info: 'Issy.Replay.outcomes_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Replay.outcomes_exact

/-- info: 'Issy.Replay.Certificate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Replay.Certificate

/-- info: 'Issy.Replay.Error' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Replay.Error

/-- info: 'Issy.Replay.validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.validate

/-- info: 'Issy.Replay.validate_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.validate_accepts

/-- info: 'Issy.Replay.validate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.validate_total

/-- info: 'Issy.Replay.Checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.Checked

/-- info: 'Issy.Replay.ofAccepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.ofAccepted

/-- info: 'Issy.Replay.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.replay

/-- info: 'Issy.Replay.replay_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.replay_erases

/-- info: 'Issy.Replay.replay_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.replay_return

/-- info: 'Issy.Replay.replay_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.replay_accepts

/-- info: 'Issy.Replay.replay_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.replay_refusal

/-- info: 'Issy.Replay.replay_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.replay_total

/-- info: 'Issy.Replay.checked_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.checked_execution

/-- info: 'Issy.Replay.subject_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.subject_refusal

/-- info: 'Issy.Replay.outcomes_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.outcomes_refusal

/-- info: 'Issy.Replay.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.canonical

/-- info: 'Issy.Replay.canonical_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.canonical_accepted

/-- info: 'Issy.Replay.canonical_replayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.canonical_replayed

/-- info: 'Issy.Replay.incorrect_case_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.incorrect_case_refused

/-- info: 'Issy.Replay.wrong_arity_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.wrong_arity_refused

/-- info: 'Issy.Replay.wrongSlot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.wrongSlot

/-- info: 'Issy.Replay.wrong_slot_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.wrong_slot_rejected

/-- info: 'Issy.Replay.wrong_slot_not_replayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Replay.wrong_slot_not_replayed

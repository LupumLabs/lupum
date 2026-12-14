import Issy.Certificate.Decode
import Issy.Replay

/-! Proof status belongs to the candidate returned by the actual transport decoder. -/

namespace Issy.Certificate

open Aeneas Aeneas.Std Result issy_certificate
open MinervaExtract.ResultModel

def toReplay (candidate : certificate.Candidate) : Issy.Replay.Certificate :=
  ⟨candidate.arity, candidate.quotation,
    ⟨candidate.outcomes.ff, candidate.outcomes.ft, candidate.outcomes.tf, candidate.outcomes.tt⟩⟩

inductive Error where
  | transport : certificate.DecodeError → Error
  | replay : Issy.Replay.Error → Error

def validate (bytes : Slice U8) : Dependent.Computation certificate.Candidate Error :=
  Dependent.chain (Dependent.mapError Error.transport (certificate.decode bytes))
    (fun candidate => Dependent.chain
      (Dependent.mapError Error.replay (Issy.Replay.validate (toReplay candidate)))
      (fun _ => ok (.Ok candidate)))

theorem validate_accepts (bytes : Slice U8) (candidate : certificate.Candidate) :
    validate bytes = ok (.Ok candidate) ↔
      certificate.decode bytes = ok (.Ok candidate) ∧
      Issy.Replay.validate (toReplay candidate) = ok (.Ok ()) := by
  simp only [validate, Dependent.chain_success, Dependent.mapError_success]
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq]
  constructor
  · rintro ⟨_, decoded, ⟨⟩, checked, rfl⟩
    exact ⟨decoded, checked⟩
  · rintro ⟨decoded, checked⟩
    exact ⟨candidate, decoded, (), checked, rfl⟩

theorem validate_total (bytes : Slice U8) : ∃ result, validate bytes = ok result := by
  obtain ⟨result, returned⟩ := decode_total bytes
  unfold validate
  rw [returned]
  cases result with
  | Err error => exact ⟨_, rfl⟩
  | Ok candidate =>
      obtain ⟨result, replayed⟩ := Issy.Replay.validate_total (toReplay candidate)
      simp only [Dependent.mapError, Dependent.chain, replayed]
      cases result <;> exact ⟨_, rfl⟩

structure Checked (bytes : Slice U8) (candidate : certificate.Candidate) where
  decoded : certificate.decode bytes = ok (.Ok candidate)
  subject : Issy.Replay.Checked (toReplay candidate)

def ofAccepted (bytes : Slice U8) (candidate : certificate.Candidate)
    (accepted : validate bytes = ok (.Ok candidate)) : Checked bytes candidate :=
  let facts := (validate_accepts bytes candidate).mp accepted
  ⟨facts.1, Issy.Replay.ofAccepted _ facts.2⟩

def replay (bytes : Slice U8) : Dependent.Computation (Sigma (Checked bytes)) Error :=
  Dependent.certifyType (Checked bytes) (validate bytes) (ofAccepted bytes)

theorem replay_erases (bytes : Slice U8) :
    Dependent.chain (replay bytes) (fun checked => ok (.Ok checked.1)) = validate bytes :=
  Dependent.certifyType_erases _ _ _

theorem replay_return (bytes : Slice U8) (candidate : certificate.Candidate)
    (accepted : validate bytes = ok (.Ok candidate)) :
    replay bytes = ok (.Ok ⟨candidate, ofAccepted bytes candidate accepted⟩) :=
  Dependent.certifyType_of_return _ _ _ _ accepted

theorem replay_refusal (bytes : Slice U8) (error : Error)
    (refused : validate bytes = ok (.Err error)) : replay bytes = ok (.Err error) := by
  have erased := replay_erases bytes
  rw [refused] at erased
  cases returned : replay bytes with
  | ok inner => cases inner <;> simp_all [Dependent.chain]
  | fail | div => simp_all [Dependent.chain]

theorem replay_accepts (bytes : Slice U8) (candidate : certificate.Candidate) :
    (∃ checked : Checked bytes candidate, replay bytes = ok (.Ok ⟨candidate, checked⟩)) ↔
      validate bytes = ok (.Ok candidate) := by
  constructor
  · rintro ⟨checked, returned⟩
    have erased := replay_erases bytes
    simpa only [returned, Dependent.chain] using erased.symm
  · intro accepted
    exact ⟨_, replay_return bytes candidate accepted⟩

theorem transport_refusal (bytes : Slice U8) (error : certificate.DecodeError)
    (refused : certificate.decode bytes = ok (.Err error)) :
    replay bytes = ok (.Err (.transport error)) :=
  replay_refusal bytes _ (by simp only [validate, refused, Dependent.mapError, Dependent.chain])

theorem validate_transport_iff (bytes : Slice U8) (error : certificate.DecodeError) :
    validate bytes = ok (.Err (.transport error)) ↔
      refusal bytes = some (error.kind, error.offset.val) := by
  rw [← decode_refused_iff]
  constructor
  · intro validated
    obtain ⟨result, returned⟩ := decode_total bytes
    cases result with
    | Err actual =>
        simp only [validate, returned, Dependent.mapError, Dependent.chain,
          Result.ok.injEq, core.result.Result.Err.injEq, Error.transport.injEq] at validated
        simpa only [validated] using returned
    | Ok candidate =>
        obtain ⟨result, replayed⟩ := Issy.Replay.validate_total (toReplay candidate)
        cases result <;>
          simp [validate, returned, Dependent.mapError, Dependent.chain, replayed] at validated
  · intro returned
    simp only [validate, returned, Dependent.mapError, Dependent.chain]

theorem replay_transport_iff (bytes : Slice U8) (error : certificate.DecodeError) :
    replay bytes = ok (.Err (.transport error)) ↔
      refusal bytes = some (error.kind, error.offset.val) := by
  constructor
  · intro returned
    have erased := replay_erases bytes
    rw [returned] at erased
    exact (validate_transport_iff bytes error).mp erased.symm
  · intro refused
    exact transport_refusal bytes error ((decode_refused_iff bytes error).mpr refused)

theorem subject_refusal (bytes : Slice U8) (candidate : certificate.Candidate)
    (error : Issy.Replay.Error) (decoded : certificate.decode bytes = ok (.Ok candidate))
    (refused : Issy.Replay.validate (toReplay candidate) = ok (.Err error)) :
    replay bytes = ok (.Err (.replay error)) :=
  replay_refusal bytes _
    (by simp only [validate, decoded, Dependent.mapError, Dependent.chain, refused])

theorem replay_total (bytes : Slice U8) : ∃ result, replay bytes = ok result := by
  obtain ⟨result, returned⟩ := validate_total bytes
  cases result with
  | Ok candidate => exact ⟨_, replay_return bytes candidate returned⟩
  | Err error => exact ⟨_, replay_refusal bytes error returned⟩

theorem checked_framed (bytes : Slice U8) (candidate : certificate.Candidate)
    (checked : Checked bytes candidate) : Framed bytes candidate :=
  decode_framed bytes candidate checked.decoded

theorem checked_execution (bytes : Slice U8) (candidate : certificate.Candidate)
    (checked : Checked bytes candidate) (first second : Bool) :
    Issy.Subject.run first second = (do
      let value ← candidate_outcome candidate first second
      ok (.Ok value)) := by
  rw [Issy.Replay.checked_execution _ checked.subject]
  cases first <;> cases second <;>
    rfl

end Issy.Certificate

/-- info: 'Issy.Certificate.toReplay' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Certificate.toReplay
/-- info: 'Issy.Certificate.Error' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Certificate.Error
/-- info: 'Issy.Certificate.validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.validate
/-- info: 'Issy.Certificate.validate_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.validate_accepts
/-- info: 'Issy.Certificate.validate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.validate_total
/-- info: 'Issy.Certificate.Checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.Checked
/-- info: 'Issy.Certificate.ofAccepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.ofAccepted
/-- info: 'Issy.Certificate.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.replay
/-- info: 'Issy.Certificate.replay_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.replay_erases
/-- info: 'Issy.Certificate.replay_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.replay_return
/-- info: 'Issy.Certificate.replay_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.replay_refusal
/-- info: 'Issy.Certificate.replay_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.replay_accepts
/-- info: 'Issy.Certificate.transport_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.transport_refusal
/-- info: 'Issy.Certificate.subject_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.subject_refusal
/-- info: 'Issy.Certificate.replay_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.replay_total
/-- info: 'Issy.Certificate.checked_framed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.checked_framed
/-- info: 'Issy.Certificate.checked_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.checked_execution

/-- info: 'Issy.Certificate.validate_transport_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.validate_transport_iff

/-- info: 'Issy.Certificate.replay_transport_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Certificate.replay_transport_iff

import Issy.Isabelle.Artifact
import Issy.Certificate.Examples
import Issy.Emitted

/-! Local meaning of the exported bytes, independent of external provenance. -/

namespace Issy.Isabelle

open Aeneas Aeneas.Std Result issy_certificate

theorem packet_exact : Artifact.packet = Certificate.canonicalPacket := rfl

theorem accepted :
    Certificate.validate Artifact.packet = ok (.Ok Certificate.canonicalCandidate) := by
  rw [packet_exact]
  exact Certificate.canonical_accepted

def checked : Certificate.Checked Artifact.packet Certificate.canonicalCandidate :=
  Certificate.ofAccepted _ _ accepted

theorem replayed : Certificate.replay Artifact.packet =
    ok (.Ok ⟨Certificate.canonicalCandidate, checked⟩) :=
  Certificate.replay_return _ _ accepted

theorem framed : Certificate.Framed Artifact.packet Certificate.canonicalCandidate :=
  Certificate.checked_framed _ _ checked

theorem execution (first second : Bool) :
    Issy.Subject.run first second = (do
      let value ← candidate_outcome Certificate.canonicalCandidate first second
      ok (.Ok value)) :=
  Certificate.checked_execution _ _ checked first second

theorem emitted (first second : Bool) :
    issy_emitted.second first second =
      ok ((Certificate.toReplay Certificate.canonicalCandidate).outcomes.get first second) :=
  Issy.Emitted.checked_return _ checked.subject first second

end Issy.Isabelle

/-- info: 'Issy.Isabelle.Artifact.packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Isabelle.Artifact.packet
/-- info: 'Issy.Isabelle.packet_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Isabelle.packet_exact
/-- info: 'Issy.Isabelle.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Isabelle.accepted
/-- info: 'Issy.Isabelle.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Isabelle.checked
/-- info: 'Issy.Isabelle.replayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Isabelle.replayed
/-- info: 'Issy.Isabelle.framed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Isabelle.framed
/-- info: 'Issy.Isabelle.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Isabelle.execution
/-- info: 'Issy.Isabelle.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Isabelle.emitted

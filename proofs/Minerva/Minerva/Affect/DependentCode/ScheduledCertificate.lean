import Minerva.Affect.DependentCode.ScheduledCompiler
import Minerva.Affect.DependentCode.ScheduledReplay

/-! Total certificate synthesis for admitted whole-packet scheduled programs. -/

namespace Minerva.Affect.DependentCode.Scheduled

open Minerva.Affect.ScheduleBank

/-- Store the original expression and every captured child alongside their local banks. -/
def certificate {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier)
    (state : carrier) : Replay.Certificate family :=
  match formed with
  | .empty => .empty (compile (Formed.empty (origin := origin)) env state)
  | .emit (release := release) (expression := expression) value =>
      .emit release expression (compile (Formed.emit (release := release) value) env state)
  | .choice first second =>
      .choice (certificate first env state) (certificate second env state)
        (compile (.choice first second) env state)
  | .gate (release := release) child =>
      .gate release (certificate child env state) (compile (Formed.gate (release := release) child) env state)
  | .joinCaptured (children := children) childFormed =>
      .joinCaptured (children.attach.map fun child =>
        (child.val.1, certificate (childFormed child.val child.property) env state))
        (compile (.joinCaptured childFormed) env state)
termination_by sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have childBound := List.sizeOf_lt_of_mem child.property
      have pairBound : sizeOf child.val.2 < sizeOf child.val := by
        rcases child with ⟨⟨release, source⟩, member⟩
        simp
        omega
      omega

private def capturedCertificates {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (children : List (Nat × Code))
    (formed : ∀ child ∈ children, Formed ctx family origin child.2)
    (env : BareEnv ctx carrier) (state : carrier) : List (Nat × Replay.Certificate family) :=
  children.attach.map fun child => (child.val.1, certificate (formed child.val child.property) env state)

private theorem capturedCertificates_cons {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (release : Nat) (code : Code) (children : List (Nat × Code))
    (formed : ∀ child ∈ (release, code) :: children, Formed ctx family origin child.2)
    (env : BareEnv ctx carrier) (state : carrier) :
    capturedCertificates ((release, code) :: children) formed env state =
      (release, certificate (formed (release, code) (List.mem_cons_self ..)) env state) ::
      capturedCertificates children (fun child member => formed child (List.mem_cons_of_mem _ member)) env state := by
  simp [capturedCertificates, List.attach_cons, List.map_map]

private theorem replayChildren_certificates {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (children : List (Nat × Code))
    (formed : ∀ child ∈ children, Formed ctx family origin child.2)
    (env : BareEnv ctx carrier) (state : carrier)
    (correct : ∀ child (member : child ∈ children),
      Replay.replay (formed child member) env state (certificate (formed child member) env state) =
        some (compile (formed child member) env state)) :
    Replay.replayChildren children formed env state (capturedCertificates children formed env state) =
      some (compileCaptured children formed env state) := by
  induction children with
  | nil => simp [capturedCertificates, Replay.replayChildren]
  | cons entry children ih =>
      rcases entry with ⟨release, code⟩
      have headCorrect := correct (release, code) (List.mem_cons_self ..)
      have tailCorrect := ih
        (fun child member => formed child (List.mem_cons_of_mem _ member))
        (fun child member => correct child (List.mem_cons_of_mem _ member))
      rw [capturedCertificates_cons, compileCaptured_cons, Replay.replayChildren]
      simp [headCorrect, tailCorrect]

/-- Every admitted program has a certificate replaying its exact compiled bank. -/
theorem replay_certificate {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier) (state : carrier) :
    Replay.replay formed env state (certificate formed env state) = some (compile formed env state) := by
  induction formed with
  | empty => simp [certificate, Replay.replay]
  | emit value => simp [certificate, Replay.replay]
  | choice first second ihFirst ihSecond =>
      rw [certificate, Replay.replay]
      simp [ihFirst, ihSecond]
  | gate child ih =>
      rw [certificate, Replay.replay]
      simp [ih]
  | @joinCaptured children childFormed ih =>
      rw [certificate, Replay.replay]
      have correct := replayChildren_certificates children childFormed env state ih
      unfold capturedCertificates at correct
      rw [correct]
      simp

/-- Synthesis always passes the independent source-bound verifier. -/
theorem verify_certificate {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier) (state : carrier) :
    Replay.verify formed env state (compile formed env state) (certificate formed env state) = true :=
  Replay.verify_of_replay formed env state _ _ (replay_certificate formed env state)

/-- A proposed summary is admitted only by replay for this program and fixed capture. -/
structure Summary {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (program : Program ctx family origin) (env : BareEnv ctx carrier) (state : carrier) where
  bank : Bank (Packet family)
  certificate : Replay.Certificate family
  accepted : Replay.verify program.formed env state bank certificate = true

/-- Construct an accepted summary without introducing a caller-supplied coverage premise. -/
def Program.certified {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (program : Program ctx family origin) (env : BareEnv ctx carrier) (state : carrier) :
    Summary program env state :=
  ⟨compile program.formed env state, certificate program.formed env state,
    verify_certificate program.formed env state⟩

/-- The summary exposes the independent ordered answer at each endpoint. -/
theorem query_sound {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    {program : Program ctx family origin} {env : BareEnv ctx carrier} {state : carrier}
    (summary : Summary program env state) (endpoint : Nat) :
    Bank.query summary.bank endpoint = queryDen program.formed env state endpoint :=
  Replay.verify_sound program.formed env state summary.bank summary.certificate summary.accepted endpoint

end Minerva.Affect.DependentCode.Scheduled

/-! Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.Scheduled.certificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.certificate

/-- info: 'Minerva.Affect.DependentCode.Scheduled.replay_certificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.replay_certificate

/-- info: 'Minerva.Affect.DependentCode.Scheduled.verify_certificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.verify_certificate

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Summary

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Program.certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Program.certified

/-- info: 'Minerva.Affect.DependentCode.Scheduled.query_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.query_sound

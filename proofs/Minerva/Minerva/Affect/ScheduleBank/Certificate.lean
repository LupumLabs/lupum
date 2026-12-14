import Minerva.Affect.ScheduleBank.Compiler
import Minerva.Affect.ScheduleBank.Replay

/-! Finite source-bound certificates accepted by the independent replay checker. -/

namespace Minerva.Affect.ScheduleBank.Source

/-- Every node stores its actual source data, complete children and compiled bank. -/
def certificate : Source → Replay.Certificate
  | .empty => .empty (compile .empty)
  | .emit release value => .emit release value (compile (.emit release value))
  | .choice first second =>
      .choice (certificate first) (certificate second) (compile (.choice first second))
  | .gate release child => .gate release (certificate child) (compile (.gate release child))
  | .negate child => .negate (certificate child) (compile (.negate child))
  | .joinCaptured children =>
      .joinCaptured (children.attach.map fun child => (child.val.1, certificate child.val.2))
        (compile (.joinCaptured children))
termination_by source => sizeOf source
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

private theorem certificate_joinCaptured (children : List (Nat × Source)) :
    certificate (.joinCaptured children) =
      Replay.Certificate.joinCaptured
        (children.map fun child => (child.1, certificate child.2))
        (compile (.joinCaptured children)) := by
  rw [certificate]
  exact congrArg (fun captured => Replay.Certificate.joinCaptured captured
    (compile (.joinCaptured children)))
    (List.attach_map_val (l := children) (f := fun child => (child.1, certificate child.2)))

private theorem compile_joinCaptured (children : List (Nat × Source)) :
    compile (.joinCaptured children) =
      Bank.flatten (children.map fun child => (⟨child.1, compile child.2⟩ : Event (Bank Bool))) := by
  rw [compile]
  exact congrArg Bank.flatten (List.attach_map_val (l := children)
    (f := fun child => (⟨child.1, compile child.2⟩ : Event (Bank Bool))))

private theorem replayChildren_certificates (children : List (Nat × Source))
    (correct : ∀ child ∈ children,
      Replay.replay child.2 (certificate child.2) = some (compile child.2)) :
    Replay.replayChildren children (children.map fun child => (child.1, certificate child.2)) =
      some (children.map fun child => (⟨child.1, compile child.2⟩ : Event (Bank Bool))) := by
  induction children with
  | nil => simp only [List.map_nil]; rw [Replay.replayChildren]
  | cons entry children ih =>
    rcases entry with ⟨release, child⟩
    have headCorrect := correct (release, child) (List.mem_cons_self ..)
    have tailCorrect := ih (fun entry member =>
      correct entry (List.mem_cons_of_mem _ member))
    simp only [List.map_cons]
    rw [Replay.replayChildren]
    simp [headCorrect, tailCorrect]

/-- Replay returns the exact compiled bank, checking every prescribed child. -/
theorem replay_certificate (source : Source) :
    Replay.replay source (certificate source) = some (compile source) := by
  induction source using induction_all with
  | empty => simp [certificate, Replay.replay, compile]
  | emit release value => simp [certificate, Replay.replay, compile]
  | choice first second firstIH secondIH =>
    rw [certificate, Replay.replay]
    simp [firstIH, secondIH, compile]
  | gate release child ih =>
    rw [certificate, Replay.replay]
    simp [ih, compile]
  | negate child ih =>
    rw [certificate, Replay.replay]
    simp [ih, compile]
  | joinCaptured children ih =>
    rw [certificate_joinCaptured, Replay.replay]
    simp [replayChildren_certificates children ih, compile_joinCaptured]

/-- The independent verifier accepts the source-bound compiler certificate. -/
theorem verify_certificate (source : Source) :
    Replay.verify source (compile source) (certificate source) = true :=
  Replay.verify_of_replay source (compile source) (certificate source) (replay_certificate source)

end Minerva.Affect.ScheduleBank.Source

/-- info: 'Minerva.Affect.ScheduleBank.Source.certificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.certificate

/-- info: 'Minerva.Affect.ScheduleBank.Source.replay_certificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.replay_certificate

/-- info: 'Minerva.Affect.ScheduleBank.Source.verify_certificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.verify_certificate

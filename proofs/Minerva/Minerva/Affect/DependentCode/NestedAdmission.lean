import Minerva.Affect.DependentCode.NestedSource
import Minerva.Affect.DependentCode.ScheduledAdmission

/-! Recursive admission checks every lexical continuation, including those
behind empty or delayed producers. Diagnostics keep depth and source paths. -/

namespace Minerva.Affect.DependentCode.Nested.Admission

inductive Error where
  | context (cause : DependentCode.Admission.Error)
  | producer (depth : Nat) (cause : Scheduled.Admission.Error)

private def check {ctx : Context} (contextFormed : CtxOK ctx) :
    (code : Code) → Nat → Except Error (Formed ctx code)
  | .done, _ => .ok .done
  | .call family origin producer continuation, depth => do
      let checked ← match Scheduled.Admission.admit ctx family origin producer with
        | .error cause => .error (.producer depth cause)
        | .ok checked => .ok checked
      let body ← check (.append contextFormed checked.val.originTyping) continuation (depth + 1)
      let source : Scheduled.Formed ctx family origin producer := by
        rw [← checked.property]
        exact checked.val.formed
      .ok (.call checked.val.originTyping source body)

/-- Success retains the exact submitted tree and its complete initial prefix. -/
def admit (ctx : Context) (raw : Code) :
    Except Error {program : Program ctx // program.raw = raw} := do
  let contextFormed ← match DependentCode.Admission.checkContext ctx with
    | .error cause => .error (.context cause)
    | .ok contextFormed => .ok contextFormed
  let formed ← check contextFormed raw 0
  .ok ⟨⟨raw, contextFormed, formed⟩, rfl⟩

private theorem check_complete {ctx : Context} {code : Code} (formed : Formed ctx code) :
    ∀ (contextFormed : CtxOK ctx) (depth : Nat), ∃ checked, check contextFormed code depth = .ok checked := by
  induction formed with
  | done => intro contextFormed depth; exact ⟨_, rfl⟩
  | @call ctx family origin producer continuation originTyping source body ih =>
      intro contextFormed depth
      obtain ⟨checked, accepted⟩ := Scheduled.Admission.admit_complete
        (⟨producer, contextFormed, originTyping, source⟩ : Scheduled.Program ctx family origin)
      obtain ⟨tail, tailAccepted⟩ := ih (.append contextFormed checked.val.originTyping) (depth + 1)
      rw [check, accepted]
      simp only [Bind.bind, Except.bind, tailAccepted]
      exact ⟨_, rfl⟩

theorem admit_complete {ctx : Context} (program : Program ctx) :
    ∃ checked, admit ctx program.raw = .ok checked := by
  obtain ⟨contextFormed, prefixAccepted⟩ := DependentCode.Admission.checkContext_complete program.context
  obtain ⟨formed, formedAccepted⟩ := check_complete program.formed contextFormed 0
  simp only [admit, prefixAccepted, Bind.bind, Except.bind, formedAccepted]
  exact ⟨_, rfl⟩

theorem admit_refused_iff (ctx : Context) (raw : Code) :
    (∃ error, admit ctx raw = .error error) ↔
      ¬ Nonempty {program : Program ctx // program.raw = raw} := by
  constructor
  · rintro ⟨error, refused⟩ ⟨checked⟩
    rcases checked with ⟨program, same⟩
    cases same
    obtain ⟨accepted, acceptedEq⟩ := admit_complete program
    rw [refused] at acceptedEq
    cases acceptedEq
  · intro impossible
    cases result : admit ctx raw with
    | error error => exact ⟨error, rfl⟩
    | ok checked => exact False.elim (impossible ⟨checked⟩)

end Minerva.Affect.DependentCode.Nested.Admission

/-- info: 'Minerva.Affect.DependentCode.Nested.Admission.Error' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Admission.Error

/-- info: 'Minerva.Affect.DependentCode.Nested.Admission.admit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Admission.admit

/-- info: 'Minerva.Affect.DependentCode.Nested.Admission.admit_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Admission.admit_complete

/-- info: 'Minerva.Affect.DependentCode.Nested.Admission.admit_refused_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Admission.admit_refused_iff

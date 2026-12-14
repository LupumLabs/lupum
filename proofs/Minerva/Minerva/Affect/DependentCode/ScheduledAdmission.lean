import Minerva.Affect.DependentCode.AdmissionCompleteness
import Minerva.Affect.DependentCode.ScheduledSource

/-! Raw-source admission preserves exact syntax, prefix formation and dependent origins. -/

namespace Minerva.Affect.DependentCode.Scheduled.Admission

deriving instance DecidableEq for Expr, EqPlan
attribute [-instance] instDecidableEqExpr instDecidableEqEqPlan
attribute [local instance] instDecidableEqExpr instDecidableEqEqPlan

mutual
  private def sameCode (first second : Code) : Bool :=
    match first, second with
    | .empty, .empty => true
    | .emit release expression, .emit otherRelease otherExpression =>
        decide (release = otherRelease ∧ expression = otherExpression)
    | .choice left right, .choice otherLeft otherRight =>
        sameCode left otherLeft && sameCode right otherRight
    | .gate release child, .gate otherRelease otherChild =>
        decide (release = otherRelease) && sameCode child otherChild
    | .joinCaptured children, .joinCaptured otherChildren => sameChildren children otherChildren
    | _, _ => false
  termination_by sizeOf first

  private def sameChildren (first second : List (Nat × Code)) : Bool :=
    match first, second with
    | [], [] => true
    | (release, child) :: rest, (otherRelease, otherChild) :: otherRest =>
        decide (release = otherRelease) && sameCode child otherChild && sameChildren rest otherRest
    | _, _ => false
  termination_by sizeOf first
end

mutual
  private theorem sameCode_true_iff (first second : Code) : sameCode first second = true ↔ first = second := by
    cases first with
    | empty => cases second <;> simp [sameCode]
    | emit release expression => cases second <;> simp [sameCode]
    | choice left right =>
        cases second <;> simp only [sameCode, Bool.and_eq_true, reduceCtorEq, Code.choice.injEq]
        rename_i otherLeft otherRight
        exact and_congr (sameCode_true_iff left otherLeft) (sameCode_true_iff right otherRight)
    | gate release child =>
        cases second <;> simp only [sameCode, Bool.and_eq_true, decide_eq_true_eq,
          reduceCtorEq, Code.gate.injEq]
        rename_i otherRelease otherChild
        exact and_congr Iff.rfl (sameCode_true_iff child otherChild)
    | joinCaptured children =>
        cases second <;> simp only [sameCode, reduceCtorEq, Code.joinCaptured.injEq]
        rename_i otherChildren
        exact sameChildren_true_iff children otherChildren
  termination_by sizeOf first

  private theorem sameChildren_true_iff (first second : List (Nat × Code)) :
      sameChildren first second = true ↔ first = second := by
    cases first with
    | nil => cases second <;> simp [sameChildren]
    | cons head tail =>
        cases second with
        | nil => simp [sameChildren]
        | cons other rest =>
            rcases head with ⟨release, child⟩
            rcases other with ⟨otherRelease, otherChild⟩
            simp only [sameChildren, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, Prod.mk.injEq]
            rw [sameCode_true_iff child otherChild, sameChildren_true_iff tail rest]
  termination_by sizeOf first
end

private instance codeDecidableEq : DecidableEq Code := fun first second =>
  if same : sameCode first second = true then
    isTrue ((sameCode_true_iff first second).mp same)
  else isFalse (fun equal => same ((sameCode_true_iff first second).mpr equal))

/-- Captured child indices identify occurrences, including repeated source trees. -/
inductive Segment where
  | choiceLeft
  | choiceRight
  | gateChild
  | capturedChild (occurrence : Nat)
  deriving DecidableEq, Repr

inductive Error where
  | context (cause : DependentCode.Admission.Error)
  | origin (cause : DependentCode.Admission.Error)
  | source (path : List Segment) (cause : DependentCode.Admission.Error)

private def withSegment (segment : Segment) {α : Type} : Except Error α → Except Error α
  | .ok value => .ok value
  | .error (.source path cause) => .error (.source (segment :: path) cause)
  | .error error => .error error

mutual
  private def checkCode {ctx : Context} (formed : CtxOK ctx) (family : Family) (origin : Expr) :
      (code : Code) → Except Error (Formed ctx family origin code)
    | .empty => .ok .empty
    | .emit _ expression =>
        match DependentCode.Admission.checkHas formed expression (.value family origin) with
        | .error cause => .error (.source [] cause)
        | .ok typed => .ok (.emit typed)
    | .choice first second => do
        let left ← withSegment .choiceLeft (checkCode formed family origin first)
        let right ← withSegment .choiceRight (checkCode formed family origin second)
        .ok (.choice left right)
    | .gate _ child => do
        let typed ← withSegment .gateChild (checkCode formed family origin child)
        .ok (.gate typed)
    | .joinCaptured children => do
        let typed ← checkChildren formed family origin children 0
        .ok (.joinCaptured typed)
  termination_by code => sizeOf code

  private def checkChildren {ctx : Context} (formed : CtxOK ctx) (family : Family) (origin : Expr) :
      (children : List (Nat × Code)) → Nat →
        Except Error (∀ child ∈ children, Formed ctx family origin child.2)
    | [], _ => .ok (fun _ member => False.elim (List.not_mem_nil member))
    | head :: rest, occurrence => do
        let first ← withSegment (.capturedChild occurrence) (checkCode formed family origin head.2)
        let tail ← checkChildren formed family origin rest (occurrence + 1)
        .ok (fun child member =>
          if same : child = head then by
            cases same
            exact first
          else tail child (by
            rcases List.mem_cons.mp member with equal | retained
            · exact False.elim (same equal)
            · exact retained))
  termination_by children _ => sizeOf children
  decreasing_by
    all_goals simp_wf
    all_goals first
      | omega
      | have pairBound : sizeOf head.2 < sizeOf head := by
          cases head
          simp
          omega
        omega
end

/-- Even empty source requires the entire prefix context and declared origin read. -/
def admit (ctx : Context) (family : Family) (origin : Expr) (raw : Code) :
    Except Error {program : Program ctx family origin // program.raw = raw} := do
  let formedContext ← match DependentCode.Admission.checkContext ctx with
    | .error cause => .error (.context cause)
    | .ok formed => .ok formed
  let originTyping ← match DependentCode.Admission.checkHas formedContext origin (.read family.domain) with
    | .error cause => .error (.origin cause)
    | .ok typed => .ok typed
  let formed ← checkCode formedContext family origin raw
  .ok ⟨⟨raw, formedContext, originTyping, formed⟩, rfl⟩

private theorem checkChildren_complete {ctx : Context} (formedContext : CtxOK ctx)
    (family : Family) (origin : Expr) (children : List (Nat × Code))
    (formed : ∀ child ∈ children, Formed ctx family origin child.2)
    (correct : ∀ child (_ : child ∈ children),
      ∃ typed, checkCode formedContext family origin child.2 = .ok typed)
    (occurrence : Nat) :
    ∃ typed, checkChildren formedContext family origin children occurrence = .ok typed := by
  induction children generalizing occurrence with
  | nil => exact ⟨_, by rw [checkChildren]⟩
  | cons head rest ih =>
      obtain ⟨first, firstAccepted⟩ := correct head (List.mem_cons_self ..)
      obtain ⟨tail, tailAccepted⟩ := ih
        (fun child member => formed child (List.mem_cons_of_mem _ member))
        (fun child member => correct child (List.mem_cons_of_mem _ member)) (occurrence + 1)
      rw [checkChildren, firstAccepted, withSegment, tailAccepted]
      exact ⟨_, rfl⟩

private theorem checkCode_complete {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    (formedContext : CtxOK ctx) (formed : Formed ctx family origin code) :
    ∃ typed, checkCode formedContext family origin code = .ok typed := by
  induction formed with
  | empty => exact ⟨_, by rw [checkCode]⟩
  | emit value =>
      obtain ⟨typed, accepted⟩ := DependentCode.Admission.checkHas_complete formedContext value
      rw [checkCode, accepted]
      exact ⟨_, rfl⟩
  | choice first second ihFirst ihSecond =>
      obtain ⟨left, leftAccepted⟩ := ihFirst
      obtain ⟨right, rightAccepted⟩ := ihSecond
      rw [checkCode, leftAccepted, withSegment, rightAccepted, withSegment]
      exact ⟨_, rfl⟩
  | gate child ih =>
      obtain ⟨typed, accepted⟩ := ih
      rw [checkCode, accepted, withSegment]
      exact ⟨_, rfl⟩
  | joinCaptured children ih =>
      obtain ⟨typed, accepted⟩ := checkChildren_complete formedContext family origin _ children ih 0
      rw [checkCode, accepted]
      exact ⟨_, rfl⟩

/-- Every existing formed program is admitted, with its original raw source retained. -/
theorem admit_complete {ctx : Context} {family : Family} {origin : Expr}
    (program : Program ctx family origin) :
    ∃ checked, admit ctx family origin program.raw = .ok checked := by
  obtain ⟨formedContext, contextAccepted⟩ := DependentCode.Admission.checkContext_complete program.context
  obtain ⟨originTyping, originAccepted⟩ :=
    DependentCode.Admission.checkHas_complete formedContext program.originTyping
  obtain ⟨formed, sourceAccepted⟩ := checkCode_complete formedContext program.formed
  simp only [admit, contextAccepted, Bind.bind, Except.bind, originAccepted, sourceAccepted]
  exact ⟨_, rfl⟩

/-- Refusal concerns precisely the absence of a program with these supplied raw indices. -/
theorem admit_refused_iff (ctx : Context) (family : Family) (origin : Expr) (raw : Code) :
    (∃ error, admit ctx family origin raw = .error error) ↔
      ¬ Nonempty {program : Program ctx family origin // program.raw = raw} := by
  constructor
  · rintro ⟨error, refused⟩ ⟨checked⟩
    rcases checked with ⟨program, same⟩
    cases same
    obtain ⟨accepted, acceptedEq⟩ := admit_complete program
    rw [refused] at acceptedEq
    cases acceptedEq
  · intro impossible
    cases result : admit ctx family origin raw with
    | error error => exact ⟨error, rfl⟩
    | ok checked => exact False.elim (impossible ⟨checked⟩)

end Minerva.Affect.DependentCode.Scheduled.Admission

/-! Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Admission.instDecidableEqExpr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Admission.instDecidableEqExpr

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Admission.instDecidableEqEqPlan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Admission.instDecidableEqEqPlan

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Admission.Segment' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Admission.Segment

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Admission.instDecidableEqSegment' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Admission.instDecidableEqSegment

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Admission.instReprSegment' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Admission.instReprSegment

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Admission.Error' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Admission.Error

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Admission.admit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Admission.admit

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Admission.admit_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Admission.admit_complete

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Admission.admit_refused_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Admission.admit_refused_iff

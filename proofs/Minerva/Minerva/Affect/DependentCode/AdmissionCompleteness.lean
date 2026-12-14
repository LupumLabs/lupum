import Minerva.Affect.DependentCode.Admission

/-! Admission succeeds exactly when the original raw judgments are inhabited. -/

namespace Minerva.Affect.DependentCode.Admission

private def Computed (ctx : Context) (formed : CtxOK ctx) : Node → Statement → Prop
  | .operation expression, .has sort =>
      ∃ typing : Has ctx expression sort,
        inferOperation formed expression = .ok ⟨sort, typing⟩
  | .equality plan, .equal sort left right =>
      ∃ typing : EqDeriv ctx sort left right plan,
        inferEquality formed plan = .ok ⟨sort, left, right, typing⟩
  | _, _ => False

private theorem derivation_computed {ctx : Context} (formed : CtxOK ctx)
    {node : Node} {statement : Statement} (typing : Derivation ctx node statement) :
    Computed ctx formed node statement := by
  induction typing with
  | root => exact ⟨.root, rfl⟩
  | tri value => exact ⟨.tri value, rfl⟩
  | bit value => exact ⟨.bit value, rfl⟩
  | ordinalConst descriptor child bounded =>
    exact ⟨.ordinalConst descriptor child bounded, by simp [inferOperation, bounded]⟩
  | pair left right ihLeft ihRight =>
      rcases ihLeft with ⟨checkedLeft, leftEquation⟩
      rcases ihRight with ⟨checkedRight, rightEquation⟩
      refine ⟨.pair checkedLeft checkedRight, ?_⟩
      simp [Bind.bind, Except.bind, inferOperation, withSegment, leftEquation, rightEquation]
  | fst pair ih =>
      rcases ih with ⟨checkedPair, equation⟩
      refine ⟨.fst checkedPair, ?_⟩
      simp [Bind.bind, Except.bind, inferOperation, withSegment, equation]
  | snd pair ih =>
      rcases ih with ⟨checkedPair, equation⟩
      refine ⟨.snd checkedPair, ?_⟩
      simp [Bind.bind, Except.bind, inferOperation, withSegment, equation]
  | field lookup origin ih =>
      refine ⟨.field lookup (formed.originRead lookup), ?_⟩
      unfold inferOperation
      split
      · rename_i missing
        cases missing.symm.trans lookup
      · rename_i declaration actual
        have same := Option.some.inj (actual.symm.trans lookup)
        cases same
        rfl
  | pack origin value ihOrigin ihValue =>
      rcases ihOrigin with ⟨checkedOrigin, originEquation⟩
      rcases ihValue with ⟨checkedValue, valueEquation⟩
      refine ⟨.pack checkedOrigin checkedValue, ?_⟩
      simp [Bind.bind, Except.bind, inferOperation, withSegment, originEquation, valueEquation]
  | ordinalZero origin ih =>
      rcases ih with ⟨checkedOrigin, equation⟩
      refine ⟨.ordinalZero checkedOrigin, ?_⟩
      simp [Bind.bind, Except.bind, inferOperation, withSegment, equation]
  | ordinalLast origin ih =>
      rcases ih with ⟨checkedOrigin, equation⟩
      refine ⟨.ordinalLast checkedOrigin, ?_⟩
      simp [Bind.bind, Except.bind, inferOperation, withSegment, equation]
  | bitsFill origin bit ihOrigin ihBit =>
      rcases ihOrigin with ⟨checkedOrigin, originEquation⟩
      rcases ihBit with ⟨checkedBit, bitEquation⟩
      refine ⟨.bitsFill checkedOrigin checkedBit, ?_⟩
      simp [Bind.bind, Except.bind, inferOperation, withSegment, originEquation, bitEquation]
  | bitsPattern origin head rest ihOrigin ihHead ihRest =>
      rcases ihOrigin with ⟨checkedOrigin, originEquation⟩
      rcases ihHead with ⟨checkedHead, headEquation⟩
      rcases ihRest with ⟨checkedRest, restEquation⟩
      refine ⟨.bitsPattern checkedOrigin checkedHead checkedRest, ?_⟩
      simp [Bind.bind, Except.bind, inferOperation, withSegment, originEquation, headEquation, restEquation]
  | convert value plan ihValue ihPlan =>
      rcases ihValue with ⟨checkedValue, valueEquation⟩
      rcases ihPlan with ⟨checkedPlan, planEquation⟩
      refine ⟨.convert checkedValue checkedPlan, ?_⟩
      simp [Bind.bind, Except.bind, inferOperation, withSegment, valueEquation, planEquation]
  | refl endpoint ih =>
      rcases ih with ⟨checkedEndpoint, equation⟩
      refine ⟨.refl checkedEndpoint, ?_⟩
      simp [Bind.bind, Except.bind, inferEquality, withSegment, equation]
  | fstPair left right ihLeft ihRight =>
      rcases ihLeft with ⟨checkedLeft, leftEquation⟩
      rcases ihRight with ⟨checkedRight, rightEquation⟩
      refine ⟨.fstPair checkedLeft checkedRight, ?_⟩
      simp [Bind.bind, Except.bind, inferEquality, withSegment, leftEquation, rightEquation]
  | symm plan ih =>
      rcases ih with ⟨checkedPlan, equation⟩
      refine ⟨.symm checkedPlan, ?_⟩
      simp [Bind.bind, Except.bind, inferEquality, withSegment, equation]
  | trans first second ihFirst ihSecond =>
      rcases ihFirst with ⟨checkedFirst, firstEquation⟩
      rcases ihSecond with ⟨checkedSecond, secondEquation⟩
      refine ⟨.trans checkedFirst checkedSecond, ?_⟩
      simp [Bind.bind, Except.bind, inferEquality, withSegment, firstEquation, secondEquation]

/-- Inference returns the exact sort of every existing operation derivation. -/
theorem inferOperation_complete {ctx : Context} (formed : CtxOK ctx) {expression : Expr}
    {sort : JSort} (typing : Has ctx expression sort) :
    ∃ certificate : Has ctx expression sort,
      inferOperation formed expression = .ok ⟨sort, certificate⟩ :=
  derivation_computed formed typing

/-- Inference returns all three exact indices of every existing equality derivation. -/
theorem inferEquality_complete {ctx : Context} (formed : CtxOK ctx) {plan : EqPlan}
    {sort : ReadSort} {left right : Expr} (typing : EqDeriv ctx sort left right plan) :
    ∃ certificate : EqDeriv ctx sort left right plan,
      inferEquality formed plan = .ok ⟨sort, left, right, certificate⟩ :=
  derivation_computed formed typing

theorem checkHas_complete {ctx : Context} (formed : CtxOK ctx) {expression : Expr}
    {sort : JSort} (typing : Has ctx expression sort) :
    ∃ certificate, checkHas formed expression sort = .ok certificate := by
  rcases inferOperation_complete formed typing with ⟨certificate, equation⟩
  refine ⟨certificate, ?_⟩
  simp [Bind.bind, Except.bind, checkHas, equation]

theorem checkEq_complete {ctx : Context} (formed : CtxOK ctx) {plan : EqPlan}
    {sort : ReadSort} {left right : Expr} (typing : EqDeriv ctx sort left right plan) :
    ∃ certificate, checkEq formed plan sort left right = .ok certificate := by
  rcases inferEquality_complete formed typing with ⟨certificate, equation⟩
  refine ⟨certificate, ?_⟩
  simp [Bind.bind, Except.bind, checkEq, equation]

private theorem exists_ok_iff_isOk {α : Type} (result : Except Error α) :
    (∃ certificate, result = .ok certificate) ↔ result.isOk = true := by
  cases result <;> simp [Except.isOk, Except.toBool]

private theorem checkContext_isOk (ctx : Context) :
    (checkContext ctx).isOk = (checkReverse ctx.reverse).isOk := by
  unfold checkContext
  cases checkReverse ctx.reverse <;> rfl

/-- All declaration origins are checked in their own prefixes, including unused fields. -/
theorem checkContext_complete {ctx : Context} (formed : CtxOK ctx) :
    ∃ certificate, checkContext ctx = .ok certificate := by
  apply (exists_ok_iff_isOk (checkContext ctx)).2
  rw [checkContext_isOk]
  induction formed with
  | nil => rfl
  | @append priorCtx family origin prior originTyping ih =>
      cases equation : checkReverse priorCtx.reverse with
      | error error => simp [equation, Except.isOk, Except.toBool] at ih
      | ok checkedPrior =>
          have typedOrigin : Has priorCtx.reverse.reverse origin (.read family.domain) := by
            simpa only [List.reverse_reverse] using originTyping
          rcases checkHas_complete checkedPrior typedOrigin with ⟨checkedOrigin, originEquation⟩
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
          simp [Bind.bind, Except.bind, checkReverse, equation, withSegment, originEquation,
            Except.isOk, Except.toBool]

/-- Success means the computed result contains a certificate at its original indices. -/
def Successful {α : Type} (result : Except Error α) : Prop :=
  ∃ certificate, result = .ok certificate

def Refused {α : Type} (result : Except Error α) : Prop :=
  ∃ error, result = .error error

theorem inferOperation_success_iff {ctx : Context} (formed : CtxOK ctx) (expression : Expr) :
    Successful (inferOperation formed expression) ↔ Nonempty (InferredOperation ctx expression) := by
  constructor
  · rintro ⟨certificate, _⟩
    exact ⟨certificate⟩
  · rintro ⟨⟨sort, typing⟩⟩
    rcases inferOperation_complete formed typing with ⟨certificate, equation⟩
    exact ⟨⟨sort, certificate⟩, equation⟩

theorem inferEquality_success_iff {ctx : Context} (formed : CtxOK ctx) (plan : EqPlan) :
    Successful (inferEquality formed plan) ↔ Nonempty (InferredEquality ctx plan) := by
  constructor
  · rintro ⟨certificate, _⟩
    exact ⟨certificate⟩
  · rintro ⟨⟨sort, left, right, typing⟩⟩
    rcases inferEquality_complete formed typing with ⟨certificate, equation⟩
    exact ⟨⟨sort, left, right, certificate⟩, equation⟩

theorem checkHas_success_iff {ctx : Context} (formed : CtxOK ctx) (expression : Expr) (sort : JSort) :
    Successful (checkHas formed expression sort) ↔ Nonempty (Has ctx expression sort) := by
  constructor
  · rintro ⟨certificate, _⟩
    exact ⟨certificate⟩
  · rintro ⟨typing⟩
    exact checkHas_complete formed typing

theorem checkEq_success_iff {ctx : Context} (formed : CtxOK ctx) (plan : EqPlan) (sort : ReadSort)
    (left right : Expr) :
    Successful (checkEq formed plan sort left right) ↔ Nonempty (EqDeriv ctx sort left right plan) := by
  constructor
  · rintro ⟨certificate, _⟩
    exact ⟨certificate⟩
  · rintro ⟨typing⟩
    exact checkEq_complete formed typing

theorem checkContext_success_iff (ctx : Context) :
    Successful (checkContext ctx) ↔ Nonempty (CtxOK ctx) := by
  constructor
  · rintro ⟨certificate, _⟩
    exact ⟨certificate⟩
  · rintro ⟨formed⟩
    exact checkContext_complete formed

private theorem refused_iff_not_successful {α : Type} (result : Except Error α) :
    Refused result ↔ ¬ Successful result := by
  cases result <;> simp [Refused, Successful]

theorem inferOperation_refusal_iff {ctx : Context} (formed : CtxOK ctx) (expression : Expr) :
    Refused (inferOperation formed expression) ↔ ¬ Nonempty (InferredOperation ctx expression) := by
  rw [refused_iff_not_successful, inferOperation_success_iff]

theorem inferEquality_refusal_iff {ctx : Context} (formed : CtxOK ctx) (plan : EqPlan) :
    Refused (inferEquality formed plan) ↔ ¬ Nonempty (InferredEquality ctx plan) := by
  rw [refused_iff_not_successful, inferEquality_success_iff]

theorem checkHas_refusal_iff {ctx : Context} (formed : CtxOK ctx) (expression : Expr) (sort : JSort) :
    Refused (checkHas formed expression sort) ↔ ¬ Nonempty (Has ctx expression sort) := by
  rw [refused_iff_not_successful, checkHas_success_iff]

theorem checkEq_refusal_iff {ctx : Context} (formed : CtxOK ctx) (plan : EqPlan) (sort : ReadSort)
    (left right : Expr) :
    Refused (checkEq formed plan sort left right) ↔ ¬ Nonempty (EqDeriv ctx sort left right plan) := by
  rw [refused_iff_not_successful, checkEq_success_iff]

theorem checkContext_refusal_iff (ctx : Context) :
    Refused (checkContext ctx) ↔ ¬ Nonempty (CtxOK ctx) := by
  rw [refused_iff_not_successful, checkContext_success_iff]

end Minerva.Affect.DependentCode.Admission

/-! Exact public declaration and instance axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.Admission.inferOperation_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.inferOperation_complete

/-- info: 'Minerva.Affect.DependentCode.Admission.inferEquality_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.inferEquality_complete

/-- info: 'Minerva.Affect.DependentCode.Admission.checkHas_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.checkHas_complete

/-- info: 'Minerva.Affect.DependentCode.Admission.checkEq_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.checkEq_complete

/-- info: 'Minerva.Affect.DependentCode.Admission.checkContext_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.checkContext_complete

/-- info: 'Minerva.Affect.DependentCode.Admission.Successful' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.Successful

/-- info: 'Minerva.Affect.DependentCode.Admission.Refused' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.Refused

/-- info: 'Minerva.Affect.DependentCode.Admission.inferOperation_success_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.inferOperation_success_iff

/-- info: 'Minerva.Affect.DependentCode.Admission.inferEquality_success_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.inferEquality_success_iff

/-- info: 'Minerva.Affect.DependentCode.Admission.checkHas_success_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.checkHas_success_iff

/-- info: 'Minerva.Affect.DependentCode.Admission.checkEq_success_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.checkEq_success_iff

/-- info: 'Minerva.Affect.DependentCode.Admission.checkContext_success_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.checkContext_success_iff

/-- info: 'Minerva.Affect.DependentCode.Admission.inferOperation_refusal_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.inferOperation_refusal_iff

/-- info: 'Minerva.Affect.DependentCode.Admission.inferEquality_refusal_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.inferEquality_refusal_iff

/-- info: 'Minerva.Affect.DependentCode.Admission.checkHas_refusal_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.checkHas_refusal_iff

/-- info: 'Minerva.Affect.DependentCode.Admission.checkEq_refusal_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.checkEq_refusal_iff

/-- info: 'Minerva.Affect.DependentCode.Admission.checkContext_refusal_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.checkContext_refusal_iff

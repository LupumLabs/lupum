import Minerva.Affect.DependentCode.Formation

/-! Total admission for the existing raw fixed signature and prefix contexts. -/

namespace Minerva.Affect.DependentCode.Admission

deriving instance DecidableEq for Expr, EqPlan, JSort
deriving instance Repr for Expr, EqPlan, JSort

attribute [-instance] instDecidableEqExpr instDecidableEqEqPlan instDecidableEqJSort
attribute [-instance] instReprExpr instReprEqPlan instReprJSort
attribute [local instance] instDecidableEqExpr instDecidableEqEqPlan instDecidableEqJSort
attribute [local instance] instReprExpr instReprEqPlan instReprJSort

/-- A path addresses a child in the supplied raw syntax or a declaration origin. -/
inductive Segment where
  | pairLeft
  | pairRight
  | fstOperand
  | sndOperand
  | packOrigin
  | packValue
  | ordinalZeroOrigin
  | ordinalLastOrigin
  | bitsFillOrigin
  | bitsFillBit
  | bitsPatternOrigin
  | bitsPatternHead
  | bitsPatternRest
  | convertValue
  | convertPlan
  | reflEndpoint
  | fstPairLeft
  | fstPairRight
  | symmPlan
  | transFirst
  | transSecond
  | contextOrigin (level : Nat)
  deriving DecidableEq, Repr

/-- Mismatches compare complete raw annotations, without interpretation. -/
inductive Reason where
  | missingField (level width : Nat)
  | ordinalChildOutOfBounds (descriptor : Tri) (child : Nat)
  | hasMismatch (expected found : JSort)
  | equalitySortMismatch (expected found : ReadSort)
  | leftEndpointMismatch (expected found : Expr)
  | rightEndpointMismatch (expected found : Expr)
  deriving DecidableEq, Repr

structure Error where
  path : List Segment
  reason : Reason
  deriving DecidableEq, Repr

def Error.prepend (segment : Segment) (error : Error) : Error :=
  { error with path := segment :: error.path }

/-- Propagated paths run from the outermost node to the failing child. -/
def withSegment (segment : Segment) {α : Type} : Except Error α → Except Error α
  | .ok value => .ok value
  | .error error => .error (error.prepend segment)

abbrev InferredOperation (ctx : Context) (expression : Expr) :=
  Σ sort : JSort, Has ctx expression sort

abbrev InferredEquality (ctx : Context) (plan : EqPlan) :=
  Σ sort : ReadSort, Σ left : Expr, Σ right : Expr, EqDeriv ctx sort left right plan

private abbrev expectHas {ctx : Context} {expression : Expr} (expected : JSort)
    (inferred : InferredOperation ctx expression) : Except Error (Has ctx expression expected) :=
  if same : inferred.1 = expected then
    .ok (same ▸ inferred.2)
  else
    .error ⟨[], .hasMismatch expected inferred.1⟩

private abbrev expectEqualitySort {ctx : Context} {plan : EqPlan} (expected : ReadSort)
    (inferred : InferredEquality ctx plan) :
    Except Error (Σ left : Expr, Σ right : Expr, EqDeriv ctx expected left right plan) :=
  if same : inferred.1 = expected then
    .ok (same ▸ inferred.2)
  else
    .error ⟨[], .equalitySortMismatch expected inferred.1⟩

private abbrev expectEqualityLeft {ctx : Context} {plan : EqPlan} {sort : ReadSort}
    (expected : Expr) (inferred : Σ left : Expr, Σ right : Expr, EqDeriv ctx sort left right plan) :
    Except Error (Σ right : Expr, EqDeriv ctx sort expected right plan) :=
  if same : inferred.1 = expected then
    .ok (same ▸ inferred.2)
  else
    .error ⟨[], .leftEndpointMismatch expected inferred.1⟩

private abbrev expectEqualityRight {ctx : Context} {plan : EqPlan} {sort : ReadSort}
    (expected : Expr) (inferred : Σ left : Expr, Σ right : Expr, EqDeriv ctx sort left right plan) :
    Except Error (Σ left : Expr, EqDeriv ctx sort left expected plan) :=
  if same : inferred.2.1 = expected then
    .ok ⟨inferred.1, same ▸ inferred.2.2⟩
  else
    .error ⟨[], .rightEndpointMismatch expected inferred.2.1⟩

private abbrev expectEquality {ctx : Context} {plan : EqPlan} (sort : ReadSort)
    (left right : Expr) (inferred : InferredEquality ctx plan) :
    Except Error (EqDeriv ctx sort left right plan) := do
  let sorted ← expectEqualitySort sort inferred
  let leftChecked ← expectEqualityLeft left sorted
  if same : leftChecked.1 = right then
    .ok (same ▸ leftChecked.2)
  else
    .error ⟨[], .rightEndpointMismatch right leftChecked.1⟩

@[simp] private theorem expectHas_same {ctx : Context} {expression : Expr} (sort : JSort)
    (typing : Has ctx expression sort) : expectHas sort ⟨sort, typing⟩ = .ok typing := by
  simp [expectHas]

@[simp] private theorem expectEqualitySort_same {ctx : Context} {plan : EqPlan}
    (sort : ReadSort) (left right : Expr) (typing : EqDeriv ctx sort left right plan) :
    expectEqualitySort sort ⟨sort, left, right, typing⟩ = .ok ⟨left, right, typing⟩ := by
  simp [expectEqualitySort]

@[simp] private theorem expectEqualityLeft_same {ctx : Context} {plan : EqPlan}
    (sort : ReadSort) (left right : Expr) (typing : EqDeriv ctx sort left right plan) :
    expectEqualityLeft left ⟨left, right, typing⟩ = .ok ⟨right, typing⟩ := by
  simp [expectEqualityLeft]

@[simp] private theorem expectEqualityRight_same {ctx : Context} {plan : EqPlan}
    (sort : ReadSort) (left right : Expr) (typing : EqDeriv ctx sort left right plan) :
    expectEqualityRight right ⟨left, right, typing⟩ = .ok ⟨left, typing⟩ := by
  simp [expectEqualityRight]

@[simp] private theorem expectEquality_same {ctx : Context} {plan : EqPlan}
    (sort : ReadSort) (left right : Expr) (typing : EqDeriv ctx sort left right plan) :
    expectEquality sort left right ⟨sort, left, right, typing⟩ = .ok typing := by
  simp [expectEquality, Bind.bind, Except.bind]

mutual
  /-- Infer a raw operation. Field origins come only from the formed context. -/
  def inferOperation {ctx : Context} (formed : CtxOK ctx) :
      (expression : Expr) → Except Error (InferredOperation ctx expression)
    | .root => .ok ⟨.read .tri, .root⟩
    | .tri value => .ok ⟨.read .tri, .tri value⟩
    | .bit value => .ok ⟨.read .bool, .bit value⟩
    | .ordinalConst descriptor child =>
        if bounded : child < descriptor.width then
          .ok ⟨.value .ordinal (.tri descriptor), .ordinalConst descriptor child bounded⟩
        else .error ⟨[], .ordinalChildOutOfBounds descriptor child⟩
    | .pair leftSort rightSort left right => do
        let leftTyping ← withSegment .pairLeft do
          expectHas (.read leftSort) (← inferOperation formed left)
        let rightTyping ← withSegment .pairRight do
          expectHas (.read rightSort) (← inferOperation formed right)
        .ok ⟨.read (.pair leftSort rightSort), .pair leftTyping rightTyping⟩
    | .fst leftSort rightSort pair => do
        let pairTyping ← withSegment .fstOperand do
          expectHas (.read (.pair leftSort rightSort)) (← inferOperation formed pair)
        .ok ⟨.read leftSort, .fst pairTyping⟩
    | .snd leftSort rightSort pair => do
        let pairTyping ← withSegment .sndOperand do
          expectHas (.read (.pair leftSort rightSort)) (← inferOperation formed pair)
        .ok ⟨.read rightSort, .snd pairTyping⟩
    | .field level =>
        match lookup : ctx[level]? with
        | none => .error ⟨[], .missingField level ctx.length⟩
        | some declaration =>
            .ok ⟨.value declaration.family declaration.origin,
              .field lookup (formed.originRead lookup)⟩
    | .pack family origin value => do
        let originTyping ← withSegment .packOrigin do
          expectHas (.read family.domain) (← inferOperation formed origin)
        let valueTyping ← withSegment .packValue do
          expectHas (.value family origin) (← inferOperation formed value)
        .ok ⟨.read (.packet family), .pack originTyping valueTyping⟩
    | .ordinalZero origin => do
        let originTyping ← withSegment .ordinalZeroOrigin do
          expectHas (.read .tri) (← inferOperation formed origin)
        .ok ⟨.value .ordinal origin, .ordinalZero originTyping⟩
    | .ordinalLast origin => do
        let originTyping ← withSegment .ordinalLastOrigin do
          expectHas (.read .tri) (← inferOperation formed origin)
        .ok ⟨.value .ordinal origin, .ordinalLast originTyping⟩
    | .bitsFill origin bit => do
        let originTyping ← withSegment .bitsFillOrigin do
          expectHas (.read (.packet .ordinal)) (← inferOperation formed origin)
        let bitTyping ← withSegment .bitsFillBit do
          expectHas (.read .bool) (← inferOperation formed bit)
        .ok ⟨.value .bits origin, .bitsFill originTyping bitTyping⟩
    | .bitsPattern origin head rest => do
        let originTyping ← withSegment .bitsPatternOrigin do
          expectHas (.read (.packet .ordinal)) (← inferOperation formed origin)
        let headTyping ← withSegment .bitsPatternHead do
          expectHas (.read .bool) (← inferOperation formed head)
        let restTyping ← withSegment .bitsPatternRest do
          expectHas (.read .bool) (← inferOperation formed rest)
        .ok ⟨.value .bits origin, .bitsPattern originTyping headTyping restTyping⟩
    | .convert family source target plan value => do
        let valueTyping ← withSegment .convertValue do
          expectHas (.value family source) (← inferOperation formed value)
        let planTyping ← withSegment .convertPlan do
          expectEquality family.domain source target (← inferEquality formed plan)
        .ok ⟨.value family target, .convert valueTyping planTyping⟩
  /-- Infer the exact sort and raw endpoints determined by an equality plan. -/
  def inferEquality {ctx : Context} (formed : CtxOK ctx) :
      (plan : EqPlan) → Except Error (InferredEquality ctx plan)
    | .refl sort endpoint => do
        let endpointTyping ← withSegment .reflEndpoint do
          expectHas (.read sort) (← inferOperation formed endpoint)
        .ok ⟨sort, endpoint, endpoint, .refl endpointTyping⟩
    | .fstPair leftSort rightSort left right => do
        let leftTyping ← withSegment .fstPairLeft do
          expectHas (.read leftSort) (← inferOperation formed left)
        let rightTyping ← withSegment .fstPairRight do
          expectHas (.read rightSort) (← inferOperation formed right)
        .ok ⟨leftSort, .fst leftSort rightSort (.pair leftSort rightSort left right), left,
          .fstPair leftTyping rightTyping⟩
    | .symm plan => do
        let inferred ← withSegment .symmPlan (inferEquality formed plan)
        .ok ⟨inferred.1, inferred.2.2.1, inferred.2.1, .symm inferred.2.2.2⟩
    | .trans sort middle first second => do
        let firstTyping ← withSegment .transFirst do
          let inferred ← inferEquality formed first
          expectEqualityRight middle (← expectEqualitySort sort inferred)
        let secondTyping ← withSegment .transSecond do
          let inferred ← inferEquality formed second
          expectEqualityLeft middle (← expectEqualitySort sort inferred)
        .ok ⟨sort, firstTyping.1, secondTyping.1, .trans firstTyping.2 secondTyping.2⟩
end

/-- Check an expected sort by exact comparison with the inferred raw judgment. -/
def checkHas {ctx : Context} (formed : CtxOK ctx) (expression : Expr) (expected : JSort) :
    Except Error (Has ctx expression expected) := do
  expectHas expected (← inferOperation formed expression)

/-- Check all three equality indices by exact raw comparison. -/
def checkEq {ctx : Context} (formed : CtxOK ctx) (plan : EqPlan) (sort : ReadSort)
    (left right : Expr) : Except Error (EqDeriv ctx sort left right plan) := do
  expectEquality sort left right (← inferEquality formed plan)

/-- The tail is admitted first, so reversed input checks declarations left to right. -/
def checkReverse : (declarations : Context) → Except Error (CtxOK declarations.reverse)
  | [] => .ok .nil
  | declaration :: tail => do
      let prior ← checkReverse tail
      let origin ← withSegment (.contextOrigin tail.length)
        (checkHas prior declaration.origin (.read declaration.family.domain))
      .ok (by simpa only [List.reverse_cons] using CtxOK.append prior origin)

/-- Check every declaration in its preceding prefix and retain the exact input list.
The List prefixes can require quadratic materialization; no linear cost is asserted. -/
def checkContext (ctx : Context) : Except Error (CtxOK ctx) := do
  let formed ← checkReverse ctx.reverse
  .ok (by simpa only [List.reverse_reverse] using formed)

end Minerva.Affect.DependentCode.Admission

/-! Exact public declaration and instance axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.Admission.instDecidableEqExpr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.instDecidableEqExpr

/-- info: 'Minerva.Affect.DependentCode.Admission.instDecidableEqEqPlan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.instDecidableEqEqPlan

/-- info: 'Minerva.Affect.DependentCode.Admission.instDecidableEqJSort' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.instDecidableEqJSort

/-- info: 'Minerva.Affect.DependentCode.Admission.instReprExpr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.instReprExpr

/-- info: 'Minerva.Affect.DependentCode.Admission.instReprEqPlan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.instReprEqPlan

/-- info: 'Minerva.Affect.DependentCode.Admission.instReprJSort' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.instReprJSort

/-- info: 'Minerva.Affect.DependentCode.Admission.Segment' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.Segment

/-- info: 'Minerva.Affect.DependentCode.Admission.instDecidableEqSegment' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.instDecidableEqSegment

/-- info: 'Minerva.Affect.DependentCode.Admission.instReprSegment' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.instReprSegment

/-- info: 'Minerva.Affect.DependentCode.Admission.Reason' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.Reason

/-- info: 'Minerva.Affect.DependentCode.Admission.instDecidableEqReason' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.instDecidableEqReason

/-- info: 'Minerva.Affect.DependentCode.Admission.instReprReason' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.instReprReason

/-- info: 'Minerva.Affect.DependentCode.Admission.Error' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.Error

/-- info: 'Minerva.Affect.DependentCode.Admission.instDecidableEqError' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.instDecidableEqError

/-- info: 'Minerva.Affect.DependentCode.Admission.instReprError' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.instReprError

/-- info: 'Minerva.Affect.DependentCode.Admission.Error.prepend' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.Error.prepend

/-- info: 'Minerva.Affect.DependentCode.Admission.withSegment' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.withSegment

/-- info: 'Minerva.Affect.DependentCode.Admission.InferredOperation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.InferredOperation

/-- info: 'Minerva.Affect.DependentCode.Admission.InferredEquality' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.InferredEquality

/-- info: 'Minerva.Affect.DependentCode.Admission.inferOperation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.inferOperation

/-- info: 'Minerva.Affect.DependentCode.Admission.inferEquality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.inferEquality

/-- info: 'Minerva.Affect.DependentCode.Admission.checkHas' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.checkHas

/-- info: 'Minerva.Affect.DependentCode.Admission.checkEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.checkEq

/-- info: 'Minerva.Affect.DependentCode.Admission.checkReverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.checkReverse

/-- info: 'Minerva.Affect.DependentCode.Admission.checkContext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Admission.checkContext

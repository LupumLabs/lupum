import Lean
import Std

/-!
Capture-specific entry safety for presented structured ordinary LLBC.

The source payloads and concrete instantiations are data supplied by an untrusted
producer. The checker validates their internal bindings and a post-fixed Boolean
summary. It does not authenticate those data or interpret Rust values. Every
branch, unwind path and loop body contributes to the same inherited root phase.

The conservative prefix relation records entry before executing a callee body.
It admits arbitrary finite call nesting, including recursion. Primitive behavior
is an explicit parameter constrained by exact contracts and callback obligations.
Abort, escaping unwind and undefined behavior end a prefix; there is no transition
from its empty stack. This ordinary capture omits precise drops and supplies no
claim about destruction, termination, entry counts, performance or native Rust.
-/

namespace Minerva.Verification.Intuitif.OperationalCore

inductive Payload where
  | null
  | bool (value : Bool)
  | number (value : String)
  | string (value : String)
  | array (values : List Payload)
  | object (fields : List (String × Payload))
  deriving Repr

mutual
  private def payloadDecEq (left right : Payload) : Decidable (left = right) := by
    cases left <;> cases right
    case null.null => exact isTrue rfl
    case bool.bool left right => exact decidable_of_iff (left = right) (by simp)
    case number.number left right => exact decidable_of_iff (left = right) (by simp)
    case string.string left right => exact decidable_of_iff (left = right) (by simp)
    case array.array left right =>
      let _ := payloadListDecEq left right
      exact decidable_of_iff (left = right) (by simp)
    case object.object left right =>
      let _ := payloadFieldsDecEq left right
      exact decidable_of_iff (left = right) (by simp)
    all_goals exact isFalse (by intro equal; cases equal)
  termination_by sizeOf left

  private def payloadListDecEq (left right : List Payload) : Decidable (left = right) := by
    cases left with
    | nil => cases right <;> simp <;> infer_instance
    | cons head tail =>
      cases right with
      | nil => exact isFalse (by intro equal; cases equal)
      | cons other rest =>
        let _ := payloadDecEq head other
        let _ := payloadListDecEq tail rest
        exact decidable_of_iff (head = other ∧ tail = rest) (by simp)
  termination_by sizeOf left

  private def payloadFieldsDecEq (left right : List (String × Payload)) :
      Decidable (left = right) := by
    cases left with
    | nil => cases right <;> simp <;> infer_instance
    | cons head tail =>
      cases right with
      | nil => exact isFalse (by intro equal; cases equal)
      | cons other rest =>
        let _ := payloadDecEq head.2 other.2
        let _ := payloadFieldsDecEq tail rest
        exact decidable_of_iff
          (head.1 = other.1 ∧ head.2 = other.2 ∧ tail = rest)
          (by simp [Prod.ext_iff, and_assoc])
  termination_by sizeOf left
  decreasing_by all_goals simp_wf; all_goals cases head; all_goals simp_all [Prod.mk.sizeOf_spec]; all_goals omega
end

instance instDecidableEqPayload : DecidableEq Payload := payloadDecEq

structure Signature where
  inputs : List Payload
  output : Payload
  deriving Repr, DecidableEq

/-- Equality is equality of the presented normalized identity, not an adequacy proof. -/
structure CallableIdentity where
  name : String
  provenance : Payload
  signature : Signature
  genericArgs : Payload
  traitBindings : Payload
  deriving Repr, DecidableEq

inductive Phase where
  | reusePreparation
  | continuationPreparation
  | applicableStep
  deriving Repr, DecidableEq

structure Scope where
  root : Nat
  rootIdentity : CallableIdentity
  phase : Phase
  service : CallableIdentity
  deriving Repr, DecidableEq

structure TypedOperand where
  ty : Payload
  payload : Payload
  deriving Repr, DecidableEq

structure CallSite where
  target : Nat
  expected : CallableIdentity
  arguments : List TypedOperand
  destination : TypedOperand
  payload : Payload
  deriving Repr, DecidableEq

inductive PrimitiveIdentity where
  | opaque (identity : CallableIdentity)
  | builtin (name : String) (signature : Signature) (instantiation : Payload)
  deriving Repr, DecidableEq

structure Operation where
  primitive : PrimitiveIdentity
  arguments : List TypedOperand
  destination : TypedOperand
  payload : Payload
  deriving Repr, DecidableEq

inductive ExitKind where
  | return
  | abort
  | unwindResume
  | undefinedBehavior
  deriving Repr, DecidableEq

inductive Statement where
  | block (statements : List Statement) (payload : Payload)
  | switch (branches : List Statement) (payload : Payload)
  | loop (body : Statement) (payload : Payload)
  | call (site : CallSite) (onUnwind : Statement)
  | atom (operation : Operation)
  | break (depth : Nat) (payload : Payload)
  | continue (depth : Nat) (payload : Payload)
  | exit (kind : ExitKind) (payload : Payload)
  | unsupported (payload : Payload)
  deriving Repr

inductive Body where
  | structured (statement : Statement)
  | opaque (primitive : PrimitiveIdentity)
  deriving Repr

structure Callable where
  instanceId : Nat
  declaration : Nat
  identity : CallableIdentity
  body : Body
  deriving Repr

structure PresentedLLBC where
  scope : Scope
  callables : List Callable
  source : Payload
  deriving Repr

/-- `directEntries` covers every primitive-internal callable entry, including
nested opaque helpers. Callbacks instead transfer to their own checked bodies. -/
structure PrimitiveContract where
  key : PrimitiveIdentity
  directEntries : List CallableIdentity
  callbacks : List CallSite
  deriving Repr, DecidableEq

structure PrimitiveRegistry where
  contracts : List PrimitiveContract
  deriving Repr, DecidableEq

structure SummaryEntry where
  instanceId : Nat
  phase : Phase
  mayEnter : Bool
  deriving Repr, DecidableEq

structure SummaryCertificate where
  scope : Scope
  entries : List SummaryEntry
  deriving Repr, DecidableEq

/-- Missing entries conservatively default to positive; acceptance also requires complete coverage. -/
def summary (certificate : SummaryCertificate) (instanceId : Nat) : Bool :=
  match certificate.entries.find? (fun entry =>
      decide (entry.instanceId = instanceId ∧ entry.phase = certificate.scope.phase)) with
  | some entry => entry.mayEnter
  | none => true

private def lookup (program : PresentedLLBC) (instanceId : Nat) : Option Callable :=
  program.callables.find? (fun callable => decide (callable.instanceId = instanceId))

private structure Dependencies where
  calls : List CallSite
  primitives : List PrimitiveIdentity

private def mergeDependencies (left right : Dependencies) : Dependencies :=
  ⟨left.calls ++ right.calls, left.primitives ++ right.primitives⟩

mutual
  private def statementDependencies (statement : Statement) : Dependencies :=
    match statement with
    | .block statements _ | .switch statements _ => statementsDependencies statements
    | .loop body _ => statementDependencies body
    | .call site onUnwind =>
        mergeDependencies ⟨[site], []⟩ (statementDependencies onUnwind)
    | .atom operation => ⟨[], [operation.primitive]⟩
    | .break .. | .continue .. | .exit .. | .unsupported .. => ⟨[], []⟩
  termination_by sizeOf statement

  private def statementsDependencies (statements : List Statement) : Dependencies :=
    match statements with
    | [] => ⟨[], []⟩
    | statement :: rest =>
        mergeDependencies (statementDependencies statement) (statementsDependencies rest)
  termination_by sizeOf statements
end

private def bodyDependencies (body : Body) : Dependencies :=
  match body with
  | .structured statement => statementDependencies statement
  | .opaque primitive => ⟨[], [primitive]⟩

def primitiveSignature (primitive : PrimitiveIdentity) : Signature :=
  match primitive with
  | .opaque identity => identity.signature
  | .builtin _ signature _ => signature

def CallValid (program : PresentedLLBC) (site : CallSite) : Prop :=
  match lookup program site.target with
  | none => False
  | some callable =>
      callable.instanceId = site.target ∧ callable.identity = site.expected ∧
        site.arguments.map TypedOperand.ty = callable.identity.signature.inputs ∧
        site.destination.ty = callable.identity.signature.output

private instance (program : PresentedLLBC) (site : CallSite) :
    Decidable (CallValid program site) := by
  unfold CallValid
  split <;> infer_instance

def OperationValid (registry : PrimitiveRegistry) (operation : Operation) : Prop :=
  (∃ contract ∈ registry.contracts, contract.key = operation.primitive) ∧
    operation.arguments.map TypedOperand.ty = (primitiveSignature operation.primitive).inputs ∧
    operation.destination.ty = (primitiveSignature operation.primitive).output

private instance (registry : PrimitiveRegistry) (operation : Operation) :
    Decidable (OperationValid registry operation) := by
  unfold OperationValid
  infer_instance

/-- Retain every field read by call validation; original operands remain in the capture. -/
def CallSite.validationView (site : CallSite) : CallSite :=
  { site with
    arguments := site.arguments.map (fun operand => ⟨operand.ty, .null⟩)
    destination := ⟨site.destination.ty, .null⟩
    payload := .null }

/-- Retain the exact primitive and types, independently of operand/source payloads. -/
def Operation.validationView (operation : Operation) : Operation :=
  { operation with
    arguments := operation.arguments.map (fun operand => ⟨operand.ty, .null⟩)
    destination := ⟨operation.destination.ty, .null⟩
    payload := .null }

private theorem callValid_validationView (program : PresentedLLBC) (site : CallSite) :
    CallValid program site.validationView = CallValid program site := by
  simp only [CallValid, CallSite.validationView, List.map_map]
  rfl

private theorem operationValid_validationView (registry : PrimitiveRegistry) (operation : Operation) :
    OperationValid registry operation.validationView = OperationValid registry operation := by
  simp only [OperationValid, Operation.validationView, List.map_map]
  rfl

theorem CallValid.of_validationViewEq {program : PresentedLLBC} {site known : CallSite}
    (same : site.validationView = known.validationView) (valid : CallValid program known) :
    CallValid program site := by
  have equal := congrArg (CallValid program) same
  rw [callValid_validationView, callValid_validationView] at equal
  exact equal.mpr valid

theorem OperationValid.of_validationViewEq {registry : PrimitiveRegistry} {operation known : Operation}
    (same : operation.validationView = known.validationView) (valid : OperationValid registry known) :
    OperationValid registry operation := by
  have equal := congrArg (OperationValid registry) same
  rw [operationValid_validationView, operationValid_validationView] at equal
  exact equal.mpr valid

/-- A proof-sharing view of syntax, preserving control shape and exact validation inputs.
The nested structural recursor makes view equality reducible without inspecting payload sizes. -/
noncomputable def Statement.validationView : Statement → Statement :=
  Statement.rec (motive_1 := fun _ => Statement) (motive_2 := fun _ => List Statement)
    (fun _ _ children => .block children .null)
    (fun _ _ children => .switch children .null)
    (fun _ _ child => .loop child .null)
    (fun site _ child => .call site.validationView child)
    (fun operation => .atom operation.validationView)
    (fun depth _ => .break depth .null)
    (fun depth _ => .continue depth .null)
    (fun _ _ => .exit .return .null)
    (fun _ => .unsupported .null)
    [] (fun _ _ head tail => head :: tail)

private noncomputable def statementsValidationView : List Statement → List Statement :=
  Statement.rec_1 (motive_1 := fun _ => Statement) (motive_2 := fun _ => List Statement)
    (fun _ _ children => .block children .null)
    (fun _ _ children => .switch children .null)
    (fun _ _ child => .loop child .null)
    (fun site _ child => .call site.validationView child)
    (fun operation => .atom operation.validationView)
    (fun depth _ => .break depth .null)
    (fun depth _ => .continue depth .null)
    (fun _ _ => .exit .return .null)
    (fun _ => .unsupported .null)
    [] (fun _ _ head tail => head :: tail)

private theorem statementsValidationView_isEmpty (statements : List Statement) :
    (statementsValidationView statements).isEmpty = statements.isEmpty := by
  cases statements <;> simp only [statementsValidationView, List.isEmpty]

mutual
  private theorem statementValidationDependencies (statement : Statement) :
      statementDependencies statement.validationView =
        ⟨(statementDependencies statement).calls.map CallSite.validationView,
          (statementDependencies statement).primitives⟩ := by
    cases statement with
    | block statements payload | switch statements payload =>
        simpa only [Statement.validationView, statementsValidationView, statementDependencies] using
          statementsValidationDependencies statements
    | loop body payload =>
        simpa only [Statement.validationView, statementDependencies] using
          statementValidationDependencies body
    | call site onUnwind =>
        have known := statementValidationDependencies onUnwind
        simp only [Statement.validationView] at known
        simp only [Statement.validationView, statementDependencies,
          known, mergeDependencies,
          List.cons_append, List.nil_append, List.map_cons]
    | atom operation =>
        simp only [Statement.validationView, statementDependencies, Operation.validationView, List.map_nil]
    | «break» depth payload | «continue» depth payload | exit kind payload | unsupported payload =>
        simp only [Statement.validationView, statementDependencies, List.map_nil]
  termination_by sizeOf statement

  private theorem statementsValidationDependencies (statements : List Statement) :
      statementsDependencies (statementsValidationView statements) =
        ⟨(statementsDependencies statements).calls.map CallSite.validationView,
          (statementsDependencies statements).primitives⟩ := by
    cases statements with
    | nil => simp only [statementsValidationView, statementsDependencies, List.map_nil]
    | cons statement rest =>
        have head := statementValidationDependencies statement
        have tail := statementsValidationDependencies rest
        simp only [Statement.validationView, statementsValidationView] at head tail
        simp only [statementsValidationView, statementsDependencies, mergeDependencies,
          head, tail,
          List.map_append]
  termination_by sizeOf statements
end

mutual
  private def statementValid (program : PresentedLLBC) (registry : PrimitiveRegistry)
      (loopDepth : Nat) (statement : Statement) : Bool :=
    match statement with
    | .block statements _ => statementsValid program registry loopDepth statements
    | .switch branches _ =>
        !branches.isEmpty && statementsValid program registry loopDepth branches
    | .loop body _ => statementValid program registry (loopDepth + 1) body
    | .call site onUnwind =>
        decide (CallValid program site) && statementValid program registry loopDepth onUnwind
    | .atom operation => decide (OperationValid registry operation)
    | .break depth _ | .continue depth _ => decide (depth < loopDepth)
    | .exit .. => true
    | .unsupported .. => false
  termination_by sizeOf statement

  private def statementsValid (program : PresentedLLBC) (registry : PrimitiveRegistry)
      (loopDepth : Nat) (statements : List Statement) : Bool :=
    match statements with
    | [] => true
    | statement :: rest =>
        statementValid program registry loopDepth statement &&
          statementsValid program registry loopDepth rest
  termination_by sizeOf statements
end

mutual
  private theorem statementValidationSyntax (program : PresentedLLBC) (registry : PrimitiveRegistry)
      (loopDepth : Nat) (statement : Statement) :
      statementValid program registry loopDepth statement.validationView =
        statementValid program registry loopDepth statement := by
    cases statement with
    | block statements payload =>
        simpa only [Statement.validationView, statementsValidationView, statementValid] using
          statementsValidationSyntax program registry loopDepth statements
    | switch statements payload =>
        have known := statementsValidationSyntax program registry loopDepth statements
        have empty := statementsValidationView_isEmpty statements
        simp only [statementsValidationView] at known empty
        simp only [Statement.validationView, statementValid, empty, known]
    | loop body payload =>
        simpa only [Statement.validationView, statementValid] using
          statementValidationSyntax program registry (loopDepth + 1) body
    | call site onUnwind =>
        have known := statementValidationSyntax program registry loopDepth onUnwind
        simp only [Statement.validationView] at known
        simp only [Statement.validationView, statementValid, callValid_validationView,
          known]
    | atom operation =>
        simp only [Statement.validationView, statementValid, operationValid_validationView]
    | «break» depth payload | «continue» depth payload | exit kind payload | unsupported payload =>
        simp only [Statement.validationView, statementValid]
  termination_by sizeOf statement

  private theorem statementsValidationSyntax (program : PresentedLLBC) (registry : PrimitiveRegistry)
      (loopDepth : Nat) (statements : List Statement) :
      statementsValid program registry loopDepth (statementsValidationView statements) =
        statementsValid program registry loopDepth statements := by
    cases statements with
    | nil => simp only [statementsValidationView, statementsValid]
    | cons statement rest =>
        have head := statementValidationSyntax program registry loopDepth statement
        have tail := statementsValidationSyntax program registry loopDepth rest
        simp only [Statement.validationView, statementsValidationView] at head tail
        simp only [statementsValidationView, statementsValid,
          head, tail]
  termination_by sizeOf statements
end

def ScopeValid (program : PresentedLLBC) (certificate : SummaryCertificate) : Prop :=
  certificate.scope = program.scope ∧
    ∃ callable ∈ program.callables,
      callable.instanceId = program.scope.root ∧ callable.identity = program.scope.rootIdentity

def CallableTableValid (program : PresentedLLBC) : Prop :=
  (program.callables.map Callable.instanceId).Nodup ∧
    (program.callables.map Callable.identity).Nodup

def RegistryValid (program : PresentedLLBC) (registry : PrimitiveRegistry) : Prop :=
  (registry.contracts.map PrimitiveContract.key).Nodup ∧
    ∀ contract ∈ registry.contracts, ∀ site ∈ contract.callbacks, CallValid program site

private def bodySyntaxValid (program : PresentedLLBC) (registry : PrimitiveRegistry)
    (callable : Callable) : Bool :=
  match callable.body with
  | .structured statement => statementValid program registry 0 statement
  | .opaque primitive => decide (primitive = .opaque callable.identity)

def StructuredBodiesValid (program : PresentedLLBC) (registry : PrimitiveRegistry) : Prop :=
  ∀ callable ∈ program.callables,
    bodySyntaxValid program registry callable = true ∧
    (∀ site ∈ (bodyDependencies callable.body).calls, CallValid program site) ∧
    (∀ key ∈ (bodyDependencies callable.body).primitives,
      ∃ contract ∈ registry.contracts, contract.key = key)

def SummaryValid (program : PresentedLLBC) (certificate : SummaryCertificate) : Prop :=
  (certificate.entries.map (fun entry => (entry.instanceId, entry.phase))).Nodup ∧
    (∀ entry ∈ certificate.entries,
      entry.phase = program.scope.phase ∧
        ∃ callable ∈ program.callables, callable.instanceId = entry.instanceId) ∧
    (∀ callable ∈ program.callables,
      ∃ entry ∈ certificate.entries,
        entry.instanceId = callable.instanceId ∧ entry.phase = program.scope.phase)

/-- All obligations are recomputed from bodies and exact registry contracts. -/
def PostFixed (program : PresentedLLBC) (registry : PrimitiveRegistry)
    (certificate : SummaryCertificate) : Prop :=
  ∀ callable ∈ program.callables,
    (callable.identity = program.scope.service → summary certificate callable.instanceId = true) ∧
    (∀ site ∈ (bodyDependencies callable.body).calls,
      summary certificate site.target = true → summary certificate callable.instanceId = true) ∧
    (∀ key ∈ (bodyDependencies callable.body).primitives,
      ∀ contract ∈ registry.contracts, contract.key = key →
        (∀ identity ∈ contract.directEntries,
          identity = program.scope.service → summary certificate callable.instanceId = true) ∧
        (∀ site ∈ contract.callbacks,
          summary certificate site.target = true → summary certificate callable.instanceId = true))

private theorem equal_of_key_eq {α β : Type} (key : α → β) {values : List α}
    (distinct : (values.map key).Nodup) {left right : α}
    (leftMember : left ∈ values) (rightMember : right ∈ values)
    (sameKey : key left = key right) : left = right := by
  induction values generalizing left right with
  | nil => cases leftMember
  | cons head tail ih =>
      obtain ⟨absent, distinct⟩ := List.nodup_cons.mp distinct
      rcases List.mem_cons.mp leftMember with rfl | leftTail
      · rcases List.mem_cons.mp rightMember with rfl | rightTail
        · rfl
        · exact False.elim (absent (List.mem_map.mpr ⟨right, rightTail, sameKey.symm⟩))
      · rcases List.mem_cons.mp rightMember with rfl | rightTail
        · exact False.elim (absent (List.mem_map.mpr ⟨left, leftTail, sameKey⟩))
        · exact ih distinct leftTail rightTail sameKey

private theorem find_of_member_key_nodup {α β : Type} [DecidableEq β]
    (key : α → β) {values : List α} (distinct : (values.map key).Nodup)
    (value : α) (member : value ∈ values) :
    values.find? (fun other => decide (key other = key value)) = some value := by
  induction values with
  | nil => cases member
  | cons head tail ih =>
      obtain ⟨absent, distinct⟩ := List.nodup_cons.mp distinct
      rcases List.mem_cons.mp member with rfl | member
      · simp only [List.find?_cons, decide_true]
      · have different : key head ≠ key value := by
          intro same
          exact absent (List.mem_map.mpr ⟨value, member, same.symm⟩)
        rw [List.find?_cons_of_neg (by simpa only [decide_eq_true_eq] using different)]
        exact ih distinct member

/-- Resolve a call from exact membership and the checked numeric table key. -/
theorem CallValid_of_member (program : PresentedLLBC) {site : CallSite}
    (tableValid : CallableTableValid program) (known : Callable)
    (member : known ∈ program.callables) (target : known.instanceId = site.target)
    (identity : known.identity = site.expected)
    (arguments : site.arguments.map TypedOperand.ty = known.identity.signature.inputs)
    (destination : site.destination.ty = known.identity.signature.output) :
    CallValid program site := by
  have found : lookup program known.instanceId = some known :=
    find_of_member_key_nodup Callable.instanceId tableValid.1 known member
  unfold CallValid
  rw [← target, found]
  exact ⟨rfl, identity, arguments, destination⟩

theorem OperationValid_of_contract (registry : PrimitiveRegistry) {operation : Operation}
    (known : PrimitiveContract) (member : known ∈ registry.contracts)
    (key : known.key = operation.primitive)
    (arguments : operation.arguments.map TypedOperand.ty =
      (primitiveSignature operation.primitive).inputs)
    (destination : operation.destination.ty = (primitiveSignature operation.primitive).output) :
    OperationValid registry operation :=
  ⟨⟨known, member, key⟩, arguments, destination⟩

/-- Local syntax and dependency obligations of the existing body checker. -/
def StatementGood (program : PresentedLLBC) (registry : PrimitiveRegistry)
    (loopDepth : Nat) (statement : Statement) : Prop :=
  statementValid program registry loopDepth statement = true ∧
    (∀ site ∈ (statementDependencies statement).calls, CallValid program site) ∧
    (∀ key ∈ (statementDependencies statement).primitives,
      ∃ contract ∈ registry.contracts, contract.key = key)

def StatementsGood (program : PresentedLLBC) (registry : PrimitiveRegistry)
    (loopDepth : Nat) (statements : List Statement) : Prop :=
  statementsValid program registry loopDepth statements = true ∧
    (∀ site ∈ (statementsDependencies statements).calls, CallValid program site) ∧
    (∀ key ∈ (statementsDependencies statements).primitives,
      ∃ contract ∈ registry.contracts, contract.key = key)

private theorem statementGood_validationView (program : PresentedLLBC) (registry : PrimitiveRegistry)
    (loopDepth : Nat) (statement : Statement) :
    StatementGood program registry loopDepth statement.validationView =
      StatementGood program registry loopDepth statement := by
  simp only [StatementGood, statementValidationSyntax, statementValidationDependencies,
    List.forall_mem_map, callValid_validationView]

/-- Share a witness only after the kernel checks equality of complete validation views. -/
theorem StatementGood.of_validationViewEq {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {loopDepth : Nat} {statement known : Statement}
    (same : statement.validationView = known.validationView)
    (good : StatementGood program registry loopDepth known) :
    StatementGood program registry loopDepth statement := by
  have equal := congrArg (StatementGood program registry loopDepth) same
  rw [statementGood_validationView, statementGood_validationView] at equal
  exact equal.mpr good

theorem StatementsGood.nil {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {loopDepth : Nat} : StatementsGood program registry loopDepth [] := by
  simp [StatementsGood, statementsValid, statementsDependencies]

theorem StatementsGood.cons {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {loopDepth : Nat} {statement : Statement} {rest : List Statement}
    (head : StatementGood program registry loopDepth statement)
    (tail : StatementsGood program registry loopDepth rest) :
    StatementsGood program registry loopDepth (statement :: rest) := by
  simp only [StatementsGood, statementsValid, statementsDependencies, mergeDependencies,
    Bool.and_eq_true, List.mem_append]
  refine ⟨⟨head.1, tail.1⟩, ?_, ?_⟩
  · intro site member
    exact member.elim (head.2.1 site) (tail.2.1 site)
  · intro key member
    exact member.elim (head.2.2 key) (tail.2.2 key)

theorem StatementGood.block {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {loopDepth : Nat} {statements : List Statement} {payload : Payload}
    (good : StatementsGood program registry loopDepth statements) :
    StatementGood program registry loopDepth (.block statements payload) := by
  simpa only [StatementGood, StatementsGood, statementValid, statementDependencies] using good

theorem StatementGood.switch {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {loopDepth : Nat} {branches : List Statement} {payload : Payload}
    (nonempty : branches ≠ []) (good : StatementsGood program registry loopDepth branches) :
    StatementGood program registry loopDepth (.switch branches payload) := by
  have notEmpty : branches.isEmpty = false := by
    cases branches with
    | nil => exact False.elim (nonempty rfl)
    | cons _ _ => rfl
  refine ⟨?_, ?_⟩
  · simpa only [statementValid, notEmpty, Bool.not_false, Bool.true_and] using good.1
  · simpa only [statementDependencies] using good.2

theorem StatementGood.loop {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {loopDepth : Nat} {body : Statement} {payload : Payload}
    (good : StatementGood program registry (loopDepth + 1) body) :
    StatementGood program registry loopDepth (.loop body payload) := by
  simpa only [StatementGood, statementValid, statementDependencies] using good

theorem StatementGood.call {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {loopDepth : Nat} {site : CallSite} {onUnwind : Statement}
    (valid : CallValid program site) (unwind : StatementGood program registry loopDepth onUnwind) :
    StatementGood program registry loopDepth (.call site onUnwind) := by
  simp only [StatementGood, statementValid, statementDependencies, mergeDependencies,
    Bool.and_eq_true, decide_eq_true_eq, List.cons_append, List.nil_append,
    List.mem_cons]
  refine ⟨⟨valid, unwind.1⟩, ?_, unwind.2.2⟩
  intro other member
  rcases member with rfl | member
  · exact valid
  · exact unwind.2.1 other member

theorem StatementGood.atom {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {loopDepth : Nat} {operation : Operation} (valid : OperationValid registry operation) :
    StatementGood program registry loopDepth (.atom operation) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [statementValid, decide_eq_true_eq] using valid
  · simp [statementDependencies]
  · simpa only [statementDependencies, List.mem_singleton, forall_eq] using valid.1

theorem StatementGood.break {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {loopDepth depth : Nat} {payload : Payload} (valid : depth < loopDepth) :
    StatementGood program registry loopDepth (.break depth payload) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [statementValid, decide_eq_true_eq] using valid
  · simp [statementDependencies]
  · simp [statementDependencies]

theorem StatementGood.continue {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {loopDepth depth : Nat} {payload : Payload} (valid : depth < loopDepth) :
    StatementGood program registry loopDepth (.continue depth payload) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [statementValid, decide_eq_true_eq] using valid
  · simp [statementDependencies]
  · simp [statementDependencies]

theorem StatementGood.exit {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {loopDepth : Nat} {kind : ExitKind} {payload : Payload} :
    StatementGood program registry loopDepth (.exit kind payload) := by
  simp [StatementGood, statementValid, statementDependencies]

def BodyGood (program : PresentedLLBC) (registry : PrimitiveRegistry) (callable : Callable) : Prop :=
  bodySyntaxValid program registry callable = true ∧
    (∀ site ∈ (bodyDependencies callable.body).calls, CallValid program site) ∧
    (∀ key ∈ (bodyDependencies callable.body).primitives,
      ∃ contract ∈ registry.contracts, contract.key = key)

theorem BodyGood.structured {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {callable : Callable} {statement : Statement} (body : callable.body = .structured statement)
    (good : StatementGood program registry 0 statement) : BodyGood program registry callable := by
  simpa only [BodyGood, bodySyntaxValid, bodyDependencies, body, StatementGood] using good

theorem BodyGood.opaque {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {callable : Callable} {key : PrimitiveIdentity} (body : callable.body = .opaque key)
    (same : key = .opaque callable.identity)
    (registered : ∃ contract ∈ registry.contracts, contract.key = key) :
    BodyGood program registry callable := by
  simpa [BodyGood, bodySyntaxValid, bodyDependencies, body] using And.intro same registered

theorem StructuredBodiesValid_of_bodyGood {program : PresentedLLBC} {registry : PrimitiveRegistry}
    (good : ∀ callable ∈ program.callables, BodyGood program registry callable) :
    StructuredBodiesValid program registry := good

/-- Exact post-fixed primitive obligations, including every matching contract. -/
def PrimitiveBound (program : PresentedLLBC) (registry : PrimitiveRegistry)
    (certificate : SummaryCertificate) (caller : Nat) (key : PrimitiveIdentity) : Prop :=
  ∀ contract ∈ registry.contracts, contract.key = key →
    (∀ identity ∈ contract.directEntries,
      identity = program.scope.service → summary certificate caller = true) ∧
    (∀ site ∈ contract.callbacks,
      summary certificate site.target = true → summary certificate caller = true)

def StatementBound (program : PresentedLLBC) (registry : PrimitiveRegistry)
    (certificate : SummaryCertificate) (caller : Nat) (statement : Statement) : Prop :=
  (∀ site ∈ (statementDependencies statement).calls,
    summary certificate site.target = true → summary certificate caller = true) ∧
  (∀ key ∈ (statementDependencies statement).primitives,
    PrimitiveBound program registry certificate caller key)

def StatementsBound (program : PresentedLLBC) (registry : PrimitiveRegistry)
    (certificate : SummaryCertificate) (caller : Nat) (statements : List Statement) : Prop :=
  (∀ site ∈ (statementsDependencies statements).calls,
    summary certificate site.target = true → summary certificate caller = true) ∧
  (∀ key ∈ (statementsDependencies statements).primitives,
    PrimitiveBound program registry certificate caller key)

private noncomputable def statementCallTargets : Statement → List Nat :=
  Statement.rec (motive_1 := fun _ => List Nat) (motive_2 := fun _ => List Nat)
    (fun _ _ children => children) (fun _ _ children => children) (fun _ _ child => child)
    (fun site _ child => site.target :: child) (fun _ => [])
    (fun _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    [] (fun _ _ head tail => head ++ tail)

private noncomputable def statementsCallTargets : List Statement → List Nat :=
  Statement.rec_1 (motive_1 := fun _ => List Nat) (motive_2 := fun _ => List Nat)
    (fun _ _ children => children) (fun _ _ children => children) (fun _ _ child => child)
    (fun site _ child => site.target :: child) (fun _ => [])
    (fun _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    [] (fun _ _ head tail => head ++ tail)

private noncomputable def statementPrimitiveKeys : Statement → List PrimitiveIdentity :=
  Statement.rec (motive_1 := fun _ => List PrimitiveIdentity)
    (motive_2 := fun _ => List PrimitiveIdentity)
    (fun _ _ children => children) (fun _ _ children => children) (fun _ _ child => child)
    (fun _ _ child => child) (fun operation => [operation.primitive])
    (fun _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    [] (fun _ _ head tail => head ++ tail)

private noncomputable def statementsPrimitiveKeys : List Statement → List PrimitiveIdentity :=
  Statement.rec_1 (motive_1 := fun _ => List PrimitiveIdentity)
    (motive_2 := fun _ => List PrimitiveIdentity)
    (fun _ _ children => children) (fun _ _ children => children) (fun _ _ child => child)
    (fun _ _ child => child) (fun operation => [operation.primitive])
    (fun _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    [] (fun _ _ head tail => head ++ tail)

/-- Structurally computed ordered call targets and exact primitive keys for sharing bounds.
Separate list folds avoid repeatedly reducing tuple projections through whole subtrees. -/
noncomputable def Statement.entryDependencies : Statement → List Nat × List PrimitiveIdentity :=
  fun statement => (statementCallTargets statement, statementPrimitiveKeys statement)

mutual
  private theorem statementCallTargets_correct (statement : Statement) :
      statementCallTargets statement = (statementDependencies statement).calls.map CallSite.target := by
    cases statement with
    | block statements payload | switch statements payload =>
        simpa only [statementCallTargets, statementsCallTargets, statementDependencies] using
          statementsCallTargets_correct statements
    | loop body payload =>
        simpa only [statementCallTargets, statementDependencies] using statementCallTargets_correct body
    | call site onUnwind =>
        have known := statementCallTargets_correct onUnwind
        simp only [statementCallTargets] at known
        simp only [statementCallTargets, statementDependencies, mergeDependencies,
          List.cons_append, List.nil_append, List.map_cons, known]
    | atom operation | «break» depth payload | «continue» depth payload | exit kind payload | unsupported payload =>
        simp only [statementDependencies, List.map_nil]
        rfl
  termination_by sizeOf statement

  private theorem statementsCallTargets_correct (statements : List Statement) :
      statementsCallTargets statements =
        (statementsDependencies statements).calls.map CallSite.target := by
    cases statements with
    | nil => simp only [statementsDependencies, List.map_nil]; rfl
    | cons statement rest =>
        have head := statementCallTargets_correct statement
        have tail := statementsCallTargets_correct rest
        simp only [statementCallTargets, statementsCallTargets] at head tail
        simp only [statementsCallTargets, statementsDependencies, mergeDependencies,
          List.map_append, head, tail]
  termination_by sizeOf statements
end

mutual
  private theorem statementPrimitiveKeys_correct (statement : Statement) :
      statementPrimitiveKeys statement = (statementDependencies statement).primitives := by
    cases statement with
    | block statements payload | switch statements payload =>
        simpa only [statementPrimitiveKeys, statementsPrimitiveKeys, statementDependencies] using
          statementsPrimitiveKeys_correct statements
    | loop body payload =>
        simpa only [statementPrimitiveKeys, statementDependencies] using statementPrimitiveKeys_correct body
    | call site onUnwind =>
        have known := statementPrimitiveKeys_correct onUnwind
        simp only [statementPrimitiveKeys] at known
        simp only [statementPrimitiveKeys, statementDependencies, mergeDependencies, List.nil_append, known]
    | atom operation | «break» depth payload | «continue» depth payload | exit kind payload | unsupported payload =>
        simp only [statementDependencies]
        rfl
  termination_by sizeOf statement

  private theorem statementsPrimitiveKeys_correct (statements : List Statement) :
      statementsPrimitiveKeys statements = (statementsDependencies statements).primitives := by
    cases statements with
    | nil => simp only [statementsDependencies]; rfl
    | cons statement rest =>
        have head := statementPrimitiveKeys_correct statement
        have tail := statementsPrimitiveKeys_correct rest
        simp only [statementPrimitiveKeys, statementsPrimitiveKeys] at head tail
        simp only [statementsPrimitiveKeys, statementsDependencies, mergeDependencies, head, tail]
  termination_by sizeOf statements
end

private theorem statementEntryDependencies_correct (statement : Statement) :
    statement.entryDependencies =
      ((statementDependencies statement).calls.map CallSite.target,
        (statementDependencies statement).primitives) := by
  apply Prod.ext
  · exact statementCallTargets_correct statement
  · exact statementPrimitiveKeys_correct statement

/-- Payload and control differences may share bounds, but every entry dependency must agree. -/
theorem StatementBound.of_entryDependenciesEq {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller : Nat} {statement known : Statement}
    (same : statement.entryDependencies = known.entryDependencies)
    (bound : StatementBound program registry certificate caller known) :
    StatementBound program registry certificate caller statement := by
  have calls := congrArg Prod.fst same
  have primitives := congrArg Prod.snd same
  simp only [statementEntryDependencies_correct] at calls primitives
  refine ⟨?_, ?_⟩
  · intro site member positive
    have targetMember : site.target ∈ (statementDependencies statement).calls.map CallSite.target :=
      List.mem_map.mpr ⟨site, member, rfl⟩
    rw [calls] at targetMember
    obtain ⟨other, present, target⟩ := List.mem_map.mp targetMember
    apply bound.1 other present
    simpa only [target] using positive
  · intro key member
    exact bound.2 key (primitives ▸ member)

theorem StatementsBound.nil {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller : Nat} :
    StatementsBound program registry certificate caller [] := by
  simp [StatementsBound, statementsDependencies]

theorem StatementsBound.cons {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller : Nat} {statement : Statement} {rest : List Statement}
    (head : StatementBound program registry certificate caller statement)
    (tail : StatementsBound program registry certificate caller rest) :
    StatementsBound program registry certificate caller (statement :: rest) := by
  simp only [StatementsBound, statementsDependencies, mergeDependencies, List.mem_append]
  constructor
  · intro site member
    exact member.elim (head.1 site) (tail.1 site)
  · intro key member
    exact member.elim (head.2 key) (tail.2 key)

theorem StatementBound.block {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller : Nat} {statements : List Statement} {payload : Payload}
    (quiet : StatementsBound program registry certificate caller statements) :
    StatementBound program registry certificate caller (.block statements payload) := by
  simpa only [StatementBound, StatementsBound, statementDependencies] using quiet

theorem StatementBound.switch {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller : Nat} {branches : List Statement} {payload : Payload}
    (quiet : StatementsBound program registry certificate caller branches) :
    StatementBound program registry certificate caller (.switch branches payload) := by
  simpa only [StatementBound, StatementsBound, statementDependencies] using quiet

theorem StatementBound.loop {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller : Nat} {body : Statement} {payload : Payload}
    (quiet : StatementBound program registry certificate caller body) :
    StatementBound program registry certificate caller (.loop body payload) := by
  simpa only [StatementBound, statementDependencies] using quiet

theorem StatementBound.call {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller : Nat} {site : CallSite} {onUnwind : Statement}
    (target : summary certificate site.target = true → summary certificate caller = true)
    (unwind : StatementBound program registry certificate caller onUnwind) :
    StatementBound program registry certificate caller (.call site onUnwind) := by
  simp only [StatementBound, statementDependencies, mergeDependencies,
    List.cons_append, List.nil_append, List.mem_cons]
  refine ⟨?_, unwind.2⟩
  intro other member
  rcases member with rfl | member
  · exact target
  · exact unwind.1 other member

theorem StatementBound.atom {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller : Nat} {operation : Operation}
    (quiet : PrimitiveBound program registry certificate caller operation.primitive) :
    StatementBound program registry certificate caller (.atom operation) := by
  simpa [StatementBound, statementDependencies] using quiet

theorem StatementBound.break {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller depth : Nat} {payload : Payload} :
    StatementBound program registry certificate caller (.break depth payload) := by
  simp [StatementBound, statementDependencies]

theorem StatementBound.continue {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller depth : Nat} {payload : Payload} :
    StatementBound program registry certificate caller (.continue depth payload) := by
  simp [StatementBound, statementDependencies]

theorem StatementBound.exit {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller : Nat} {kind : ExitKind} {payload : Payload} :
    StatementBound program registry certificate caller (.exit kind payload) := by
  simp [StatementBound, statementDependencies]

def BodyBound (program : PresentedLLBC) (registry : PrimitiveRegistry)
    (certificate : SummaryCertificate) (caller : Nat) (body : Body) : Prop :=
  (∀ site ∈ (bodyDependencies body).calls,
    summary certificate site.target = true → summary certificate caller = true) ∧
  (∀ key ∈ (bodyDependencies body).primitives,
    PrimitiveBound program registry certificate caller key)

theorem BodyBound.structured {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller : Nat} {statement : Statement}
    (quiet : StatementBound program registry certificate caller statement) :
    BodyBound program registry certificate caller (.structured statement) := by
  simpa only [BodyBound, bodyDependencies, StatementBound] using quiet

theorem BodyBound.opaque {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller : Nat} {key : PrimitiveIdentity}
    (quiet : PrimitiveBound program registry certificate caller key) :
    BodyBound program registry certificate caller (.opaque key) := by
  simpa [BodyBound, bodyDependencies] using quiet

theorem BodyBound.of_positive {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller : Nat} {body : Body}
    (positive : summary certificate caller = true) :
    BodyBound program registry certificate caller body :=
  ⟨fun _ _ _ => positive,
    fun _ _ _ _ _ => ⟨fun _ _ _ => positive, fun _ _ _ => positive⟩⟩

theorem PostFixed_of_bodyBound {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate}
    (service : ∀ callable ∈ program.callables,
      callable.identity = program.scope.service → summary certificate callable.instanceId = true)
    (bodies : ∀ callable ∈ program.callables,
      BodyBound program registry certificate callable.instanceId callable.body) :
    PostFixed program registry certificate := by
  intro callable member
  exact ⟨service callable member, (bodies callable member).1, (bodies callable member).2⟩

theorem RegistryValid.contract_eq_of_key_eq {program : PresentedLLBC} {registry : PrimitiveRegistry}
    (valid : RegistryValid program registry) {left right : PrimitiveContract}
    (leftMember : left ∈ registry.contracts) (rightMember : right ∈ registry.contracts)
    (sameKey : left.key = right.key) : left = right :=
  equal_of_key_eq PrimitiveContract.key valid.1 leftMember rightMember sameKey

theorem PrimitiveBound_of_contract {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {caller : Nat} {key : PrimitiveIdentity}
    (valid : RegistryValid program registry) (known : PrimitiveContract)
    (member : known ∈ registry.contracts) (sameKey : known.key = key)
    (entries : ∀ identity ∈ known.directEntries,
      identity = program.scope.service → summary certificate caller = true)
    (callbacks : ∀ site ∈ known.callbacks,
      summary certificate site.target = true → summary certificate caller = true) :
    PrimitiveBound program registry certificate caller key := by
  intro contract contractMember contractKey
  have same : contract = known :=
    valid.contract_eq_of_key_eq contractMember member (contractKey.trans sameKey.symm)
  subst contract
  exact ⟨entries, callbacks⟩

instance instDecidableScopeValid (program : PresentedLLBC) (certificate : SummaryCertificate) :
    Decidable (ScopeValid program certificate) := by unfold ScopeValid; infer_instance

instance instDecidableCallableTableValid (program : PresentedLLBC) : Decidable (CallableTableValid program) := by
  unfold CallableTableValid
  infer_instance

instance instDecidableRegistryValid (program : PresentedLLBC) (registry : PrimitiveRegistry) :
    Decidable (RegistryValid program registry) := by unfold RegistryValid; infer_instance

instance instDecidableStructuredBodiesValid (program : PresentedLLBC) (registry : PrimitiveRegistry) :
    Decidable (StructuredBodiesValid program registry) := by
  unfold StructuredBodiesValid
  infer_instance

instance instDecidableSummaryValid (program : PresentedLLBC) (certificate : SummaryCertificate) :
    Decidable (SummaryValid program certificate) := by unfold SummaryValid; infer_instance

instance instDecidablePostFixed (program : PresentedLLBC) (registry : PrimitiveRegistry)
    (certificate : SummaryCertificate) : Decidable (PostFixed program registry certificate) := by
  unfold PostFixed
  infer_instance

inductive Reject where
  | scopeBinding
  | callableTable
  | primitiveRegistry
  | structuredBody
  | summaryBinding
  | postFixedInvariant
  deriving Repr, DecidableEq

structure CheckedCertificate (program : PresentedLLBC) (registry : PrimitiveRegistry)
    (certificate : SummaryCertificate) : Type where
  scopeBinding : ScopeValid program certificate
  callableTable : CallableTableValid program
  primitiveRegistry : RegistryValid program registry
  structuredBody : StructuredBodiesValid program registry
  summaryBinding : SummaryValid program certificate
  postFixedInvariant : PostFixed program registry certificate

/-- This decision procedure validates data and proves the finite post-fixed invariant. -/
def check (program : PresentedLLBC) (registry : PrimitiveRegistry)
    (certificate : SummaryCertificate) :
    Except Reject (CheckedCertificate program registry certificate) :=
  if scopeBinding : ScopeValid program certificate then
    if callableTable : CallableTableValid program then
      if primitiveRegistry : RegistryValid program registry then
        if structuredBody : StructuredBodiesValid program registry then
          if summaryBinding : SummaryValid program certificate then
            if postFixedInvariant : PostFixed program registry certificate then
              .ok ⟨scopeBinding, callableTable, primitiveRegistry, structuredBody,
                summaryBinding, postFixedInvariant⟩
            else .error .postFixedInvariant
          else .error .summaryBinding
        else .error .structuredBody
      else .error .primitiveRegistry
    else .error .callableTable
  else .error .scopeBinding

inductive PrimitiveAction where
  | entry (identity : CallableIdentity)
  | callback (instanceId : Nat)
  deriving Repr, DecidableEq

/-- The observation relation includes every primitive-internal callable entry,
including entries made by nested opaque helpers, and every callback transfer.
It is not restricted to the first helper called by a primitive. Callback-body
descendants are represented by subsequent checked-body prefix transitions. -/
def PrimitiveBehavior := PrimitiveIdentity → PrimitiveAction → Prop

private def ContractPermits (contract : PrimitiveContract) (action : PrimitiveAction) : Prop :=
  match action with
  | .entry identity => identity ∈ contract.directEntries
  | .callback instanceId => ∃ site ∈ contract.callbacks, site.target = instanceId

/-- Every primitive-internal entry action must meet an exact registered contract.
A contract listing one helper does not license unlisted entries beneath that
helper. Callback transfers name bodies in the presented closure; their descendants
are covered by those bodies, rather than hidden by a primitive no-entry premise. -/
def PrimitiveAdequacy (registry : PrimitiveRegistry) (behavior : PrimitiveBehavior) : Prop :=
  ∀ key action, behavior key action →
    ∃ contract ∈ registry.contracts, contract.key = key ∧ ContractPermits contract action

structure Entry where
  identity : CallableIdentity
  phase : Phase
  receiver : Payload
  deriving Repr, DecidableEq

inductive Transfer where
  | call (instanceId : Nat)
  | entry (identity : CallableIdentity)

/-- A conservative local entry relation, recomputed from the entire structured
body. It permits every alternative and arbitrary repetitions of loop dependencies. -/
inductive LocalEntry (program : PresentedLLBC) (behavior : PrimitiveBehavior)
    (source : Callable) : Transfer → Prop where
  | direct (site : CallSite) (present : site ∈ (bodyDependencies source.body).calls) :
      LocalEntry program behavior source (.call site.target)
  | callback (key : PrimitiveIdentity) (instanceId : Nat)
      (present : key ∈ (bodyDependencies source.body).primitives)
      (observed : behavior key (.callback instanceId)) :
      LocalEntry program behavior source (.call instanceId)
  | internal (key : PrimitiveIdentity) (identity : CallableIdentity)
      (present : key ∈ (bodyDependencies source.body).primitives)
      (observed : behavior key (.entry identity)) :
      LocalEntry program behavior source (.entry identity)

inductive TerminalBoundary where
  | abort
  | undefinedBehavior
  | escapingUnwind
  deriving Repr, DecidableEq

/-- Finite prefixes of conservative entry transitions. Entry is recorded before
the callee body or refusal. Returns may resume a caller, and helpers inherit the
single root phase. A terminal boundary empties the stack and has no successor
entry transition. Source-value feasibility and exact control order are deliberately
left to the independent prefix-coverage bridge. -/
inductive PresentedPrefix (program : PresentedLLBC) (behavior : PrimitiveBehavior) :
    List Nat → List Entry → Prop where
  | empty : PresentedPrefix program behavior [] []
  | start (root : Callable) (found : lookup program program.scope.root = some root)
      (receiver : Payload) :
      PresentedPrefix program behavior [program.scope.root]
        [⟨root.identity, program.scope.phase, receiver⟩]
  | call {caller : Nat} {rest : List Nat} {entries : List Entry}
      (before : PresentedPrefix program behavior (caller :: rest) entries)
      (source target : Callable) (instanceId : Nat)
      (sourceFound : lookup program caller = some source)
      (transfer : LocalEntry program behavior source (.call instanceId))
      (targetFound : lookup program instanceId = some target) (receiver : Payload) :
      PresentedPrefix program behavior (instanceId :: caller :: rest)
        (entries ++ [⟨target.identity, program.scope.phase, receiver⟩])
  | internal {caller : Nat} {rest : List Nat} {entries : List Entry}
      (before : PresentedPrefix program behavior (caller :: rest) entries)
      (source : Callable) (sourceFound : lookup program caller = some source)
      (identity : CallableIdentity)
      (transfer : LocalEntry program behavior source (.entry identity)) (receiver : Payload) :
      PresentedPrefix program behavior (caller :: rest)
        (entries ++ [⟨identity, program.scope.phase, receiver⟩])
  | resume {callee : Nat} {rest : List Nat} {entries : List Entry}
      (before : PresentedPrefix program behavior (callee :: rest) entries) :
      PresentedPrefix program behavior rest entries
  | halt {stack : List Nat} {entries : List Entry}
      (before : PresentedPrefix program behavior stack entries) (boundary : TerminalBoundary) :
      PresentedPrefix program behavior [] entries

def ObservedPrefix (program : PresentedLLBC) (behavior : PrimitiveBehavior)
    (entries : List Entry) : Prop :=
  ∃ stack, PresentedPrefix program behavior stack entries

def Enter (service : CallableIdentity) (phase : Phase) (entries : List Entry) : Prop :=
  ∃ entry ∈ entries, entry.identity = service ∧ entry.phase = phase

def Hit (program : PresentedLLBC) (entries : List Entry) : Bool :=
  entries.any (fun entry =>
    decide (entry.identity = program.scope.service ∧ entry.phase = program.scope.phase))

private theorem lookup_mem {program : PresentedLLBC} {instanceId : Nat} {callable : Callable}
    (found : lookup program instanceId = some callable) : callable ∈ program.callables :=
  List.mem_of_find?_eq_some found

private theorem lookup_id {program : PresentedLLBC} {instanceId : Nat} {callable : Callable}
    (found : lookup program instanceId = some callable) : callable.instanceId = instanceId := by
  exact of_decide_eq_true (List.find?_some
    (p := fun candidate : Callable => decide (candidate.instanceId = instanceId)) found)

private theorem local_call_bound {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {behavior : PrimitiveBehavior}
    (checked : CheckedCertificate program registry certificate)
    (adequate : PrimitiveAdequacy registry behavior) {source : Callable} {instanceId : Nat}
    (present : source ∈ program.callables)
    (transfer : LocalEntry program behavior source (.call instanceId))
    (positive : summary certificate instanceId = true) :
    summary certificate source.instanceId = true := by
  cases transfer with
  | direct site member =>
      exact (checked.postFixedInvariant source present).2.1 site member positive
  | callback key instanceId member observed =>
      obtain ⟨contract, registered, exactKey, permitted⟩ := adequate key (.callback instanceId) observed
      obtain ⟨site, callback, target⟩ := permitted
      apply ((checked.postFixedInvariant source present).2.2 key member contract registered exactKey).2
        site callback
      simpa only [target] using positive

private theorem local_entry_bound {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {behavior : PrimitiveBehavior}
    (checked : CheckedCertificate program registry certificate)
    (adequate : PrimitiveAdequacy registry behavior) {source : Callable} {identity : CallableIdentity}
    (present : source ∈ program.callables)
    (transfer : LocalEntry program behavior source (.entry identity))
    (hit : identity = program.scope.service) : summary certificate source.instanceId = true := by
  cases transfer with
  | internal key identity member observed =>
      obtain ⟨contract, registered, exactKey, permitted⟩ := adequate key (.entry identity) observed
      exact ((checked.postFixedInvariant source present).2.2 key member contract registered exactKey).1
        identity permitted hit

private def PrefixInvariant (program : PresentedLLBC) (certificate : SummaryCertificate)
    (stack : List Nat) (entries : List Entry) : Prop :=
  (∀ instanceId ∈ stack, summary certificate instanceId = true →
    summary certificate program.scope.root = true) ∧
  (∀ entry ∈ entries, entry.identity = program.scope.service →
    summary certificate program.scope.root = true)

private theorem prefix_invariant {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {behavior : PrimitiveBehavior}
    (checked : CheckedCertificate program registry certificate)
    (adequate : PrimitiveAdequacy registry behavior) {stack : List Nat} {entries : List Entry}
    (trace : PresentedPrefix program behavior stack entries) :
    PrefixInvariant program certificate stack entries := by
  induction trace with
  | empty => exact ⟨by simp, by simp⟩
  | start root found receiver =>
      refine ⟨?_, ?_⟩
      · intro instanceId member positive
        have same : instanceId = program.scope.root := by simpa using member
        simpa only [same] using positive
      · intro entry member hit
        have same : entry = ⟨root.identity, program.scope.phase, receiver⟩ := by simpa using member
        subst entry
        have positive := (checked.postFixedInvariant root (lookup_mem found)).1 hit
        simpa only [lookup_id found] using positive
  | @call caller rest entries before source target instanceId sourceFound transfer targetFound receiver ih =>
      have parent := ih.1 caller (by simp)
      have targetBound : summary certificate instanceId = true →
          summary certificate program.scope.root = true := by
        intro positive
        apply parent
        have inherited := local_call_bound checked adequate (lookup_mem sourceFound) transfer positive
        simpa only [lookup_id sourceFound] using inherited
      refine ⟨?_, ?_⟩
      · intro current member positive
        simp only [List.mem_cons] at member
        rcases member with same | old
        · subst current
          exact targetBound positive
        · exact ih.1 current (by simpa using old) positive
      · intro entry member hit
        simp only [List.mem_append, List.mem_singleton] at member
        rcases member with old | same
        · exact ih.2 entry old hit
        · subst entry
          apply targetBound
          have positive := (checked.postFixedInvariant target (lookup_mem targetFound)).1 hit
          simpa only [lookup_id targetFound] using positive
  | @internal caller rest entries before source sourceFound identity transfer receiver ih =>
      refine ⟨ih.1, ?_⟩
      intro entry member hit
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with old | same
      · exact ih.2 entry old hit
      · subst entry
        apply ih.1 caller (by simp)
        have positive := local_entry_bound checked adequate (lookup_mem sourceFound) transfer hit
        simpa only [lookup_id sourceFound] using positive
  | @resume callee rest entries before ih =>
      exact ⟨fun instanceId member => ih.1 instanceId (by simp [member]), ih.2⟩
  | halt before boundary ih => exact ⟨by simp, ih.2⟩

/-- The Boolean root summary bounds every finite prefix, including cyclic calls. -/
theorem checked_prefix_bound {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {behavior : PrimitiveBehavior}
    (checked : CheckedCertificate program registry certificate)
    (adequate : PrimitiveAdequacy registry behavior) {entries : List Entry}
    (trace : ObservedPrefix program behavior entries) :
    Hit program entries = true → summary certificate program.scope.root = true := by
  obtain ⟨stack, presented⟩ := trace
  intro hit
  obtain ⟨entry, member, identity, phase⟩ := by
    simpa only [Hit, List.any_eq_true, decide_eq_true_eq] using hit
  exact (prefix_invariant checked adequate presented).2 entry member identity

theorem checked_no_entry {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {behavior : PrimitiveBehavior}
    (checked : CheckedCertificate program registry certificate)
    (adequate : PrimitiveAdequacy registry behavior)
    (zero : summary certificate program.scope.root = false) {entries : List Entry}
    (trace : ObservedPrefix program behavior entries) :
    ¬ Enter program.scope.service program.scope.phase entries := by
  intro entered
  have hit : Hit program entries = true := by
    simpa only [Hit, List.any_eq_true, decide_eq_true_eq, Enter] using entered
  have positive := checked_prefix_bound checked adequate trace hit
  rw [zero] at positive
  cases positive

def checkedOfAccepted {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} (accepted : (check program registry certificate).isOk = true) :
    CheckedCertificate program registry certificate :=
  match result : check program registry certificate with
  | .ok checked => checked
  | .error _ => False.elim (by simp [result, Except.isOk, Except.toBool] at accepted)

theorem check_prefix_bound {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {behavior : PrimitiveBehavior}
    (accepted : (check program registry certificate).isOk = true)
    (adequate : PrimitiveAdequacy registry behavior) {entries : List Entry}
    (trace : ObservedPrefix program behavior entries) :
    Hit program entries = true → summary certificate program.scope.root = true :=
  checked_prefix_bound (checkedOfAccepted accepted) adequate trace

theorem check_no_entry {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {behavior : PrimitiveBehavior}
    (accepted : (check program registry certificate).isOk = true)
    (adequate : PrimitiveAdequacy registry behavior)
    (zero : summary certificate program.scope.root = false) {entries : List Entry}
    (trace : ObservedPrefix program behavior entries) :
    ¬ Enter program.scope.service program.scope.phase entries :=
  checked_no_entry (checkedOfAccepted accepted) adequate zero trace

/-- An external ordinary-LLBC semantics, including its semantic decoder. `definedPrefix`
includes only eligible finite prefixes: any abort or escaping unwind terminates the
run, and no entry after undefined behavior is part of that run. This interface does
not supply Rust/native adequacy or semantics for drops omitted by the capture. -/
structure CaptureModel (ActualLLBC : Type) where
  decode : List UInt8 → Option ActualLLBC
  source : ActualLLBC → Payload
  definedPrefix : ActualLLBC → CallableIdentity → Phase → List Entry → Prop

/-- Successful decoding into an actual semantic source, with exact retained-source
equality. This is a stated premise, not a source hash or a producer authentication. -/
def DecodeAdequate {ActualLLBC : Type} (model : CaptureModel ActualLLBC)
    (actualBytes : List UInt8) (program : PresentedLLBC) : Prop :=
  ∃ actual, model.decode actualBytes = some actual ∧ model.source actual = program.source

/-- Coverage preserves every observed entry, its order, receiver and inherited
phase. It says nothing about the Boolean summary and does not assume non-entry.
The presented dependency prefix may contain additional infeasible entries. -/
def PrefixEntryCoverage {ActualLLBC : Type} (model : CaptureModel ActualLLBC)
    (program : PresentedLLBC) (behavior : PrimitiveBehavior) : Prop :=
  ∀ actual, model.source actual = program.source →
    ∀ entries, model.definedPrefix actual program.scope.rootIdentity program.scope.phase entries →
      ∃ presented, ObservedPrefix program behavior presented ∧ entries.Sublist presented

def CapturedPrefix {ActualLLBC : Type} (model : CaptureModel ActualLLBC)
    (actualBytes : List UInt8) (root : CallableIdentity) (phase : Phase)
    (entries : List Entry) : Prop :=
  ∃ actual, model.decode actualBytes = some actual ∧ model.definedPrefix actual root phase entries

/-- The actual-byte conclusion is explicitly conditional on decoding, full prefix
coverage, and primitive adequacy. The service entry is excluded for every receiver. -/
theorem captured_no_entry {ActualLLBC : Type} (model : CaptureModel ActualLLBC)
    {actualBytes : List UInt8} {program : PresentedLLBC} {registry : PrimitiveRegistry}
    {certificate : SummaryCertificate} {behavior : PrimitiveBehavior}
    {exactRoot exactService : CallableIdentity} {exactPhase : Phase}
    (decoded : DecodeAdequate model actualBytes program)
    (coverage : PrefixEntryCoverage model program behavior)
    (adequate : PrimitiveAdequacy registry behavior)
    (accepted : (check program registry certificate).isOk = true)
    (rootBinding : program.scope.rootIdentity = exactRoot)
    (serviceBinding : program.scope.service = exactService)
    (phaseBinding : program.scope.phase = exactPhase)
    (zero : summary certificate program.scope.root = false) {entries : List Entry}
    (captured : CapturedPrefix model actualBytes exactRoot exactPhase entries) :
    ¬ Enter exactService exactPhase entries := by
  obtain ⟨actual, decodedActual, source⟩ := decoded
  obtain ⟨observedActual, decodedObserved, observed⟩ := captured
  have same : actual = observedActual := Option.some.inj (decodedActual.symm.trans decodedObserved)
  subst observedActual
  rw [← rootBinding, ← phaseBinding] at observed
  obtain ⟨presented, trace, included⟩ := coverage actual source entries observed
  have safe := check_no_entry accepted adequate zero trace
  intro entered
  obtain ⟨entry, member, identity, phase⟩ := entered
  apply safe
  exact ⟨entry, included.subset member, identity.trans serviceBinding.symm,
    phase.trans phaseBinding.symm⟩

end Minerva.Verification.Intuitif.OperationalCore

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Payload' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Payload

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Signature' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Signature

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.CallableIdentity' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.CallableIdentity

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Phase' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Phase

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Scope' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Scope

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.TypedOperand' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.TypedOperand

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.CallSite' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.CallSite

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.PrimitiveIdentity' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.PrimitiveIdentity

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Operation' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Operation

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.ExitKind' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.ExitKind

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Statement' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Statement

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Body' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Body

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Callable' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Callable

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.PresentedLLBC' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.PresentedLLBC

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.PrimitiveContract' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.PrimitiveContract

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.PrimitiveRegistry' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.PrimitiveRegistry

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.SummaryEntry' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.SummaryEntry

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.SummaryCertificate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.SummaryCertificate

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.summary' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.summary

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.ScopeValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.ScopeValid

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.CallableTableValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.CallableTableValid

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.RegistryValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.RegistryValid

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StructuredBodiesValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StructuredBodiesValid

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.SummaryValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.SummaryValid

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.PostFixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.PostFixed

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Reject' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Reject

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.CheckedCertificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.CheckedCertificate

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.check

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.PrimitiveAction' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.PrimitiveAction

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.PrimitiveBehavior' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.PrimitiveBehavior

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.PrimitiveAdequacy' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.PrimitiveAdequacy

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Entry' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Entry

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Transfer' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Transfer

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.LocalEntry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.LocalEntry

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.TerminalBoundary' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.TerminalBoundary

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.PresentedPrefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.PresentedPrefix

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.ObservedPrefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.ObservedPrefix

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Enter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Enter

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Hit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Hit

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.checked_prefix_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.checked_prefix_bound

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.checked_no_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.checked_no_entry

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.checkedOfAccepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.checkedOfAccepted

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.check_prefix_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.check_prefix_bound

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.check_no_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.check_no_entry

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.CaptureModel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.CaptureModel

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.DecodeAdequate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.DecodeAdequate

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.PrefixEntryCoverage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.PrefixEntryCoverage

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.CapturedPrefix' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.CapturedPrefix

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.captured_no_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.captured_no_entry

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.CallSite.validationView' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.CallSite.validationView

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Operation.validationView' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Operation.validationView

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.CallValid.of_validationViewEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.CallValid.of_validationViewEq

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.OperationValid.of_validationViewEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.OperationValid.of_validationViewEq

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Statement.validationView' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Statement.validationView

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementGood.of_validationViewEq' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementGood.of_validationViewEq

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.Statement.entryDependencies' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.Statement.entryDependencies

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementBound.of_entryDependenciesEq' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementBound.of_entryDependenciesEq

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.primitiveSignature' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.primitiveSignature

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.CallValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.CallValid

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.OperationValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.OperationValid

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.CallValid_of_member' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.CallValid_of_member

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.OperationValid_of_contract' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.OperationValid_of_contract

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementGood' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementGood

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementsGood' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementsGood

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementsGood.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementsGood.nil

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementsGood.cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementsGood.cons

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementGood.block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementGood.block

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementGood.switch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementGood.switch

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementGood.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementGood.loop

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementGood.call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementGood.call

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementGood.atom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementGood.atom

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementGood.break' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementGood.break

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementGood.continue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementGood.continue

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementGood.exit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementGood.exit

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.BodyGood' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.BodyGood

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.BodyGood.structured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.BodyGood.structured

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.BodyGood.opaque' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.BodyGood.opaque

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StructuredBodiesValid_of_bodyGood' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StructuredBodiesValid_of_bodyGood

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.PrimitiveBound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.PrimitiveBound

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementBound

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementsBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementsBound

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementsBound.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementsBound.nil

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementsBound.cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementsBound.cons

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementBound.block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementBound.block

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementBound.switch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementBound.switch

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementBound.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementBound.loop

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementBound.call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementBound.call

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementBound.atom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementBound.atom

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementBound.break' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementBound.break

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementBound.continue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementBound.continue

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.StatementBound.exit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.StatementBound.exit

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.BodyBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.BodyBound

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.BodyBound.structured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.BodyBound.structured

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.BodyBound.opaque' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.BodyBound.opaque

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.BodyBound.of_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.BodyBound.of_positive

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.PostFixed_of_bodyBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.PostFixed_of_bodyBound

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.RegistryValid.contract_eq_of_key_eq' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.RegistryValid.contract_eq_of_key_eq

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.PrimitiveBound_of_contract' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.PrimitiveBound_of_contract

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.instDecidableEqPayload' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.instDecidableEqPayload

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.instDecidableScopeValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.instDecidableScopeValid

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.instDecidableCallableTableValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.instDecidableCallableTableValid

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.instDecidableRegistryValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.instDecidableRegistryValid

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.instDecidableStructuredBodiesValid' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.instDecidableStructuredBodiesValid

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.instDecidableSummaryValid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.instDecidableSummaryValid

/-- info: 'Minerva.Verification.Intuitif.OperationalCore.instDecidablePostFixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalCore.instDecidablePostFixed

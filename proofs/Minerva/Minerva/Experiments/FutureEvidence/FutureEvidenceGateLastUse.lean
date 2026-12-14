import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceOrigin

/-!
# Last original receipt use in a finite open fragment

A backward summary follows the actual normal result of each let. Denial
recipients have a separate interface, including observations they may postpone
until after a subsequent grant. A closed summary determines one materialized
payload before any interaction. The interpreter takes only the representation
and the interaction. It neither checks nor consumes the summary.

The selected original slot is modeled separately from the framed records.
A nominal receipt coordinate in an environment is data. A captured reader is
an explicit original owner in the model and prevents replacement even if
unused. The proof models accessibility of the selected slot under matched
external choices. It does not account for unmodeled native roots or
physical deallocation. Grant and its commit form one transition.
-/

namespace Minerva.Experiments.FutureEvidence.GateSource.LastUse

open Origin (Anchor Endpoint)

inductive Access where
  | field (endpoint : Endpoint)
  | original
  deriving DecidableEq

abbrev Contact := Anchor × Access

structure Fields where
  first : Option Bool
  last : Option Bool

def Fields.read (fields : Fields) : Endpoint → Option Bool
  | .first => fields.first
  | .last => fields.last

/-- The saved fields are data. Neither the payload nor its reader closes over
the original backend. Frame entries denote separately available slots. -/
structure Backend where
  selected : Anchor
  original : Option Fields
  saved : Fields
  frame : List (Anchor × Fields)

def Backend.read (backend : Backend) (root : Anchor) (endpoint : Endpoint) : Option Bool :=
  if root = backend.selected then
    (backend.original.getD backend.saved).read endpoint
  else
    (backend.frame.lookup root).bind (·.read endpoint)

def Backend.live (backend : Backend) (root : Anchor) : Bool :=
  if root = backend.selected then backend.original.isSome else (backend.frame.lookup root).isSome

def Backend.detach (backend : Backend) (contacts : List Contact) : Backend :=
  let save := fun endpoint =>
    if (backend.selected, .field endpoint) ∈ contacts then backend.read backend.selected endpoint
    else none
  ⟨backend.selected, none, ⟨save .first, save .last⟩, backend.frame⟩

theorem Backend.detach_not_live (backend : Backend) (contacts : List Contact) :
    (backend.detach contacts).live backend.selected = false := by
  simp [Backend.detach, Backend.live]

private theorem Backend.detach_read (backend : Backend) {contacts : List Contact}
    {root : Anchor} {endpoint : Endpoint} (cover : (root, .field endpoint) ∈ contacts) :
    (backend.detach contacts).read root endpoint = backend.read root endpoint := by
  by_cases selected : root = backend.selected
  · subst root
    cases endpoint <;> simp [Backend.detach, Backend.read, Fields.read, cover]
  · simp [Backend.detach, Backend.read, selected]

private theorem Backend.detach_live_other (backend : Backend) (contacts : List Contact)
    {root : Anchor} (other : root ≠ backend.selected) :
    (backend.detach contacts).live root = backend.live root := by
  simp [Backend.detach, Backend.live, other]

inductive Ty where
  | bit
  | receipt
  | reader
  | child (ty : Ty)
  deriving DecidableEq

inductive Reader where
  | copied (bit : Bool)
  | captured (root : Anchor)
  deriving DecidableEq

/-- A nominal receipt identifier is a logical coordinate. Original access
through that coordinate requires a live backend entry. A captured reader
additionally carries a persistent original-access obligation. -/
abbrev Ty.Value : Ty → Type
  | .bit => Bool
  | .receipt => Anchor
  | .reader => Reader
  | .child inner => inner.Value

inductive Ref : List Ty → Ty → Type where
  | here {context : List Ty} {ty : Ty} : Ref (ty :: context) ty
  | there {context : List Ty} {ty other : Ty} : Ref context ty → Ref (other :: context) ty
  deriving DecidableEq

inductive Env : List Ty → Type where
  | empty : Env []
  | cons {context : List Ty} {ty : Ty} : ty.Value → Env context → Env (ty :: context)

def Ty.captures : (ty : Ty) → ty.Value → List Anchor
  | .bit, _ | .receipt, _ | .reader, .copied _ => []
  | .reader, .captured root => [root]
  | .child inner, value => inner.captures value

def Env.captures {context : List Ty} : Env context → List Anchor
  | .empty => []
  | @Env.cons _ ty value rest => ty.captures value ++ rest.captures

def Ref.lookup {context : List Ty} {ty : Ty} (ref : Ref context ty) : Env context → ty.Value :=
  match ref with
  | .here => fun | .cons value _ => value
  | .there ref => fun | .cons _ tail => ref.lookup tail

/-- Child paths are type indexed. A public origin test uses a detached nominal
token, whereas a borrow explicitly requests the live original slot. -/
inductive Path : Ty → Type where
  | bit : Path .bit
  | field (endpoint : Endpoint) : Path .receipt
  | borrow : Path .receipt
  | sameOrigin (anchor : Anchor) : Path .receipt
  | onOrigin (anchor : Anchor) (matching different : Path .receipt) : Path .receipt
  | read : Path .reader
  | child {ty : Ty} : Path ty → Path (.child ty)
  deriving DecidableEq

def Path.inside {ty : Ty} : Path (.child ty) → Path ty
  | .child path => path

inductive Answer where
  | bit (value : Bool)
  | original (root : Anchor)
  deriving DecidableEq

def Path.observe (backend : Backend) : {ty : Ty} → Path ty → ty.Value → Option Answer
  | .bit, .bit, value => some (.bit value)
  | .receipt, .field endpoint, root => (backend.read root endpoint).map .bit
  | .receipt, .borrow, root =>
    if backend.live root then some (.original root) else none
  | .receipt, .sameOrigin anchor, root => some (.bit (decide (root = anchor)))
  | .receipt, .onOrigin anchor matching different, root =>
    if root = anchor then matching.observe backend root else different.observe backend root
  | .reader, .read, .copied value => some (.bit value)
  | .reader, .read, .captured root =>
    if backend.live root then (backend.read root .first).map .bit else none
  | .child _, .child path, value => path.observe backend value

def Path.contacts : {ty : Ty} → Path ty → ty.Value → List Contact
  | .bit, .bit, _ => []
  | .receipt, .field endpoint, root => [(root, .field endpoint)]
  | .receipt, .borrow, root => [(root, .original)]
  | .receipt, .sameOrigin _, _ => []
  | .receipt, .onOrigin anchor matching different, root =>
    if root = anchor then matching.contacts root else different.contacts root
  | .reader, .read, .copied _ => []
  | .reader, .read, .captured root => [(root, .original), (root, .field .first)]
  | .child _, .child path, value => path.contacts value

private theorem Path.observe_eq_of_contacts {left right : Backend} {ty : Ty} (path : Path ty)
    (value : ty.Value)
    (fields : ∀ root endpoint, (root, .field endpoint) ∈ path.contacts value →
      left.read root endpoint = right.read root endpoint)
    (originals : ∀ root, (root, .original) ∈ path.contacts value →
      left.live root = right.live root) :
    path.observe left value = path.observe right value := by
  induction path with
  | bit => rfl
  | field endpoint => simp [Path.observe, fields value endpoint (by simp [Path.contacts])]
  | borrow => simp [Path.observe, originals value (by simp [Path.contacts])]
  | sameOrigin => rfl
  | onOrigin anchor matching different matchingIH differentIH =>
    by_cases same : value = anchor
    · simpa only [Path.observe, same, if_true] using
        matchingIH value (by simpa only [Path.contacts, same, if_true] using fields)
          (by simpa only [Path.contacts, same, if_true] using originals)
    · simpa only [Path.observe, same, if_false] using
        differentIH value (by simpa only [Path.contacts, same, if_false] using fields)
          (by simpa only [Path.contacts, same, if_false] using originals)
  | read =>
    cases value with
    | copied => rfl
    | captured root =>
      simp [Path.observe, originals root (by simp [Path.contacts]),
        fields root .first (by simp [Path.contacts])]
  | child _ ih => exact ih value fields originals

structure Demand (context : List Ty) where
  ty : Ty
  ref : Ref context ty
  path : Path ty
  deriving DecidableEq

def Demand.head {context : List Ty} {ty : Ty} : Demand (ty :: context) → Option (Path ty)
  | ⟨_, .here, path⟩ => some path
  | ⟨_, .there _, _⟩ => none

def Demand.tail {context : List Ty} {ty : Ty} : Demand (ty :: context) → Option (Demand context)
  | ⟨_, .here, _⟩ => none
  | ⟨sort, .there ref, path⟩ => some ⟨sort, ref, path⟩

def Demand.contacts {context : List Ty} (env : Env context) (demands : List (Demand context)) :
    List Contact :=
  demands.flatMap fun demand => demand.path.contacts (demand.ref.lookup env)

def Path.Agrees {ty : Ty} (left right : Backend) (paths : List (Path ty)) (value : ty.Value) : Prop :=
  ∀ path ∈ paths, path.observe left value = path.observe right value

def Demand.Agrees {context : List Ty} (left right : Backend) (env : Env context)
    (demands : List (Demand context)) : Prop :=
  ∀ demand ∈ demands, demand.path.observe left (demand.ref.lookup env) =
    demand.path.observe right (demand.ref.lookup env)

private theorem Demand.agrees_cons {context : List Ty} {ty : Ty} {left right : Backend} {env : Env context}
    {value : ty.Value} {demands : List (Demand (ty :: context))}
    (head : Path.Agrees left right (demands.filterMap Demand.head).eraseDups value)
    (tail : Demand.Agrees left right env (demands.filterMap Demand.tail)) :
    Demand.Agrees left right (.cons value env) demands := by
  intro demand member
  rcases demand with ⟨sort, ref, path⟩
  cases ref with
  | here => exact head path (List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, member, rfl⟩))
  | there ref => exact tail ⟨sort, ref, path⟩ (List.mem_filterMap.mpr ⟨_, member, rfl⟩)

theorem Demand.agrees_detach {context : List Ty} (backend : Backend) (env : Env context)
    (demands : List (Demand context))
    (safe : (backend.selected, .original) ∉ Demand.contacts env demands) :
    Demand.Agrees backend (backend.detach (Demand.contacts env demands)) env demands := by
  intro demand member
  have covered (contact : Contact)
      (localMember : contact ∈ demand.path.contacts (demand.ref.lookup env)) :
      contact ∈ Demand.contacts env demands :=
    List.mem_flatMap.mpr ⟨demand, member, localMember⟩
  apply Path.observe_eq_of_contacts
  · intro root endpoint use
    exact (backend.detach_read (covered _ use)).symm
  · intro root use
    apply (backend.detach_live_other _ _).symm
    intro same
    subst root
    exact safe (covered _ use)

inductive Expr (context : List Ty) : Ty → Type where
  | var {ty : Ty} : Ref context ty → Expr context ty
  | bit : Bool → Expr context .bit
  | project : Endpoint → Expr context .receipt → Expr context .bit
  | child {ty : Ty} : Expr context ty → Expr context (.child ty)
  | copied : Expr context .bit → Expr context .reader
  | captured : Expr context .receipt → Expr context .reader

def Expr.eval {context : List Ty} (backend : Backend) (env : Env context) :
    {ty : Ty} → Expr context ty → Option ty.Value
  | _, .var ref => some (ref.lookup env)
  | _, .bit value => some value
  | _, .project endpoint receipt => (receipt.eval backend env).bind (backend.read · endpoint)
  | _, .child expression => expression.eval backend env
  | _, .copied expression => (expression.eval backend env).map Reader.copied
  | _, .captured expression => (expression.eval backend env).bind fun root =>
    if backend.live root then some (.captured root) else none

/-- Pullback includes eager reads and original capture even when a consumer
never examines the result. Capture conservatively includes its first-field
contact regardless of the caller's reader path. -/
def Expr.requires {context : List Ty} : {ty : Ty} → Expr context ty → List (Path ty) → List (Demand context)
  | _, .var ref, paths => paths.map (fun path => ⟨_, ref, path⟩)
  | _, .bit _, _ => []
  | _, .project endpoint receipt, _ => receipt.requires [.field endpoint]
  | _, .child expression, paths => expression.requires (paths.map Path.inside)
  | _, .copied expression, _ => expression.requires []
  | _, .captured expression, _ => expression.requires [.borrow, .field .first]

structure ResultsAgree {ty : Ty} (left right : Backend) (paths : List (Path ty))
    (result other : Option ty.Value) : Prop where
  equal : result = other
  observes : ∀ value, result = some value → Path.Agrees left right paths value

private theorem borrow_live_eq {left right : Backend} {root : Anchor}
    (equal : Path.observe (ty := .receipt) left .borrow root =
      Path.observe (ty := .receipt) right .borrow root) :
    left.live root = right.live root := by
  cases hl : left.live root <;> cases hr : right.live root <;> simp_all [Path.observe]

private theorem field_eq {left right : Backend} {root : Anchor} {endpoint : Endpoint}
    (equal : Path.observe (ty := .receipt) left (.field endpoint) root =
      Path.observe (ty := .receipt) right (.field endpoint) root) :
    left.read root endpoint = right.read root endpoint := by
  cases hl : left.read root endpoint <;> cases hr : right.read root endpoint <;>
    simp_all [Path.observe]

theorem Expr.eval_agrees {context : List Ty} {ty : Ty} {left right : Backend} {env : Env context}
    (expr : Expr context ty) (paths : List (Path ty))
    (supported : Demand.Agrees left right env (expr.requires paths)) :
    ResultsAgree left right paths (expr.eval left env) (expr.eval right env) := by
  induction expr with
  | var ref =>
    refine ⟨rfl, ?_⟩
    intro value result path member
    cases Option.some.inj result
    exact supported ⟨_, ref, path⟩ (List.mem_map.mpr ⟨path, member, rfl⟩)
  | bit bit =>
    exact ⟨rfl, fun _ _ path _ => by cases path; rfl⟩
  | project endpoint receipt ih =>
    have agree := ih [.field endpoint] supported
    refine ⟨?_, fun _ _ path _ => by cases path; rfl⟩
    rw [Expr.eval, Expr.eval, ← agree.equal]
    cases found : receipt.eval left env with
    | none => rfl
    | some root => exact field_eq (agree.observes root found (.field endpoint) (by simp))
  | child expr ih =>
    have agree := ih (paths.map Path.inside) supported
    refine ⟨agree.equal, ?_⟩
    intro value result path member
    cases path with
    | child path =>
      exact agree.observes value result path (List.mem_map.mpr ⟨.child path, member, rfl⟩)
  | copied expr ih =>
    have agree := ih [] supported
    refine ⟨congrArg (Option.map Reader.copied) agree.equal, ?_⟩
    intro value result path _
    cases path
    cases found : expr.eval left env with
    | none => simp [Expr.eval, found] at result
    | some bit =>
      have same : Reader.copied bit = value := by
        simpa only [Expr.eval, found, Option.map_some, Option.some.injEq] using result
      subst value
      rfl
  | captured receipt ih =>
    have agree := ih [.borrow, .field .first] supported
    cases found : receipt.eval left env with
    | none =>
      have other := agree.equal.symm.trans found
      exact ⟨by simp [Expr.eval, found, other], fun _ result => by
        simp [Expr.eval, found] at result⟩
    | some root =>
      have other := agree.equal.symm.trans found
      have live := borrow_live_eq (agree.observes root found .borrow (by simp))
      have read := field_eq (agree.observes root found (.field .first) (by simp))
      refine ⟨by simp [Expr.eval, found, other, live], ?_⟩
      intro value result path _
      cases path
      cases active : left.live root with
      | false => simp [Expr.eval, found, active] at result
      | true =>
        have same : Reader.captured root = value := by
          simpa only [Expr.eval, found, Option.bind_some, active, Bool.true_eq, if_true,
            Option.some.injEq] using result
        subst value
        simp [Path.observe, live, read]

/-- A reservation node has a denial value and a grant continuation. Normal
results successively enter let bodies; intermediate denial results go directly
to their declared recipient. Authority is independent of historical roots in
this fragment. -/
inductive Code : List Ty → Ty → Ty → Type where
  | pure {context : List Ty} {result denial : Ty} : Expr context result → Code context result denial
  | letReturn {context : List Ty} {producer result denial : Ty} :
      Code context producer denial → Code (producer :: context) result denial → Code context result denial
  | choose {context : List Ty} {result denial : Ty} :
      Expr context .bit → Code context result denial → Code context result denial → Code context result denial
  | request {context : List Ty} {result denial : Ty} :
      Expr context .bit → Expr context denial → Code context result denial → Code context result denial

/-- Keep one copy of each exact typed demand at every join, before an alias
can carry the same path back across another let. -/
def Code.requires {context : List Ty} {result denial : Ty} (code : Code context result denial)
    (returned : List (Path result)) (denied : List (Path denial)) : List (Demand context) :=
  match code with
  | .pure expr => (expr.requires returned).eraseDups
  | .letReturn producer body =>
    let bodyNeeds := body.requires returned denied
    let resultNeeds := (bodyNeeds.filterMap Demand.head).eraseDups
    (bodyNeeds.filterMap Demand.tail ++ producer.requires resultNeeds denied).eraseDups
  | .choose test yes no =>
    (test.requires [] ++ yes.requires returned denied ++ no.requires returned denied).eraseDups
  | .request operand reply grant =>
    (operand.requires [] ++ reply.requires denied ++ grant.requires returned denied).eraseDups

inductive Run (result denial : Ty) where
  | failed
  | done (value : result.Value)
  | pending (operand : Bool) (denied : Option denial.Value) (granted : Run result denial)

def Run.thenDo {producer result denial : Ty} (body : producer.Value → Run result denial) :
    Run producer denial → Run result denial
  | .failed => .failed
  | .done value => body value
  | .pending operand denied grant => .pending operand denied (thenDo body grant)

def Code.run {context : List Ty} {result denial : Ty} (code : Code context result denial)
    (backend : Backend) (env : Env context) : Run result denial :=
  match code with
  | .pure expr =>
    match expr.eval backend env with
    | none => .failed
    | some value => .done value
  | .letReturn producer body =>
    (producer.run backend env).thenDo fun value => body.run backend (.cons value env)
  | .choose test yes no =>
    match test.eval backend env with
    | none => .failed
    | some true => yes.run backend env
    | some false => no.run backend env
  | .request operand reply grant =>
    match operand.eval backend env with
    | none => .failed
    | some bit => .pending bit (reply.eval backend env) (grant.run backend env)

inductive Run.Agrees {result denial : Ty} (left right : Backend)
    (returned : List (Path result)) (denied : List (Path denial)) :
    Run result denial → Run result denial → Prop where
  | failed : Agrees left right returned denied .failed .failed
  | done (value : result.Value) :
      Path.Agrees left right returned value → Agrees left right returned denied (.done value) (.done value)
  | pending (operand : Bool) {reply otherReply : Option denial.Value}
      {grant otherGrant : Run result denial}
      (replyAgrees : ResultsAgree left right denied reply otherReply)
      (grantAgrees : Agrees left right returned denied grant otherGrant) :
      Agrees left right returned denied (.pending operand reply grant) (.pending operand otherReply otherGrant)

private theorem Run.Agrees.thenDo {producer result denial : Ty} {left right : Backend}
    {produced : List (Path producer)} {returned : List (Path result)} {denied : List (Path denial)}
    {run other : Run producer denial}
    {body otherBody : producer.Value → Run result denial}
    (first : Run.Agrees left right produced denied run other)
    (next : ∀ value, Path.Agrees left right produced value →
      Run.Agrees left right returned denied (body value) (otherBody value)) :
    Run.Agrees left right returned denied (run.thenDo body) (other.thenDo otherBody) := by
  induction first with
  | failed => exact .failed
  | done value agrees => exact next value agrees
  | pending operand reply _ ih => exact .pending operand reply ih

private theorem Demand.Agrees.of_eraseDups {context : List Ty} {left right : Backend}
    {env : Env context} {demands : List (Demand context)}
    (all : Demand.Agrees left right env demands.eraseDups) :
    Demand.Agrees left right env demands :=
  fun demand member => all demand (List.mem_eraseDups.mpr member)

private theorem Demand.Agrees.append_left {context : List Ty} {left right : Backend} {env : Env context}
    {xs ys : List (Demand context)} (all : Demand.Agrees left right env (xs ++ ys)) :
    Demand.Agrees left right env xs :=
  fun demand member => all demand (List.mem_append_left _ member)

private theorem Demand.Agrees.append_right {context : List Ty} {left right : Backend} {env : Env context}
    {xs ys : List (Demand context)} (all : Demand.Agrees left right env (xs ++ ys)) :
    Demand.Agrees left right env ys :=
  fun demand member => all demand (List.mem_append_right _ member)

/-- Every closing environment is allowed. A let only calls its body proof
at the actual returned value. The proof for a pending producer preserves
its denial recipient without running the successful body. -/
theorem Code.run_agrees {context : List Ty} {result denial : Ty} (code : Code context result denial)
    {left right : Backend} (env : Env context) (returned : List (Path result))
    (denied : List (Path denial))
    (supported : Demand.Agrees left right env (code.requires returned denied)) :
    Run.Agrees left right returned denied (code.run left env) (code.run right env) := by
  induction code with
  | pure expr =>
    have equal := expr.eval_agrees returned supported.of_eraseDups
    simp only [Code.run, ← equal.equal]
    cases found : expr.eval left env with
    | none => exact .failed
    | some value => exact .done value (equal.observes value found)
  | letReturn producer body producerIH bodyIH =>
    have members := supported.of_eraseDups
    apply (producerIH env _ denied members.append_right).thenDo
    intro value observed
    exact bodyIH (.cons value env) returned denied (Demand.agrees_cons observed members.append_left)
  | choose test yes no yesIH noIH =>
    have members := supported.of_eraseDups
    have equal := (test.eval_agrees [] members.append_left.append_left).equal
    simp only [Code.run, ← equal]
    cases found : test.eval left env with
    | none => exact .failed
    | some bit =>
      cases bit
      · exact noIH env returned denied members.append_right
      · exact yesIH env returned denied members.append_left.append_right
  | request operand reply grant grantIH =>
    have members := supported.of_eraseDups
    have equal := (operand.eval_agrees [] members.append_left.append_left).equal
    simp only [Code.run, ← equal]
    cases found : operand.eval left env with
    | none => exact .failed
    | some bit =>
      exact .pending bit (reply.eval_agrees denied members.append_left.append_right)
        (grantIH env returned denied members.append_right)

/-- The client may inspect the most recent delivered denial reply. A grant or
a denial without a reply leaves that value in place. The events record denials
and answers to explicit reads. A finite interaction can issue arbitrarily many
denials before exposing the grant continuation. -/
inductive Interaction (result denial : Ty) where
  | stop
  | abandon
  | deny (later : Interaction result denial)
  | grant (later : Interaction result denial)
  | denialRead (path : Path denial) (later : Interaction result denial)
  | resultRead (path : Path result) (later : Interaction result denial)

def Interaction.Allowed {result denial : Ty} (returned : List (Path result))
    (denied : List (Path denial)) : Interaction result denial → Prop
  | .stop | .abandon => True
  | .deny later | .grant later => later.Allowed returned denied
  | .denialRead path later => path ∈ denied ∧ later.Allowed returned denied
  | .resultRead path later => path ∈ returned ∧ later.Allowed returned denied

inductive Event where
  | denial
  | commit (operand : Bool)
  | abandon
  | denialAnswer (answer : Answer)
  | resultAnswer (answer : Answer)
  deriving DecidableEq

inductive Terminal where
  | stopped
  | abandoned
  | computationFailed
  | illegalAction
  | missingReply
  | unavailableRead
  deriving DecidableEq

structure Trace where
  events : List Event
  terminal : Terminal
  deriving DecidableEq

def Trace.prepend (event : Event) (trace : Trace) : Trace :=
  ⟨event :: trace.events, trace.terminal⟩

/-- A phase-incompatible action is illegal. A denial query without a saved
reply fails separately from an unavailable field or borrow. A saved reply may
still be examined independently of the current run. An already failed
computation reports its failure when the client stops or contacts its run.
Any successful earlier action remains in the observed prefix. -/
def Interaction.play {result denial : Ty} (backend : Backend) :
    Interaction result denial → Run result denial → Option denial.Value → Trace
  | .stop, .failed, _ => ⟨[], .computationFailed⟩
  | .stop, _, _ => ⟨[], .stopped⟩
  | .abandon, .pending .., _ => ⟨[.abandon], .abandoned⟩
  | .deny later, current@(.pending _ reply _), saved =>
    (later.play backend current (reply.orElse fun () => saved)).prepend .denial
  | .grant later, .pending operand _ next, saved =>
    (later.play backend next saved).prepend (.commit operand)
  | .denialRead _ _, _, none => ⟨[], .missingReply⟩
  | .denialRead path later, current, some reply =>
    match path.observe backend reply with
    | none => ⟨[], .unavailableRead⟩
    | some answer => (later.play backend current (some reply)).prepend (.denialAnswer answer)
  | .resultRead path later, current@(.done value), saved =>
    match path.observe backend value with
    | none => ⟨[], .unavailableRead⟩
    | some answer => (later.play backend current saved).prepend (.resultAnswer answer)
  | _, .failed, _ => ⟨[], .computationFailed⟩
  | _, _, _ => ⟨[], .illegalAction⟩

private theorem ResultsAgree.orElse {ty : Ty} {left right : Backend} {paths : List (Path ty)}
    {reply otherReply saved otherSaved : Option ty.Value}
    (delivered : ResultsAgree left right paths reply otherReply)
    (previous : ResultsAgree left right paths saved otherSaved) :
    ResultsAgree left right paths (reply.orElse fun () => saved)
      (otherReply.orElse fun () => otherSaved) := by
  rw [← delivered.equal]
  cases reply with
  | none => exact previous
  | some value => exact ⟨rfl, delivered.observes⟩

theorem Interaction.play_agrees {result denial : Ty} {left right : Backend}
    {returned : List (Path result)} {denied : List (Path denial)}
    (client : Interaction result denial) (allowed : client.Allowed returned denied)
    {source target : Run result denial} (related : Run.Agrees left right returned denied source target)
    {saved other : Option denial.Value} (savedAgrees : ResultsAgree left right denied saved other) :
    client.play left source saved = client.play right target other := by
  induction client generalizing source target saved other with
  | stop | abandon => cases related <;> rfl
  | deny later ih =>
    cases related with
    | failed | done => rfl
    | pending operand reply grant =>
      simp only [Interaction.play]
      rw [ih allowed (.pending operand reply grant) (reply.orElse savedAgrees)]
  | grant later ih =>
    cases related with
    | failed | done => rfl
    | pending operand _ grant =>
      simp only [Interaction.play]
      rw [ih allowed grant savedAgrees]
  | denialRead path later ih =>
    change path ∈ denied ∧ later.Allowed returned denied at allowed
    have suffix := ih allowed.2 related savedAgrees
    rw [← savedAgrees.equal] at suffix ⊢
    cases reply : saved with
    | none => rfl
    | some value =>
      have observed := savedAgrees.observes value reply path allowed.1
      rw [reply] at suffix
      simp [Interaction.play, observed, suffix]
  | resultRead path later ih =>
    change path ∈ returned ∧ later.Allowed returned denied at allowed
    cases related with
    | failed | pending => rfl
    | done value observed =>
      simp only [Interaction.play]
      rw [observed path allowed.1, ih allowed.2 (.done value observed) savedAgrees]

def Code.contacts {context : List Ty} {result denial : Ty} (code : Code context result denial)
    (env : Env context) (returned : List (Path result)) (denied : List (Path denial)) :
    List Contact :=
  Demand.contacts env (code.requires returned denied)

/-- Certification only admits selected-slot replacement when no original
contact reaches that slot after closure. Certification precedes any denial
reply saved by the client. The declared interfaces cover future results and
denial replies, including observations delayed across retries. -/
def Code.materialize {context : List Ty} {result denial : Ty} (code : Code context result denial)
    (backend : Backend) (env : Env context) (returned : List (Path result))
    (denied : List (Path denial)) : Option Backend :=
  let needed := code.contacts env returned denied
  if (backend.selected, .original) ∈ needed ∨ backend.selected ∈ env.captures then none
  else some (backend.detach needed)

theorem Code.materialize_sound {context : List Ty} {result denial : Ty} (code : Code context result denial)
    (backend : Backend) (env : Env context) (returned : List (Path result))
    (denied : List (Path denial)) {detached : Backend}
    (materialized : code.materialize backend env returned denied = some detached) :
    detached.live backend.selected = false ∧ backend.selected ∉ env.captures ∧
      ∀ client : Interaction result denial, client.Allowed returned denied →
        client.play backend (code.run backend env) none =
          client.play detached (code.run detached env) none := by
  simp only [Code.materialize] at materialized
  split at materialized
  · contradiction
  · rename_i safe
    cases Option.some.inj materialized
    refine ⟨backend.detach_not_live _, fun owns => safe (.inr owns), fun client admitted => ?_⟩
    have run := code.run_agrees env returned denied
      (Demand.agrees_detach backend env _ fun needed => safe (.inl needed))
    exact client.play_agrees admitted run ⟨rfl, by simp⟩

end Minerva.Experiments.FutureEvidence.GateSource.LastUse

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Backend.detach_not_live' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Backend.detach_not_live

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Demand.agrees_detach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Demand.agrees_detach

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Expr.eval_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Expr.eval_agrees

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Code.run_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Code.run_agrees

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Interaction.play_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Interaction.play_agrees

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Code.materialize_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Code.materialize_sound

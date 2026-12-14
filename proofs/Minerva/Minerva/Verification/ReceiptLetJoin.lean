import Minerva.Verification.Issy.SharedBoundsFollowup
import Minerva.Verification.Issy.RollbackContracts
import Minerva.Verification.Vave.ReceiptIndexedBind

/-!
# Two read-only arms of one receipt-indexed let

The protected index identifies an issuance. A middle also has duplicable
context data. Each read returns a value in a fibre over the protected index.
A context map acts covariantly on middles and contravariantly on read syntax.
-/

namespace Minerva.Verification.ReceiptLetJoin

open Aeneas Aeneas.Std

/-- Pure field operations are total on their declared receipt fibres.
A branch or an unavailable read may restrict the domain of an arm. -/
inductive Read (I D : Type) : (I → Type) → Type 1 where
  | field {A : I → Type} (get : (i : I) → A i) : Read I D A
  | data : Read I D (fun _ => D)
  | map {A B : I → Type} (f : (i : I) → A i → B i) (arg : Read I D A) : Read I D B
  | branch {A : I → Type} (test : Read I D (fun _ => Bool))
      (yes no : Read I D A) : Read I D A
  | absent {A : I → Type} : Read I D A

variable {I D E F : Type} {A B : I → Type}

def Read.eval : {A : I → Type} → Read I D A → (i : I) → D → Option (A i)
  | _, .field get, i, _ => some (get i)
  | _, .data, _, d => some d
  | _, .map f arg, i, d => (arg.eval i d).map (f i)
  | _, .branch test yes no, i, d =>
    (test.eval i d).bind fun b => if b then yes.eval i d else no.eval i d
  | _, .absent, _, _ => none

def Read.subst (f : D → E) : {A : I → Type} → Read I E A → Read I D A
  | _, .field get => .field get
  | _, .data => .map (fun _ => f) .data
  | _, .map op arg => .map op (arg.subst f)
  | _, .branch test yes no => .branch (test.subst f) (yes.subst f) (no.subst f)
  | _, .absent => .absent

theorem Read.eval_subst (f : D → E) (t : Read I E A) (i : I) (d : D) :
    (t.subst f).eval i d = t.eval i (f d) := by
  induction t <;> simp_all [Read.eval, Read.subst]

structure Query (I D : Type) (A B : I → Type) where
  left : Read I D A
  right : Read I D B
  qualify : Read I D (fun i => A i → B i → Bool)

/-- Both arms and the joint qualification read the same lexical middle. -/
def Query.run (q : Query I D A B) (i : I) (d : D) : Option (A i × B i) := do
  let a ← q.left.eval i d
  let b ← q.right.eval i d
  let check ← q.qualify.eval i d
  if check a b then some (a, b) else none

def Query.Eligible (q : Query I D A B) (i : I) (d : D) (a : A i) (b : B i) : Prop :=
  ∃ check, q.qualify.eval i d = some check ∧ check a b = true

theorem Query.run_iff (q : Query I D A B) (i : I) (d : D) (a : A i) (b : B i) :
    q.run i d = some (a, b) ↔
      q.left.eval i d = some a ∧ q.right.eval i d = some b ∧ q.Eligible i d a b := by
  constructor
  · intro success
    cases l : q.left.eval i d with
    | none => simp [run, l] at success
    | some x =>
      cases r : q.right.eval i d with
      | none => simp [run, l, r] at success
      | some y =>
        cases c : q.qualify.eval i d with
        | none => simp [run, l, r, c] at success
        | some check =>
          cases h : check x y with
          | false => simp [run, l, r, c, h] at success
          | true =>
            have pair : (x, y) = (a, b) := by simpa [run, l, r, c, h] using success
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
            exact ⟨rfl, rfl, check, c, h⟩
  · rintro ⟨l, r, check, c, h⟩
    simp [run, l, r, c, h]

def Query.subst (f : D → E) (q : Query I E A B) : Query I D A B :=
  ⟨q.left.subst f, q.right.subst f, q.qualify.subst f⟩

theorem Query.run_subst (f : D → E) (q : Query I E A B) (i : I) (d : D) :
    (q.subst f).run i d = q.run i (f d) := by
  simp only [run, subst, Read.eval_subst]

/-- A single producer evaluation supplies the protected index to both arms.
The returned package retains it even if all exposed fields happen to agree. -/
def dependentLet (producer : Result I) (q : Query I D A B) (d : D) :
    Result (Option (Σ i, A i × B i)) := do
  let i ← producer
  .ok ((q.run i d).map (Sigma.mk i))

theorem dependentLet_subst (producer : Result I) (f : D → E) (q : Query I E A B) (d : D) :
    dependentLet producer (q.subst f) d = dependentLet producer q (f d) := by
  cases producer <;> simp [dependentLet, Query.run_subst, bind_tc_ok]

theorem dependentLet_identity (producer : Result I) (q : Query I D A B) (d : D) :
    dependentLet producer (q.subst id) d = dependentLet producer q d :=
  dependentLet_subst producer id q d

theorem dependentLet_comp (producer : Result I) (f : D → E) (g : E → F)
    (q : Query I F A B) (d : D) :
    dependentLet producer ((q.subst g).subst f) d =
      dependentLet producer (q.subst (g ∘ f)) d := by
  rw [dependentLet_subst, dependentLet_subst, dependentLet_subst]
  rfl

/-- An independently transported arm can use any produced source preimage. -/
def ArmImage (f : D → E) (produced : I → D → Prop) (t : Read I D A)
    (i : I) (e : E) (a : A i) : Prop :=
  ∃ d, produced i d ∧ f d = e ∧ t.eval i d = some a

/-- The image experiment joins independently transported arms at one target
middle and applies the qualification declared at that target. -/
def ImageJoin (f : D → E) (produced : I → D → Prop) (q : Query I D A B)
    (target : Query I E A B) (i : I) (e : E) (a : A i) (b : B i) : Prop :=
  ArmImage f produced q.left i e a ∧ ArmImage f produced q.right i e b ∧
    target.Eligible i e a b

/-- An original legal triple carries a single produced middle for both reads. -/
def JointImage (f : D → E) (produced : I → D → Prop) (q : Query I D A B)
    (i : I) (e : E) (a : A i) (b : B i) : Prop :=
  ∃ d, produced i d ∧ f d = e ∧ q.run i d = some (a, b)

theorem forward {f : D → E} {produced : I → D → Prop} {q : Query I D A B}
    {target : Query I E A B}
    (preserve : ∀ i d a b, produced i d → q.Eligible i d a b → target.Eligible i (f d) a b)
    {i e a b} (joined : JointImage f produced q i e a b) :
    ImageJoin f produced q target i e a b := by
  obtain ⟨d, hd, rfl, run⟩ := joined
  obtain ⟨left, right, eligible⟩ := (q.run_iff i d a b).mp run
  exact ⟨⟨d, hd, rfl, left⟩, ⟨d, hd, rfl, right⟩, preserve i d a b hd eligible⟩

/-- The chosen left witness works when the right read is constant on its
produced context fibre and the target qualification reflects at this middle. -/
theorem common_lift {f : D → E} {produced : I → D → Prop} {q : Query I D A B}
    {target : Query I E A B}
    (rightStable : ∀ i d d', produced i d → produced i d' → f d = f d' →
      q.right.eval i d = q.right.eval i d')
    (reflects : ∀ i d a b, produced i d → q.left.eval i d = some a →
      q.right.eval i d = some b → target.Eligible i (f d) a b → q.Eligible i d a b)
    {i e a b} (joined : ImageJoin f produced q target i e a b) :
    JointImage f produced q i e a b := by
  obtain ⟨⟨d, hd, rfl, left⟩, ⟨d', hd', same, right⟩, eligible⟩ := joined
  have rightAt := (rightStable i d d' hd hd' same.symm).trans right
  exact ⟨d, hd, rfl, (q.run_iff ..).mpr ⟨left, rightAt, reflects i d a b hd left rightAt eligible⟩⟩

/-- The grammar derives both directions for any pure substitution of
duplicable data. The original receipt and both of its row fibres stay fixed. -/
theorem substitution_exact (f : D → E) (produced : I → D → Prop) (q : Query I E A B)
    (i : I) (e : E) (a : A i) (b : B i) :
    JointImage f produced (q.subst f) i e a b ↔
      ImageJoin f produced (q.subst f) q i e a b := by
  constructor
  · apply forward
    intro i d a b _ src
    simpa only [Query.Eligible, Query.subst, Read.eval_subst] using src
  · apply common_lift
    · intro i d d' _ _ same
      simp only [Query.subst, Read.eval_subst, same]
    · intro i d a b _ _ _ tgt
      simpa only [Query.Eligible, Query.subst, Read.eval_subst] using tgt

/-- Replay at the caller's chosen original middle. The other arm may supply
a different preimage. Only its typed result is transported to the chosen one. -/
def recover (f : D → E) (produced : I → D → Prop) (q : Query I E A B)
    (i : I) (e : E) (a : A i) (b : B i)
    (left : { d // produced i d ∧ f d = e ∧ (q.left.subst f).eval i d = some a })
    (right : ArmImage f produced (q.right.subst f) i e b) (allowed : q.Eligible i e a b) :
    { d // produced i d ∧ f d = e ∧ (q.subst f).run i d = some (a, b) } :=
  ⟨left.val, left.property.1, left.property.2.1, by
    obtain ⟨d, _, atTarget, read⟩ := right
    have leftRead := left.property.2.2
    rw [Read.eval_subst, left.property.2.1] at leftRead
    rw [Read.eval_subst, atTarget] at read
    rw [Query.run_subst, left.property.2.1]
    exact (q.run_iff ..).mpr ⟨leftRead, read, allowed⟩⟩

/-- With the caller's chosen preimage, direct and successive substitutions
replay the same original occurrence, duplicable data and two dependent rows. -/
theorem recover_comp (f : D → E) (g : E → F) (p : I → D → Prop) (q : Query I F A B)
    (i : I) (z : F) (a : A i) (b : B i)
    (left : { d // p i d ∧ (g ∘ f) d = z ∧ (q.left.subst (g ∘ f)).eval i d = some a })
    (right : ArmImage (g ∘ f) p (q.right.subst (g ∘ f)) i z b) (allowed : q.Eligible i z a b) :
    let saved := recover (g ∘ f) p q i z a b left right allowed
    saved.val = left.val ∧ ((q.subst g).subst f).run i saved.val = some (a, b) ∧
      (q.subst (g ∘ f)).run i left.val = some (a, b) := by
  have legal := (recover (g ∘ f) p q i z a b left right allowed).property.2.2
  refine ⟨rfl, ?_, legal⟩
  simpa only [Query.run_subst, Function.comp_apply] using legal

/-- Proof-side occurrence evidence for a specified caller and return relation. -/
structure Issued {S R : Type} (returns : S → R → Prop) where
  site : S
  reply : R
  actual : returns site reply

private def onReturn {X Y : Type} (action : Result X)
    (body : (x : X) → action = .ok x → Y) : Result Y :=
  match action with
  | .ok x => .ok (body x rfl)
  | .fail error => .fail error
  | .div => .div

private theorem onReturn_ok {X Y : Type} {action : Result X} {x : X}
    (h : action = .ok x) (body : (a : X) → action = .ok a → Y) :
    onReturn action body = .ok (body x h) := by subst action; rfl

private theorem onReturn_fail {X Y : Type} {action : Result X} {error : Aeneas.Std.Error}
    (h : action = .fail error) (body : (a : X) → action = .ok a → Y) :
    onReturn action body = .fail error := by subst action; rfl

private theorem onReturn_div {X Y : Type} {action : Result X}
    (h : action = .div) (body : (a : X) → action = .ok a → Y) :
    onReturn action body = .div := by subst action; rfl

def issue {S R : Type} (call : S → Result R) (site : S) :
    Result (Issued (fun s r => call s = .ok r)) :=
  onReturn (call site) fun r h => ⟨site, r, h⟩

theorem issue_ok {S R : Type} {call : S → Result R} {site : S} {r : R}
    (actual : call site = .ok r) :
    issue call site = .ok ⟨site, r, actual⟩ :=
  onReturn_ok actual _

theorem issue_erases {S R : Type} (call : S → Result R) (site : S) :
    (do let i ← issue call site; pure i.reply) = call site := by
  cases h : call site with
  | ok r => rw [issue_ok h]; rfl
  | fail error => rw [issue, onReturn_fail h]; rfl
  | div => rw [issue, onReturn_div h]; rfl

/-- Indexing the Issy rollback skeleton by a caller preserves its refusal
postcondition, including the restored cell. The helper contracts are premises. -/
theorem rollback_at {S State Value Error : Type} (site : S) (entry : S → State)
    (stage : State → Result (core.result.Result State Error × State))
    (finish : State → State → Result (core.result.Result Value Error × State))
    (first : ∀ initial, WP.spec (stage initial) (Issy.RollbackContracts.stagePost initial))
    (last : ∀ current saved, WP.spec (finish current saved) (Issy.RollbackContracts.refusalPreserves saved)) :
    WP.spec (issue (fun s => Issy.RollbackContracts.update stage finish (entry s)) site)
      (fun i => i.site = site ∧ Issy.RollbackContracts.refusalPreserves (entry site) i.reply) := by
  have law := Issy.RollbackContracts.rollback stage finish first last (entry site)
  cases h : Issy.RollbackContracts.update stage finish (entry site) with
  | ok r =>
      rw [h] at law
      rw [issue_ok (call := fun s => Issy.RollbackContracts.update stage finish (entry s)) h]
      exact ⟨rfl, law⟩
  | fail error => rw [h] at law; exact False.elim law
  | div => rw [h] at law; exact False.elim law

open issy_lifecycle shared_bounds

/-- One modeled occurrence of the generated issuance, with all inputs and
its complete successful return. Equal event data can occur twice in a frame. -/
structure Issuance where
  leftLower : U32
  leftUpper : U32
  rightLower : U32
  rightUpper : U32
  allowance : U32
  root : Issy.SharedBoundsFutureCore.State
  returned : shared_bounds_client.issue leftLower leftUpper rightLower rightUpper allowance =
    .ok (.Ok root.val)

/-- Physical occurrence identities come from an external registry. Its
assignment is injective and matches the generated issue data. -/
structure Registration (frame : List Issuance) (Occurrence : Type) (event : Occurrence → Issuance) where
  position : Occurrence → Fin frame.length
  unique : Function.Injective position
  recorded : ∀ occurrence, frame.get (position occurrence) = event occurrence

/-- In one protected frame, the issuance is the selected entry. Its generated
root starts the exact path to the current owner of the pending request. -/
structure CallSite (frame : List Issuance) where
  position : Fin frame.length
  prior : List Issy.SharedBoundsFutureCore.Event
  current : Issy.SharedBoundsFutureCore.State
  reached : Issy.SharedBoundsFutureCore.calls.Path prior (frame.get position).root current
  request : Request

variable {frame : List Issuance}

def CallSite.root (c : CallSite frame) := (frame.get c.position).root

def CallSite.invoke (c : CallSite frame) : Result Reply := SharedBounds.invoke c.current.val c.request

abbrev CallReceipt (frame : List Issuance) :=
  Issued (fun (c : CallSite frame) (r : Reply) => c.invoke = .ok r)

def CallSite.issued (c : CallSite frame) : CallReceipt frame :=
  ⟨c, Issy.SharedBoundsGenerated.complete c.current.val c.request,
    Issy.SharedBoundsGenerated.invoke_complete _ _⟩

theorem CallSite.issue_exact (c : CallSite frame) :
    issue CallSite.invoke c = .ok c.issued := issue_ok c.issued.actual

/-- The injective registry separates distinct registered occurrences even if
their complete issue data, call histories and replies coincide. -/
theorem registered_issuances {Occurrence : Type} {event : Occurrence → Issuance}
    (registry : Registration frame Occurrence event) {x y : Occurrence} (different : x ≠ y)
    (c d : CallSite frame) (left : c.position = registry.position x)
    (right : d.position = registry.position y) :
    frame.get c.position = event x ∧ frame.get d.position = event y ∧ c.issued ≠ d.issued := by
  refine ⟨(congrArg frame.get left).trans (registry.recorded x),
    (congrArg frame.get right).trans (registry.recorded y), ?_⟩
  intro same
  have atPosition := congrArg (fun i : CallReceipt frame => i.site.position) same
  exact different (registry.unique (left.symm.trans (atPosition.trans right)))

/-- The type of the first arm follows the canonical reply constructor. -/
def Payload : core.result.Result U32 issy_lifecycle.bounds.BoundsRefusal → Type
  | .Ok _ => U32
  | .Err _ => issy_lifecycle.bounds.BoundsRefusal

def payload : (r : core.result.Result U32 issy_lifecycle.bounds.BoundsRefusal) → Payload r
  | .Ok saved => saved
  | .Err refusal => refusal

private def agrees : (r : core.result.Result U32 issy_lifecycle.bounds.BoundsRefusal) →
    Payload r → Request → Bool
  | .Ok _, saved, next => next.lower == saved
  | .Err _, refusal, next => next.payload == refusal.previous_lower

/-- One arm reads the canonical payload. The other computes the request of
Issy's generated followup caller. Its argument is checked against that payload. -/
def followup : Query (CallReceipt frame) Bool (fun i => Payload i.reply.invocation.canonical)
    (fun _ => Request) where
  left := .field fun i => payload i.reply.invocation.canonical
  right := .field fun i => Issy.SharedBoundsFollowup.followupRequest i.reply.invocation
  qualify := .branch .data (.field fun i => agrees i.reply.invocation.canonical) .absent

theorem followup_read (i : CallReceipt frame) :
    followup.run i true = some (payload i.reply.invocation.canonical,
      Issy.SharedBoundsFollowup.followupRequest i.reply.invocation) := by
  rcases i with ⟨site, ⟨⟨req, decision, can⟩, owner⟩, actual⟩
  cases can <;> simp [Query.run, Read.eval, followup, Issy.SharedBoundsFollowup.followupRequest, agrees, payload]

/-- Both reads agree with the actual two-call client. It passes the first
returned owner to the second call, including after a domain refusal. -/
theorem followup_let (c : CallSite frame) :
    let i := c.issued
    let next := Issy.SharedBoundsFollowup.followupRequest i.reply.invocation
    dependentLet (issue CallSite.invoke c) followup true =
      .ok (some ⟨i, payload i.reply.invocation.canonical, next⟩) ∧
    ∃ second : Reply, SharedBounds.invoke i.reply.owner next = .ok second ∧
      SharedBounds.invoke_with_followup c.current.val c.request =
        .ok ⟨i.reply.invocation, second.invocation, second.owner⟩ := by
  dsimp only
  refine ⟨?_, _, Issy.SharedBoundsGenerated.invoke_complete _ _, ?_⟩
  · rw [c.issue_exact]
    simp [dependentLet, followup_read, bind_tc_ok]
  · exact Issy.SharedBoundsFollowup.followup_complete _ _

open affectio vav_core vave.continuation.sequence
open Vave.Sequence Vave.ReceiptIndexedBind

/-- A paused resume starts at its exact retained journal. The run indexes
only the receipts added by this invocation and retains its concrete parameters. -/
structure TailSite {P E : Type} (invoker : vave.continuation.protected.Invoker P E) where
  prepared : Prepared
  entry : desc.Handle
  start : Residual
  before : desc.Store
  prior : List desc.prepared.Receipt
  added : List desc.prepared.Receipt
  paused : Residual
  middle : desc.Store
  ordinal : Usize
  limits : desc.prepared.Limits
  initial : P
  final : P
  reason : desc.prepared.PrepareError E
  attempts : Nat
  startAt : AtCut prepared entry prior start
  reached : Run invoker limits start before initial (.Paused reason paused) middle final added attempts

variable {P E : Type} {invoker : vave.continuation.protected.Invoker P E}

def TailSite.history (s : TailSite invoker) : List desc.prepared.Receipt := s.prior ++ s.added

theorem TailSite.cut (s : TailSite invoker) : AtCut s.prepared s.entry s.history s.paused :=
  (s.reached.end_at _ _ s.prior s.startAt).1

abbrev TailReceipt {P E : Type} (invoker : vave.continuation.protected.Invoker P E) :=
  Issued (fun (s : TailSite invoker) (r : record.Record desc.prepared.Receipt) =>
    Residual.record_for_tail s.paused s.ordinal = .ok (some r))

/-- The generated getter can return no record. Only a successful lookup
supplies an index for the two read-only arms. -/
def TailSite.lookup (s : TailSite invoker) : Result (Option (TailReceipt invoker)) :=
  onReturn (Residual.record_for_tail s.paused s.ordinal) fun found actual =>
    match found, actual with
    | none, _ => none
    | some value, h => some ⟨s, value, h⟩

theorem TailSite.lookup_ok {s : TailSite invoker} {r : record.Record desc.prepared.Receipt}
    (actual : Residual.record_for_tail s.paused s.ordinal = .ok (some r)) :
    s.lookup = .ok (some ⟨s, r, actual⟩) := onReturn_ok actual _

/-- The left arm keeps the Vav record witness. The right uses its generated
field getter. A missing or failed field is ineligible. -/
def recordQuery : Query (TailReceipt invoker) Usize (fun _ => desc.prepared.Receipt)
    (fun _ => Result (Option Bool)) where
  left := .field fun i => i.reply.witness
  right := .map (fun i offset => get_record i.reply offset) .data
  qualify := .field fun _ _ read => match read with
    | .ok (some _) => true
    | _ => false

def readAt (s : TailSite invoker) (offset : Usize) :
    Result (Option (Σ _ : TailReceipt invoker, desc.prepared.Receipt × Result (Option Bool))) := do
  let candidate ← s.lookup
  match candidate with
  | none => .ok none
  | some i => dependentLet (.ok i) recordQuery offset

theorem readAt_ok (i : TailReceipt invoker) {offset : Usize} {bit : Bool}
    (read : get_record i.reply offset = .ok (some bit)) :
    readAt i.site offset = .ok (some ⟨i, i.reply.witness, .ok (some bit)⟩) := by
  rcases i with ⟨s, r, found⟩
  rw [readAt, TailSite.lookup_ok found]
  change get_record r offset = .ok (some bit) at read
  simp [dependentLet, Query.run, Read.eval, recordQuery, bind_tc_ok, read]

/-- Compose the two readouts at a caller-supplied native cut. The Issy
receipt selects the field. The result retains both original occurrences. -/
def readThrough (c : CallSite frame) (s : TailSite invoker) (offset : CallReceipt frame → Usize) :
    Result (Option (Σ i : CallReceipt frame, (Payload i.reply.invocation.canonical × Request) ×
      (Σ _ : TailReceipt invoker, desc.prepared.Receipt × Result (Option Bool)))) := do
  let bound ← dependentLet (issue CallSite.invoke c) followup true
  match bound with
  | none => .ok none
  | some ⟨i, fields⟩ =>
    let row ← readAt s (offset i)
    .ok (row.map fun observed => ⟨i, fields, observed⟩)

theorem readThrough_ok (c : CallSite frame) (r : TailReceipt invoker) (offset : CallReceipt frame → Usize) {bit : Bool}
    (read : get_record r.reply (offset c.issued) = .ok (some bit)) :
    readThrough c r.site offset = .ok (some ⟨c.issued,
      (payload c.issued.reply.invocation.canonical,
        Issy.SharedBoundsFollowup.followupRequest c.issued.reply.invocation),
      ⟨r, r.reply.witness, .ok (some bit)⟩⟩) := by
  simp [readThrough, (followup_let c).1, bind_tc_ok, readAt_ok r read]

/-- Equal raw witnesses do not change which submitted source supplied the
successful row of the indexed lookup. -/
theorem readAt_other_source (i j : TailReceipt invoker) {offset : Usize} {bit : Bool}
    (read : get_record i.reply offset = .ok (some bit))
    (different : i.site.prepared.source ≠ j.site.prepared.source)
    (witness : desc.prepared.Receipt) (field : Result (Option Bool)) :
    readAt i.site offset ≠ .ok (some ⟨j, witness, field⟩) := by
  intro crossed
  have same := Option.some.inj (Result.ok.inj ((readAt_ok i read).symm.trans crossed))
  exact different (congrArg (fun row => row.1.site.prepared.source) same)

/-- A new journal occurrence names its offset in this resume and the actual
invocation at the caller's chosen provider, ceiling, program and handle. -/
def EnteredHere (i : TailReceipt invoker) : Prop :=
  let s := i.site
  ∃ (offset : Nat) (atCall : Residual) (before after : desc.Store) (current next : P) (program : desc.Program),
    s.ordinal.val = s.prior.length + offset ∧ s.added[offset]? = some i.reply.witness ∧
    Run invoker s.limits s.start s.before s.initial (.Paused s.reason s.paused) s.middle s.final
      s.added s.attempts ∧
    ResumePrefix invoker s.limits s.start s.before s.initial offset atCall before current ∧
    atCall.next = s.ordinal ∧ Residual.pending atCall = .ok program ∧
    invoker.invoke current before program atCall.attempted s.limits =
      .ok (.Ok i.reply.witness, next, after)

/-- In a successful record lookup, exactly the ordinals beyond the retained
prefix have a producing invocation in this selected resume. -/
theorem producing_call (i : TailReceipt invoker) :
    EnteredHere i ↔ i.site.prior.length ≤ i.site.ordinal.val := by
  constructor
  · rintro ⟨offset, _, _, _, _, _, _, position, _⟩
    omega
  · intro fresh
    obtain ⟨_, contact⟩ := (VavSequenceFamily.Receipt.residual_record_iff _ _ _ _ i.site.cut _ _).mp i.actual
    have found := contact.occurrence
    rw [TailSite.history, List.getElem?_append_right fresh] at found
    obtain ⟨atCall, before, current, program, after, next, prior, ordinal, pending, called⟩ :=
      i.site.reached.committed_call_at found
    have start := i.site.startAt.index
    refine ⟨_, atCall, before, after, current, next, program, ?_, found, i.site.reached, prior,
      UScalar.eq_of_val_eq (by omega), pending, called⟩
    omega

/-- A retained ordinal already had this precise journal witness and complete
bound record at the start of the selected resume. -/
theorem retained_record (i : TailReceipt invoker) (old : i.site.ordinal.val < i.site.prior.length) :
    i.site.prior[i.site.ordinal.val]? = some i.reply.witness ∧
    Journal.receipt i.site.start.journal i.site.ordinal = .ok (some i.reply.witness) ∧
    Residual.record_for_tail i.site.start i.site.ordinal = .ok (some i.reply) := by
  obtain ⟨state, contact⟩ := (VavSequenceFamily.Receipt.residual_record_iff _ _ _ _ i.site.cut _ _).mp i.actual
  have found := contact.occurrence
  rw [TailSite.history, List.getElem?_append_left old] at found
  let retained : VavSequenceFamily.Receipt.Contact i.site.prepared i.site.prior i.site.ordinal i.reply state :=
    { contact with occurrence := found }
  refine ⟨found, ?_, (VavSequenceFamily.Receipt.residual_record_iff _ _ _ _ i.site.startAt _ _).mpr ⟨state, retained⟩⟩
  exact (VavSequenceFamily.Receipt.journal_receipt _ _ _ i.site.startAt.journal _).trans (congrArg Result.ok found)

/-- Equal raw receipts at different ordinals do not change this split. -/
theorem receipt_origin (i : TailReceipt invoker) :
    (i.site.ordinal.val < i.site.prior.length ∧
      Residual.record_for_tail i.site.start i.site.ordinal = .ok (some i.reply) ∧ ¬ EnteredHere i) ∨
    EnteredHere i := by
  by_cases old : i.site.ordinal.val < i.site.prior.length
  · exact Or.inl ⟨old, (retained_record i old).2.2, fun here => (Nat.not_le.mpr old) ((producing_call i).mp here)⟩
  · exact Or.inr ((producing_call i).mpr (Nat.le_of_not_gt old))

/-- The two projections of an admitted row come from the same indexed
journal receipt and the actual record source. -/
theorem record_join (i : TailReceipt invoker) (records : RecordsChecked i.site.prepared.source) :
    ∃ (state : desc.State)
      (contact : VavSequenceFamily.Receipt.Contact i.site.prepared i.site.history i.site.ordinal i.reply state)
      (checked : Desc.Vave.Record.Checked
        (i.site.prepared.source.program.source.tails.val[i.site.ordinal.val]'contact.within).template
        (i.site.prepared.source.program.source.tails.val[i.site.ordinal.val]'contact.within).consumer)
      (values : Vav.Indexed.Env checked.declaration.«parameters».val),
      Vav.Evaluation.Captures values (alloc.vec.Vec.deref i.site.prepared.source.captures) ∧
      ∀ (offset : Usize) (bit : Bool),
        (sourceEntries checked values (Readout.odd state.prefix.val.length))[offset.val]? = some bit →
        readAt i.site offset = .ok (some ⟨i, i.reply.witness, .ok (some bit)⟩) := by
  obtain ⟨state, contact, checked, values, captures, observed⟩ :=
    paused_record _ _ _ _ i.site.cut records _ _ i.actual
  exact ⟨state, contact, checked, values, captures,
    fun offset _ h => readAt_ok i ((observed.get offset).trans (congrArg Result.ok h))⟩

end Minerva.Verification.ReceiptLetJoin

/-- info: 'Minerva.Verification.ReceiptLetJoin.Read' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Read

/-- info: 'Minerva.Verification.ReceiptLetJoin.Read.eval' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Read.eval

/-- info: 'Minerva.Verification.ReceiptLetJoin.Read.subst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Read.subst

/-- info: 'Minerva.Verification.ReceiptLetJoin.Read.eval_subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Read.eval_subst

/-- info: 'Minerva.Verification.ReceiptLetJoin.Query' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Query

/-- info: 'Minerva.Verification.ReceiptLetJoin.Query.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Query.run

/-- info: 'Minerva.Verification.ReceiptLetJoin.Query.Eligible' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Query.Eligible

/-- info: 'Minerva.Verification.ReceiptLetJoin.Query.run_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Query.run_iff

/-- info: 'Minerva.Verification.ReceiptLetJoin.Query.subst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Query.subst

/-- info: 'Minerva.Verification.ReceiptLetJoin.Query.run_subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Query.run_subst

/-- info: 'Minerva.Verification.ReceiptLetJoin.dependentLet' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.dependentLet

/-- info: 'Minerva.Verification.ReceiptLetJoin.dependentLet_subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.dependentLet_subst

/-- info: 'Minerva.Verification.ReceiptLetJoin.dependentLet_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.dependentLet_identity

/-- info: 'Minerva.Verification.ReceiptLetJoin.dependentLet_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.dependentLet_comp

/-- info: 'Minerva.Verification.ReceiptLetJoin.ArmImage' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.ArmImage

/-- info: 'Minerva.Verification.ReceiptLetJoin.ImageJoin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.ImageJoin

/-- info: 'Minerva.Verification.ReceiptLetJoin.JointImage' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.JointImage

/-- info: 'Minerva.Verification.ReceiptLetJoin.forward' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.forward

/-- info: 'Minerva.Verification.ReceiptLetJoin.common_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.common_lift

/-- info: 'Minerva.Verification.ReceiptLetJoin.substitution_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.substitution_exact

/-- info: 'Minerva.Verification.ReceiptLetJoin.recover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.recover

/-- info: 'Minerva.Verification.ReceiptLetJoin.recover_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.recover_comp

/-- info: 'Minerva.Verification.ReceiptLetJoin.Issued' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Issued

/-- info: 'Minerva.Verification.ReceiptLetJoin.issue' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.issue

/-- info: 'Minerva.Verification.ReceiptLetJoin.issue_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.issue_ok

/-- info: 'Minerva.Verification.ReceiptLetJoin.issue_erases' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.issue_erases

/-- info: 'Minerva.Verification.ReceiptLetJoin.rollback_at' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.rollback_at

/-- info: 'Minerva.Verification.ReceiptLetJoin.CallSite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.CallSite

/-- info: 'Minerva.Verification.ReceiptLetJoin.CallSite.invoke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.CallSite.invoke

/-- info: 'Minerva.Verification.ReceiptLetJoin.CallReceipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.CallReceipt

/-- info: 'Minerva.Verification.ReceiptLetJoin.CallSite.issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.CallSite.issued

/-- info: 'Minerva.Verification.ReceiptLetJoin.CallSite.issue_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.CallSite.issue_exact

/-- info: 'Minerva.Verification.ReceiptLetJoin.Payload' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Payload

/-- info: 'Minerva.Verification.ReceiptLetJoin.payload' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.payload

/-- info: 'Minerva.Verification.ReceiptLetJoin.followup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.followup

/-- info: 'Minerva.Verification.ReceiptLetJoin.followup_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.followup_read

/-- info: 'Minerva.Verification.ReceiptLetJoin.followup_let' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.followup_let

/-- info: 'Minerva.Verification.ReceiptLetJoin.TailSite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.TailSite

/-- info: 'Minerva.Verification.ReceiptLetJoin.TailSite.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.TailSite.cut

/-- info: 'Minerva.Verification.ReceiptLetJoin.TailReceipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.TailReceipt

/-- info: 'Minerva.Verification.ReceiptLetJoin.TailSite.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.TailSite.lookup

/-- info: 'Minerva.Verification.ReceiptLetJoin.TailSite.lookup_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.TailSite.lookup_ok

/-- info: 'Minerva.Verification.ReceiptLetJoin.recordQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.recordQuery

/-- info: 'Minerva.Verification.ReceiptLetJoin.readAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.readAt

/-- info: 'Minerva.Verification.ReceiptLetJoin.readAt_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.readAt_ok

/-- info: 'Minerva.Verification.ReceiptLetJoin.readThrough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.readThrough

/-- info: 'Minerva.Verification.ReceiptLetJoin.readThrough_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.readThrough_ok

/-- info: 'Minerva.Verification.ReceiptLetJoin.readAt_other_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.readAt_other_source

/-- info: 'Minerva.Verification.ReceiptLetJoin.producing_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.producing_call

/-- info: 'Minerva.Verification.ReceiptLetJoin.record_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.record_join

/-- info: 'Minerva.Verification.ReceiptLetJoin.Issuance' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Issuance

/-- info: 'Minerva.Verification.ReceiptLetJoin.Registration' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Registration

/-- info: 'Minerva.Verification.ReceiptLetJoin.CallSite.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.CallSite.root

/-- info: 'Minerva.Verification.ReceiptLetJoin.registered_issuances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.registered_issuances

/-- info: 'Minerva.Verification.ReceiptLetJoin.TailSite.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.TailSite.history

/-- info: 'Minerva.Verification.ReceiptLetJoin.EnteredHere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.EnteredHere

/-- info: 'Minerva.Verification.ReceiptLetJoin.retained_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.retained_record

/-- info: 'Minerva.Verification.ReceiptLetJoin.receipt_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.receipt_origin

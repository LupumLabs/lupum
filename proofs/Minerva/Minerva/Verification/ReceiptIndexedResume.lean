import Minerva.Verification.Vave.ReceiptIndexedBind
import Minerva.Verification.VavTelescopeCommittedPrefix

/-! A local wrapper at a furnished one-receipt Vave cut. Its context operations
use the generated Vav helper. A successful context return releases the held
native residual with the limits selected from its actual output. The owner
installs one custodian per physical occurrence across all cuts and policies,
serializes grants and publishes each new state before the native call. This
pure model assumes that custody and protection against rollback. -/

namespace Minerva.Verification.ReceiptIndexedResume

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Vav.TelescopeSubstitution Minerva.Verification.Vave.Sequence
open Minerva.Verification.Vave.ReceiptIndexedBind
open Minerva.Verification.VavTelescopeComposeChargeContract
open Minerva.Verification.VavTelescopeIteration
open Minerva.Verification.VavTelescopeCommittedPrefix (Operation step)

/-- The first invocation and its denial of the pending tail are actual calls.
The immutable record belongs to ordinal zero of this source and journal. -/
structure Issued {I E : Type} (invoker : vave.continuation.protected.Invoker I E) where
  start : Residual
  before : desc.Store
  initial : I
  limits : desc.prepared.Limits
  paused : Residual
  middle : desc.Store
  provider : I
  first : desc.prepared.Receipt
  startCut : AtCut start.prepared start.attempted [] start
  issued : Run invoker limits start before initial (.Paused .PrefixLimit paused) middle provider [first] 2
  record : record.Record desc.prepared.Receipt
  fields : List Bool
  read : Residual.record_for_tail paused 0#usize = ok (some record)
  observed : Observes record first fields
  pending : desc.Program
  holds : Residual.pending paused = ok pending

variable {I E : Type} {invoker : vave.continuation.protected.Invoker I E}

/-- Prefix inversion fixes the actual renewed handle and the old journal entry. -/
theorem Issued.atCut (issued : Issued invoker) :
    AtCut issued.start.prepared issued.start.attempted [issued.first] issued.paused :=
  (issued.issued.end_at _ _ [] issued.startCut).1

theorem Issued.owner_and_receipt (issued : Issued invoker) :
    issued.first.owner = some issued.paused.attempted ∧
      Journal.receipt issued.paused.journal 0#usize = ok (some issued.first) :=
  ⟨issued.atCut.attempted, Minerva.Verification.VavSequenceFamily.Receipt.journal_receipt
    _ _ _ issued.atCut.journal 0#usize⟩

structure Recipe where
  introduce : Operation
  duplicate : Operation

/-- A checked introduction supplies the whole current map and its actual
balance. Both operations are selected by the fields of this very receipt. -/
structure Cut {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (recipe : List Bool → Recipe) where
  origin : Issued invoker
  initialMap : Substitution
  initialBalance : Usize
  current : Substitution
  balance : Usize
  introduced : advance_telescope_substitution (recipe origin.fields).introduce.generator initialMap
    initialBalance (recipe origin.fields).introduce.position (recipe origin.fields).introduce.arrow =
      ok (current, .Ok balance)
  currentTyped : Model.Admitted current
  pendingTyped : Model.Admitted (recipe origin.fields).duplicate.generator
  matchingContext : (recipe origin.fields).duplicate.generator.source = current.target

variable {recipe : List Bool → Recipe}

/-- A grant names this cut and its current generation. Its policy and issuance
are external hypotheses. The ledger below tracks use along one execution. -/
structure Grant (c : Cut invoker recipe) (policy : Cut invoker recipe → Nat → Nat → Prop) where
  generation : Nat
  credit : Nat
  available : Usize
  authorized : policy c generation credit

/-- A returned reply. An outer native error or divergence produces no reply. -/
inductive Reply (I E : Type) where
  | rejected
  | refused (retained : Substitution) (error : ContextualError)
  | native (output : Substitution) (remaining : Usize) (progress : Progress E)
      (store : desc.Store) (provider : I)

/-- A pending generation descends from the real introduction balance through
appropriately funded grants and actual refusals of this context operation. -/
inductive Reachable (c : Cut invoker recipe) (policy : Cut invoker recipe → Nat → Nat → Prop) :
    Nat → Usize → Nat → Prop where
  | initial : Reachable c policy 0 c.balance 0
  | refused {balance : Usize} {priorCredit : Nat} (grant : Grant c policy)
      (prior : Reachable c policy grant.generation balance priorCredit)
      (funded : balance.val + grant.credit = grant.available.val) (error : ContextualError)
      (returned : advance_telescope_substitution (recipe c.origin.fields).duplicate.generator c.current
        grant.available (recipe c.origin.fields).duplicate.position (recipe c.origin.fields).duplicate.arrow =
          ok (c.current, .Err error)) :
      Reachable c policy (grant.generation + 1) grant.available (priorCredit + grant.credit)

variable {policy : Cut invoker recipe → Nat → Nat → Prop}

theorem Reachable.balance_eq (c : Cut invoker recipe) {generation credit : Nat} {balance : Usize}
    (reached : Reachable c policy generation balance credit) :
    balance.val = c.balance.val + credit := by
  induction reached with
  | initial => simp
  | refused grant prior funded error returned ih => omega

theorem Reachable.at_zero (c : Cut invoker recipe) {credit : Nat} {balance : Usize}
    (reached : Reachable c policy 0 balance credit) : balance = c.balance ∧ credit = 0 := by
  cases reached
  exact ⟨rfl, rfl⟩

/-- A ledger belongs to one cut and policy. Every public transition accepts
only a balance, generation and credit history linked by this derivation. -/
structure Ledger (c : Cut invoker recipe) (policy : Cut invoker recipe → Nat → Nat → Prop) where
  generation : Nat
  balance : Usize
  priorCredit : Nat
  reached : Reachable c policy generation balance priorCredit

def Ledger.initial (c : Cut invoker recipe) (policy : Cut invoker recipe → Nat → Nat → Prop) : Ledger c policy :=
  ⟨0, c.balance, 0, .initial⟩

variable {c : Cut invoker recipe}

def Ledger.afterRefusal (l : Ledger c policy) (grant : Grant c policy)
    (current : l.generation = grant.generation) (funded : l.balance.val + grant.credit = grant.available.val)
    (retained : Substitution) (error : ContextualError)
    (returned : advance_telescope_substitution (recipe c.origin.fields).duplicate.generator c.current
      grant.available (recipe c.origin.fields).duplicate.position (recipe c.origin.fields).duplicate.arrow =
        ok (retained, .Err error)) : Ledger c policy where
  generation := grant.generation + 1
  balance := grant.available
  priorCredit := l.priorCredit + grant.credit
  reached := by
    obtain ⟨_, same, _, _⟩ := (admitted_refusal_iff _ _ _ c.pendingTyped c.currentTyped c.matchingContext
      _ _ _ _).mp returned
    subst retained
    exact .refused grant (current ▸ l.reached) funded error returned

/-- The returned packet stores the whole cut and its policy-indexed ledger. -/
structure Pending (origin : Cut invoker recipe) (policy : Cut invoker recipe → Nat → Nat → Prop) where
  cut : Cut invoker recipe
  sameCut : cut = origin
  ledger : Ledger cut policy

private def onReturn {X Y : Type} (action : Result X)
    (body : (x : X) → action = ok x → Result Y) : Result Y :=
  match action with
  | .ok x => body x rfl
  | .fail error => .fail error
  | .div => .div

private theorem onReturn_ok {X Y : Type} {action : Result X} {x : X} (actual : action = ok x)
    (body : (a : X) → action = ok a → Result Y) : onReturn action body = body x actual := by
  subst action
  rfl

/-- The owner retains one current state. Requests carry only their grant.
The owner must serialize updates and protect this state against rollback. -/
structure Custody (c : Cut invoker recipe) (policy : Cut invoker recipe → Nat → Nat → Prop) where
  private mk ::
  current : Option (Pending c policy)

private def holding (c : Cut invoker recipe) (l : Ledger c policy) : Custody c policy :=
  ⟨some ⟨c, rfl, l⟩⟩

/-- Begin one logical execution. The external owner installs this state once
per protected occurrence and prevents rollback to earlier owner states. -/
def Custody.initial (c : Cut invoker recipe) (policy : Cut invoker recipe → Nat → Nat → Prop) : Custody c policy :=
  holding c (Ledger.initial c policy)

def Custody.spent (c : Cut invoker recipe) (policy : Cut invoker recipe → Nat → Nat → Prop) : Custody c policy :=
  ⟨none⟩

/-- The owner's decision before any native call. A dispatch records the
committed Vav map, balance and selected limits. It contains no executable continuation. -/
inductive Publication where
  | rejected
  | refused (map : Substitution) (error : ContextualError)
  | dispatch (map : Substitution) (remaining : Usize) (limits : desc.prepared.Limits)

private def evaluate (owner : Custody c policy) (l : Ledger c policy)
    (release : Nat → List Bool → Substitution → desc.prepared.Limits) (grant : Grant c policy) :
    Result (Custody c policy × Publication) :=
  if valid : l.generation = grant.generation ∧ l.balance.val + grant.credit = grant.available.val then
    onReturn (step (recipe c.origin.fields).duplicate ⟨c.current, grant.available⟩) fun result returned =>
      match result, returned with
      | .Err refusal, actual =>
        let checked := ((Minerva.Verification.VavTelescopeCommittedPrefix.step_refusal_iff _ _ _).mp actual).2.2
        let next := l.afterRefusal grant valid.1 valid.2 refusal.retained.obj refusal.error checked
        ok (holding c next, .refused refusal.retained.obj refusal.error)
      | .Ok committed, _ =>
        ok (Custody.spent c policy,
          .dispatch committed.obj committed.value (release l.generation c.origin.fields committed.obj))
  else ok (owner, .rejected)

private def Pending.ledgerAt (p : Pending c policy) : Ledger c policy := p.sameCut ▸ p.ledger

/-- The serialized owner checks the current generation and publishes its
successor without entering native code. The request contains only the grant. -/
def prepare (c : Cut invoker recipe) (release : Nat → List Bool → Substitution → desc.prepared.Limits)
    (owner : Custody c policy) (grant : Grant c policy) : Result (Custody c policy × Publication) :=
  match owner.current with
  | none => ok (owner, .rejected)
  | some p => evaluate owner p.ledgerAt release grant

private theorem context_returns (c : Cut invoker recipe) (allowance : Usize) :
    ∃ checked, step (recipe c.origin.fields).duplicate ⟨c.current, allowance⟩ = ok checked := by
  obtain ⟨terms, checked, composed, _⟩ := composition_spec _ _ c.pendingTyped c.currentTyped c.matchingContext allowance
  obtain ⟨charged, chargedRun, _⟩ := Minerva.Verification.VavTelescopeCharging.charge_literal_entries_total
    (alloc.vec.Vec.deref terms) allowance
  unfold step
  rw [advance_return, Minerva.Verification.VavTelescopeOwnedComposition.owned_return, composed]
  cases checked with
  | Err error => exact ⟨_, rfl⟩
  | Ok remaining =>
    dsimp only [Model.finish]
    rw [chargedRun]
    cases charged <;> exact ⟨_, rfl⟩

/-- For this cut's admitted matching maps, preparation always publishes a
decision, including when the ordered context copy is unaffordable. -/
theorem prepare_total (c : Cut invoker recipe) (release : Nat → List Bool → Substitution → desc.prepared.Limits)
    (owner : Custody c policy) (grant : Grant c policy) :
    ∃ next decision, prepare c release owner grant = ok (next, decision) := by
  cases live : owner.current with
  | none => exact ⟨owner, .rejected, by simp [prepare, live]⟩
  | some p =>
    simp only [prepare, live, evaluate]
    split
    · obtain ⟨checked, returned⟩ := context_returns c grant.available
      rw [onReturn_ok returned]
      cases checked <;> exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

private def observe (c : Cut invoker recipe) : Publication → Result (Reply I E)
  | .rejected => ok .rejected
  | .refused map error => ok (.refused map error)
  | .dispatch map remaining limits => do
    let (progress, store, provider) ← Residual.resume_with invoker c.origin.paused c.origin.middle limits c.origin.provider
    ok (.native map remaining progress store provider)

/-- The outer pair models the prior publication and the semantics of the
native call separately. A divergent native call never returns a reply. -/
def attempt (c : Cut invoker recipe) (release : Nat → List Bool → Substitution → desc.prepared.Limits)
    (owner : Custody c policy) (grant : Grant c policy) : Result (Custody c policy × Result (Reply I E)) := do
  let (published, decision) ← prepare c release owner grant
  ok (published, observe c decision)

/-- The owner's schedule threads publications independently of the native
worker. It records dispatch even if the worker fails or never replies. -/
def Custody.run (owner : Custody c policy) (release : Nat → List Bool → Substitution → desc.prepared.Limits) :
    List (Grant c policy) → Result (Custody c policy × List Publication)
  | [] => ok (owner, [])
  | grant :: rest => do
    let head ← prepare c release owner grant
    let tail ← Custody.run head.1 release rest
    ok (tail.1, head.2 :: tail.2)

/-- Compose two owner publications by passing the first successor to the
remaining requests. -/
theorem Custody.cons_return {release : Nat → List Bool → Substitution → desc.prepared.Limits}
    {owner next last : Custody c policy} {grant : Grant c policy} {rest : List (Grant c policy)}
    {reply : Publication} {replies : List Publication}
    (first : prepare c release owner grant = ok (next, reply))
    (tail : next.run release rest = ok (last, replies)) :
    owner.run release (grant :: rest) = ok (last, reply :: replies) := by
  rw [Custody.run, first]
  simp only [bind_tc_ok, tail]

/-- Every finite owner schedule publishes a decision for every grant,
independently of whether any dispatched native computation returns. -/
theorem Custody.run_total (owner : Custody c policy) (release : Nat → List Bool → Substitution → desc.prepared.Limits)
    (grants : List (Grant c policy)) :
    ∃ last decisions, owner.run release grants = ok (last, decisions) ∧ decisions.length = grants.length := by
  induction grants generalizing owner with
  | nil => exact ⟨owner, [], rfl, rfl⟩
  | cons grant rest ih =>
    obtain ⟨next, decision, first⟩ := prepare_total c release owner grant
    obtain ⟨last, decisions, tail, length⟩ := ih next
    exact ⟨last, decision :: decisions, Custody.cons_return first tail, congrArg Nat.succ length⟩

variable (c : Cut invoker recipe)
variable (release : Nat → List Bool → Substitution → desc.prepared.Limits)

/-- A typed grant is rejected exactly when the owner has no current ledger
at its generation with the requested funding. Rejection retains the owner. -/
theorem prepare_rejected_iff (owner : Custody c policy) (grant : Grant c policy) :
    prepare c release owner grant = ok (owner, .rejected) ↔
      ¬ ∃ l : Ledger c policy, owner.current = some ⟨c, rfl, l⟩ ∧
        l.generation = grant.generation ∧ l.balance.val + grant.credit = grant.available.val := by
  constructor
  · rintro returned ⟨ledger, held, current, funded⟩
    have valid := And.intro current funded
    simp only [prepare, held, Pending.ledgerAt, evaluate, dif_pos valid] at returned
    obtain ⟨checked, actual⟩ := context_returns c grant.available
    rw [onReturn_ok actual] at returned
    cases checked <;> simp at returned
  · intro invalid
    cases held : owner.current with
    | none => simp [prepare, held]
    | some packet =>
      obtain ⟨_, rfl, ledger⟩ := packet
      have invalidLedger (valid : ledger.generation = grant.generation ∧
          ledger.balance.val + grant.credit = grant.available.val) : False :=
        invalid ⟨ledger, held, valid⟩
      simp only [prepare, held, Pending.ledgerAt, evaluate, dif_neg invalidLedger]

/-- Earlier generations cannot spend credit against a later current state. -/
theorem stale_grant (owner : Custody c policy) (l : Ledger c policy) (held : owner.current = some ⟨c, rfl, l⟩)
    (grant : Grant c policy) (old : grant.generation < l.generation) :
    prepare c release owner grant = ok (owner, .rejected) := by
  simp [prepare, held, Pending.ledgerAt, evaluate, Nat.ne_of_gt old]

/-- The actual refusal publishes a fresh owner state. Resubmission of the
consumed grant against precisely that return has no effects. -/
theorem retry_refused (owner : Custody c policy) (l : Ledger c policy) (held : owner.current = some ⟨c, rfl, l⟩)
    (grant : Grant c policy) (current : l.generation = grant.generation)
    (funded : l.balance.val + grant.credit = grant.available.val)
    (retained : Substitution) (error : ContextualError)
    (refused : advance_telescope_substitution (recipe c.origin.fields).duplicate.generator c.current
      grant.available (recipe c.origin.fields).duplicate.position (recipe c.origin.fields).duplicate.arrow =
        ok (retained, .Err error)) :
    let ledger := l.afterRefusal grant current funded retained error refused
    retained = c.current ∧ ∃ next : Custody c policy, next.current = some ⟨c, rfl, ledger⟩ ∧
      prepare c release owner grant = ok (next, .refused c.current error) ∧
      prepare c release next grant = ok (next, .rejected) := by
  obtain ⟨_, same, _, _⟩ := (admitted_refusal_iff _ _ _ c.pendingTyped c.currentTyped c.matchingContext
    _ _ _ _).mp refused
  subst retained
  let ledger := l.afterRefusal grant current funded c.current error refused
  refine ⟨rfl, holding c ledger, rfl, ?_, stale_grant c release _ ledger rfl _ (Nat.lt_succ_self _)⟩
  let refusal : Minerva.Verification.VavTelescopeCommittedPrefix.Refusal :=
    ⟨⟨c.current, grant.available⟩, (recipe c.origin.fields).duplicate, error⟩
  have checked : step (recipe c.origin.fields).duplicate ⟨c.current, grant.available⟩ = ok (.Err refusal) := by
    simp [step, refused, refusal]
  have valid : l.generation = grant.generation ∧ l.balance.val + grant.credit = grant.available.val := ⟨current, funded⟩
  simp only [prepare, held, Pending.ledgerAt, evaluate, dif_pos valid, onReturn_ok checked]
  rfl

/-- A charged context return publishes spent custody and the exact output
before any premise about the native computation. -/
theorem prepare_dispatch (owner : Custody c policy) (l : Ledger c policy) (held : owner.current = some ⟨c, rfl, l⟩)
    (grant : Grant c policy) (current : l.generation = grant.generation)
    (funded : l.balance.val + grant.credit = grant.available.val) (output : Substitution) (remaining : Usize)
    (charged : advance_telescope_substitution (recipe c.origin.fields).duplicate.generator c.current
      grant.available (recipe c.origin.fields).duplicate.position (recipe c.origin.fields).duplicate.arrow =
        ok (output, .Ok remaining)) :
    prepare c release owner grant =
      ok (Custody.spent c policy, .dispatch output remaining (release grant.generation c.origin.fields output)) ∧
      output.source = c.current.source ∧ output.target = (recipe c.origin.fields).duplicate.generator.target ∧
      Model.Admitted output ∧ outputCost output + remaining.val = l.balance.val + grant.credit := by
  obtain ⟨src, dst, _, typed, _, spent⟩ := advance_success_semantics _ _ _ c.pendingTyped
    c.currentTyped c.matchingContext _ _ _ _ charged
  refine ⟨?_, src, dst, typed, spent.trans funded.symm⟩
  have checked : step (recipe c.origin.fields).duplicate ⟨c.current, grant.available⟩ = ok (.Ok ⟨output, remaining⟩) :=
    (Minerva.Verification.VavTelescopeCommittedPrefix.step_success_iff _ _ _).mpr charged
  have valid : l.generation = grant.generation ∧ l.balance.val + grant.credit = grant.available.val := ⟨current, funded⟩
  simp only [prepare, held, Pending.ledgerAt, evaluate, dif_pos valid, onReturn_ok checked]
  rw [current]

/-- Only the private dispatcher interprets an actual publication. Native
failure and divergence inhabit the inner result, after the owner transition. -/
theorem dispatched_attempt {owner next : Custody c policy} {grant : Grant c policy}
    {output : Substitution} {remaining : Usize} {limits : desc.prepared.Limits}
    (published : prepare c release owner grant = ok (next, .dispatch output remaining limits)) :
    attempt c release owner grant = ok (next, (do
      let (progress, store, provider) ← Residual.resume_with invoker c.origin.paused c.origin.middle limits c.origin.provider
      ok (.native output remaining progress store provider))) := by
  simp only [attempt, published, bind_tc_ok]
  rfl

/-- An actual Vav success hands exactly its returned map to the release policy
and passes the held residual, returned store and provider to generated resume. -/
theorem resume_return (owner : Custody c policy) (l : Ledger c policy) (held : owner.current = some ⟨c, rfl, l⟩)
    (grant : Grant c policy) (current : l.generation = grant.generation)
    (funded : l.balance.val + grant.credit = grant.available.val)
    (output : Substitution) (remaining : Usize)
    (charged : advance_telescope_substitution (recipe c.origin.fields).duplicate.generator c.current
      grant.available (recipe c.origin.fields).duplicate.position (recipe c.origin.fields).duplicate.arrow =
        ok (output, .Ok remaining))
    (progress : Progress E) (after : desc.Store) (final : I)
    (resumed : Residual.resume_with invoker c.origin.paused c.origin.middle
      (release grant.generation c.origin.fields output) c.origin.provider = ok (progress, after, final)) :
    attempt c release owner grant =
        ok (Custody.spent c policy, ok (.native output remaining progress after final)) ∧
      prepare c release (Custody.spent c policy) grant = ok (Custody.spent c policy, .rejected) ∧
      output.source = c.current.source ∧ output.target = (recipe c.origin.fields).duplicate.generator.target ∧
      Model.Admitted output ∧ outputCost output + remaining.val = l.balance.val + grant.credit := by
  obtain ⟨published, typedAndCharged⟩ :=
    prepare_dispatch c release owner l held grant current funded output remaining charged
  exact ⟨by rw [dispatched_attempt c release published, resumed]; rfl, rfl, typedAndCharged⟩

/-- At a one-tail cut, a successful release extends both exact prefixes.
The native completion equation is a premise. No liveness assumption follows
from affordability or from the old receipt's owner field. -/
theorem completed_extends (owner : Custody c policy) (l : Ledger c policy) (held : owner.current = some ⟨c, rfl, l⟩)
    (grant : Grant c policy) (current : l.generation = grant.generation)
    (funded : l.balance.val + grant.credit = grant.available.val)
    (output : Substitution) (remaining : Usize)
    (charged : advance_telescope_substitution (recipe c.origin.fields).duplicate.generator c.current
      grant.available (recipe c.origin.fields).duplicate.position (recipe c.origin.fields).duplicate.arrow =
        ok (output, .Ok remaining))
    (law : InvocationLaw invoker) (checked : RecordsChecked c.origin.start.prepared.source)
    (oneTail : c.origin.start.prepared.tails.val.length = 1) (wf : Desc.Wf c.origin.middle)
    (execution : Execution) (after : desc.Store) (final : I)
    (resumed : Residual.resume_with invoker c.origin.paused c.origin.middle
      (release grant.generation c.origin.fields output) c.origin.provider =
        ok (.Stopped execution, after, final)) (complete : execution.stop = .Completed) :
    ∃ tail,
      attempt c release owner grant =
        ok (Custody.spent c policy, ok (.native output remaining (.Stopped execution) after final)) ∧
      Run invoker (release grant.generation c.origin.fields output) c.origin.paused c.origin.middle
        c.origin.provider (.Stopped execution) after final [tail] 1 ∧
      (∃ nextProvider nextStore, invoker.invoke c.origin.provider c.origin.middle c.origin.pending
        c.origin.paused.attempted (release grant.generation c.origin.fields output) =
          ok (.Ok tail, nextProvider, nextStore)) ∧
      Journal.receipt execution.journal 0#usize = ok (some c.origin.first) ∧
      Journal.receipt execution.journal 1#usize = ok (some tail) ∧
      Execution.record_for_tail execution 0#usize = ok (some c.origin.record) ∧
      after.trace.val = c.origin.middle.trace.val ++ tail.outcome.trace.val ∧
      Model.Admitted output ∧
      outputCost c.current + c.balance.val = c.initialBalance.val ∧
      outputCost c.current + outputCost output + remaining.val =
        c.initialBalance.val + l.priorCredit + grant.credit := by
  obtain ⟨returned, _, _, _, typed, spent⟩ :=
    resume_return c release owner l held grant current funded output remaining charged _ _ _ resumed
  obtain ⟨tail, run, _, first, second, read, _, appended⟩ := resume_completed law checked
    c.origin.atCut oneTail wf c.origin.read resumed complete
  have firstSpent := (advance_accounting _ _ _ _ _ _ _ c.introduced).1
  have retained := l.reached.balance_eq c
  refine ⟨tail, returned, run, ?_, first, second, read, appended, typed, firstSpent, by omega⟩
  obtain ⟨_, _, _, program, nextStore, nextProvider, prefixRun, _, pending, invoked⟩ :=
    run.committed_call_at (offset := 0) (receipt := tail) rfl
  cases prefixRun with
  | zero =>
    cases Result.ok.inj (c.origin.holds.symm.trans pending)
    exact ⟨nextProvider, nextStore, invoked⟩

/-- Administrative attempts may be erased from the returned native outcome
when release selects the same limits at the actual receipt and output. -/
theorem stable_release (other : Nat → List Bool → Substitution → desc.prepared.Limits)
    (leftOwner rightOwner : Custody c policy) (leftLedger rightLedger : Ledger c policy)
    (leftHeld : leftOwner.current = some ⟨c, rfl, leftLedger⟩) (rightHeld : rightOwner.current = some ⟨c, rfl, rightLedger⟩)
    (left right : Grant c policy)
    (leftCurrent : leftLedger.generation = left.generation) (rightCurrent : rightLedger.generation = right.generation)
    (leftFunded : leftLedger.balance.val + left.credit = left.available.val)
    (rightFunded : rightLedger.balance.val + right.credit = right.available.val)
    (sameFunds : right.available = left.available) (output : Substitution) (remaining : Usize)
    (charged : advance_telescope_substitution (recipe c.origin.fields).duplicate.generator c.current
      left.available (recipe c.origin.fields).duplicate.position (recipe c.origin.fields).duplicate.arrow =
        ok (output, .Ok remaining))
    (stable : release left.generation c.origin.fields output = other right.generation c.origin.fields output) :
    attempt c release leftOwner left =
      attempt c other rightOwner right := by
  rw [dispatched_attempt c release (prepare_dispatch c release leftOwner leftLedger leftHeld left leftCurrent
    leftFunded output remaining charged).1, dispatched_attempt c other (prepare_dispatch c other rightOwner rightLedger
    rightHeld right rightCurrent rightFunded output remaining (by rwa [sameFunds])).1, stable]

/-- Every dispatch publishes spent custody independently of native behavior. -/
theorem dispatch_consumes {owner next : Custody c policy} (grant : Grant c policy)
    {map : Substitution} {balance : Usize} {limits : desc.prepared.Limits}
    (returned : prepare c release owner grant = ok (next, .dispatch map balance limits)) :
    next = Custody.spent c policy := by
  cases live : owner.current with
  | none => simp [prepare, live] at returned
  | some p =>
    simp only [prepare, live, evaluate] at returned
    split at returned
    · obtain ⟨checked, actual⟩ := context_returns c grant.available
      rw [onReturn_ok actual] at returned
      cases checked <;> simp at returned
      exact returned.1.symm
    · simp at returned

private theorem spent_suffix (grants : List (Grant c policy)) :
    (Custody.spent c policy).run release grants =
      ok (Custody.spent c policy, List.replicate grants.length (.rejected : Publication)) := by
  induction grants with
  | nil => rfl
  | cons grant rest ih =>
    have closed : prepare c release (Custody.spent c policy) grant =
        ok (Custody.spent c policy, .rejected) := rfl
    simp only [Custody.run, closed, bind_tc_ok, ih, List.length_cons, List.replicate_succ]

/-- After publication of a handoff, all further grants submitted to this
owner are rejected, even if a native reply never arrives. -/
theorem no_replay_after_dispatch {owner next : Custody c policy} (grant : Grant c policy)
    {map : Substitution} {balance : Usize} {limits : desc.prepared.Limits}
    (returned : prepare c release owner grant = ok (next, .dispatch map balance limits))
    (later : List (Grant c policy)) :
    owner.run release (grant :: later) =
      ok (next, .dispatch map balance limits :: List.replicate later.length .rejected) := by
  have closed := dispatch_consumes c release grant returned
  subst next
  rw [Custody.run]
  simp only [returned, bind_tc_ok, spent_suffix c release later]

/-- Count the decision to dispatch regardless of the external native outcome. -/
def Publication.isDispatch : Publication → Bool
  | .dispatch .. => true
  | _ => false

/-- Any returning sequence of grants has at most one native handoff. The
result covers arbitrary refusal, stale-grant and refill prefixes. -/
theorem Custody.at_most_one_handoff (owner : Custody c policy) (grants : List (Grant c policy))
    {last : Custody c policy} {replies : List Publication}
    (returned : owner.run release grants = ok (last, replies)) : replies.countP Publication.isDispatch ≤ 1 := by
  induction grants generalizing owner last replies with
  | nil =>
    have same := (Result.ok.inj returned).symm
    have empty : replies = [] := congrArg Prod.snd same
    simp [empty]
  | cons grant rest ih =>
    cases head : prepare c release owner grant with
    | fail error => simp [Custody.run, head] at returned
    | div => simp [Custody.run, head] at returned
    | ok pair =>
      obtain ⟨next, reply⟩ := pair
      cases tail : next.run release rest with
      | fail error => simp [Custody.run, head, tail] at returned
      | div => simp [Custody.run, head, tail] at returned
      | ok pair =>
        obtain ⟨final, suffix⟩ := pair
        have same : (final, reply :: suffix) = (last, replies) := Result.ok.inj
          (by simpa only [Custody.run, head, tail, bind_tc_ok] using returned)
        have rows := congrArg Prod.snd same
        change reply :: suffix = replies at rows
        rw [← rows]
        cases reply with
        | rejected => simpa [Publication.isDispatch, List.countP_cons] using ih next tail
        | refused map error => simpa [Publication.isDispatch, List.countP_cons] using ih next tail
        | dispatch map balance limits =>
          have spent := dispatch_consumes c release grant head
          rw [spent, spent_suffix] at tail
          have rejected := congrArg Prod.snd (Result.ok.inj tail)
          change List.replicate rest.length (.rejected : Publication) = suffix at rejected
          simp [← rejected, Publication.isDispatch, List.countP_replicate]

end Minerva.Verification.ReceiptIndexedResume

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Issued

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Issued.atCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Issued.atCut

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Issued.owner_and_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Issued.owner_and_receipt

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Recipe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Recipe

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Cut

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Grant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Grant

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Reply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Reply

/-- info: 'Minerva.Verification.ReceiptIndexedResume.attempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.attempt

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Reachable

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Reachable.balance_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Reachable.balance_eq

/-- info: 'Minerva.Verification.ReceiptIndexedResume.prepare_rejected_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.prepare_rejected_iff

/-- info: 'Minerva.Verification.ReceiptIndexedResume.stale_grant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.stale_grant

/-- info: 'Minerva.Verification.ReceiptIndexedResume.retry_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.retry_refused

/-- info: 'Minerva.Verification.ReceiptIndexedResume.resume_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.resume_return

/-- info: 'Minerva.Verification.ReceiptIndexedResume.completed_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.completed_extends

/-- info: 'Minerva.Verification.ReceiptIndexedResume.stable_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.stable_release

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Pending

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Reachable.at_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Reachable.at_zero

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Ledger

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Ledger.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Ledger.initial

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Ledger.afterRefusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Ledger.afterRefusal

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Custody

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Custody.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Custody.initial

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Custody.spent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Custody.spent

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Custody.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Custody.run

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Custody.cons_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Custody.cons_return

/-- info: 'Minerva.Verification.ReceiptIndexedResume.dispatch_consumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.dispatch_consumes

/-- info: 'Minerva.Verification.ReceiptIndexedResume.no_replay_after_dispatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.no_replay_after_dispatch

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Publication.isDispatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Publication.isDispatch

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Custody.at_most_one_handoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Custody.at_most_one_handoff

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Publication' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Publication

/-- info: 'Minerva.Verification.ReceiptIndexedResume.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.prepare

/-- info: 'Minerva.Verification.ReceiptIndexedResume.prepare_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.prepare_total

/-- info: 'Minerva.Verification.ReceiptIndexedResume.prepare_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.prepare_dispatch

/-- info: 'Minerva.Verification.ReceiptIndexedResume.dispatched_attempt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.dispatched_attempt

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Custody.run_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Custody.run_total

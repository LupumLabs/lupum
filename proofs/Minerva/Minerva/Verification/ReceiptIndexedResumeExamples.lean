import Minerva.Verification.ReceiptIndexedResume
import Minerva.Verification.Vave.ReceiptIndexedBindExamples
import Minerva.Verification.VavTelescopeCommittedPrefixExamples

/-! Native controls start after the actual first append. The mixed context
wrapper retains the second native program as the furnished residual. -/

namespace Minerva.Verification.ReceiptIndexedResume.Examples

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Vav.TelescopeSubstitution Minerva.Verification.Vave.Sequence
open Minerva.Verification.Vave.ReceiptIndexedBind
open Minerva.Verification.Vave.ReceiptIndexedBind.Examples
  (Replay native_field_pause_resume source entries operand invoker small large)
open Minerva.Verification.VavTelescopeComposeChargeContract
open Minerva.Verification.VavTelescopeIteration
open Minerva.Verification.VavTelescopeCommittedPrefixExamples
  (initial introduced completed vector2 introduce duplicateOp introduced_admitted duplicate_admitted
    duplicate_matches introduce_return duplicate_refusal duplicate_return)

private def issued {bit useLast : Bool} (r : Replay false bit useLast) : Issued invoker where
  start := r.start
  before := _
  initial := ()
  limits := small
  paused := r.paused
  middle := r.middle
  provider := ()
  first := r.first
  startCut := r.startCut
  issued := r.pauseRun
  record := r.value
  fields := entries false bit
  read := r.read
  observed := r.observes
  pending := Desc.Source.primitive .Append (operand false bit useLast)
  holds := r.stillPending

private theorem invocations : InvocationLaw invoker := by
  apply factory_law
  constructor <;> intro initial count values next call <;> cases call <;> rfl

private theorem middle_wf {bit useLast : Bool} (r : Replay false bit useLast) : Desc.Wf r.middle :=
  (r.pauseRun.store_trace invocations _ _ [] r.startCut
    (Readout.Examples.start_owns 2#u64).invariant.shape).1

private theorem one_tail {bit useLast : Bool} (r : Replay false bit useLast) :
    r.start.prepared.tails.val.length = 1 := by
  rw [r.startCut.compiled.2.2.1, List.length_map, r.startSource]
  rfl

private theorem same_first {bit a b : Bool} (left : Replay false bit a) (right : Replay false bit b) :
    left.first = right.first ∧ left.middle = right.middle := by
  obtain ⟨p, _, created, committed⟩ := left.commit
  obtain ⟨q, _, created', committed'⟩ := right.commit
  have same : p = q :=
    core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok.inj (created.symm.trans created')))
  subst q
  have outputs := Result.ok.inj (committed.symm.trans committed')
  exact ⟨congrArg Prod.fst outputs, congrArg (fun pair => pair.2.store) outputs⟩

private theorem sources_differ : source false true false ≠ source false true true := by
  intro same
  have widths := congrArg (fun s : owned.sequence.Captured =>
    s.program.source.tails.val.map (fun tail => tail.consumer.nonempty.bytes.val.length)) same
  exact (by decide : ([13] : List Nat) ≠ [20]) widths

private theorem bodies_differ :
    Desc.Source.primitive .Append true ≠ Desc.Source.primitive .Append false := by
  intro same
  have terms := congrArg (fun program : desc.Program => program.steps.val.map (·.term)) same
  cases terms

/-- At a short receipt the two literal entries of the first Vav map are the
first two ordered native record getters. -/
def copyRecipe (fields : List Bool) : Recipe :=
  ⟨introduce (fields[0]?.getD false) (fields[1]?.getD false), duplicateOp⟩

private def cutAt {bit useLast : Bool} (r : Replay false bit useLast)
    (cap balance : Usize) (cost : 2 + balance.val = cap.val) : Cut invoker copyRecipe where
  origin := issued r
  initialMap := initial
  initialBalance := cap
  current := introduced bit (!bit)
  balance := balance
  introduced := introduce_return bit (!bit) cap balance 0#usize 7#usize cost
  currentTyped := introduced_admitted bit (!bit)
  pendingTyped := duplicate_admitted
  matchingContext := duplicate_matches bit (!bit)

private abbrev atFive {bit useLast : Bool} (r : Replay false bit useLast) :=
  cutAt r 5#usize 3#usize rfl

private abbrev atSix {bit useLast : Bool} (r : Replay false bit useLast) :=
  cutAt r 6#usize 4#usize rfl

/-- Release the held native body at the large limit only when both actual
literal vectors and their declared length match the exact prior record. -/
def copyLimits (_generation : Nat) (fields : List Bool) (output : Substitution) : desc.prepared.Limits :=
  match output.terms.val with
  | [.Literal (.Length n), .Literal (.Vector x), .Literal (.Vector y)] =>
    if n.val = fields.length ∧ x.val = fields ∧ y.val = fields then large else small
  | _ => small

private theorem released (generation : Nat) (a b : Bool) :
    copyLimits generation [a,b] (completed a b) = large := by simp [copyLimits, completed, vector2]

private def permits {i : vave.continuation.protected.Invoker Unit Unit} (bound c : Cut i copyRecipe) (generation credit : Nat) : Prop :=
  c = bound ∧ ((credit = 0 ∧ generation < 2) ∨ (credit = 1 ∧ generation ≤ 2))

private def stay {i : vave.continuation.protected.Invoker Unit Unit} (c : Cut i copyRecipe) (generation : Nat) (young : generation < 2)
    (balance : Usize) : Grant c (permits c) :=
  ⟨generation, 0, balance, rfl, Or.inl ⟨rfl, young⟩⟩

private def refill {i : vave.continuation.protected.Invoker Unit Unit} (c : Cut i copyRecipe) (generation : Nat) (young : generation ≤ 2) :
    Grant c (permits c) :=
  ⟨generation, 1, 4#usize, rfl, Or.inr ⟨rfl, young⟩⟩

private def err : ContextualError := .Composition 1#usize 11#usize (.Entries 2#usize 2#usize 1#usize)

private def initialLedger {i : vave.continuation.protected.Invoker Unit Unit} (c : Cut i copyRecipe) : Ledger c (permits c) :=
  Ledger.initial c (permits c)

private abbrev initialOwner {i : vave.continuation.protected.Invoker Unit Unit} (c : Cut i copyRecipe) := Custody.initial c (permits c)
private abbrev closed {i : vave.continuation.protected.Invoker Unit Unit} (c : Cut i copyRecipe) := Custody.spent c (permits c)

private def firstRetry {bit useLast : Bool} (r : Replay false bit useLast) : Ledger (atFive r) (permits (atFive r)) :=
  (initialLedger (atFive r)).afterRefusal (stay (atFive r) 0 (by decide) 3#usize) rfl rfl _ err
    (duplicate_refusal bit (!bit) 1#usize 11#usize)

private def secondRetry {bit useLast : Bool} (r : Replay false bit useLast) : Ledger (atFive r) (permits (atFive r)) :=
  (firstRetry r).afterRefusal (stay (atFive r) 1 (by decide) 3#usize) rfl rfl _ err
    (duplicate_refusal bit (!bit) 1#usize 11#usize)

/-- A coarse view including the full raw receipt and current native store,
as well as the ordered fields and complete current context map and balance. -/
def display (c : Cut invoker copyRecipe) :
    List Bool × desc.prepared.Receipt × desc.Store × Substitution × Usize :=
  (c.origin.fields, c.origin.first, c.origin.middle, c.current, c.balance)

/-- Alternative checked callers from the same store have identical complete
first receipts, committed stores, maps and balances. Their held programs and
actual completed writes disagree. A grant for one cut fails the other's policy. -/
theorem equal_display_distinct_pending :
    ∃ (left : Replay false true false) (right : Replay false true true),
      let c := atFive left
      let d := atFive right
      display c = display d ∧ c.origin.start.prepared.source ≠ d.origin.start.prepared.source ∧
      c.origin.pending ≠ d.origin.pending ∧
      Residual.pending c.origin.paused = ok (Desc.Source.primitive .Append true) ∧
      Residual.pending d.origin.paused = ok (Desc.Source.primitive .Append false) ∧
      right.after.trace.val ≠ left.after.trace.val ∧ ¬ permits c d 2 1 := by
  obtain ⟨left⟩ := native_field_pause_resume false true false
  obtain ⟨right⟩ := native_field_pause_resume false true true
  have raw := same_first left right
  have shown : display (atFive left) = display (atFive right) := by
    change (_, left.first, left.middle, _, _) = (_, right.first, right.middle, _, _)
    rw [raw.1, raw.2]
    rfl
  have different : left.start.prepared.source ≠ right.start.prepared.source := by
    rw [left.startSource, right.startSource]
    exact sources_differ
  refine ⟨left, right, shown, different, bodies_differ, left.stillPending, right.stillPending, ?_, ?_⟩
  · rw [right.writes.2, left.writes.2]
    intro same
    cases same
  · intro grant
    exact different (congrArg (fun c => c.origin.start.prepared.source) grant.1.symm)

/-- No decoder of these concrete observations recovers every held program. -/
theorem no_display_decoder :
    ¬ ∃ recover : (List Bool × desc.prepared.Receipt × desc.Store × Substitution × Usize) → desc.Program,
      ∀ c : Cut invoker copyRecipe, recover (display c) = c.origin.pending := by
  obtain ⟨left, right, same, _, different, _⟩ := equal_display_distinct_pending
  rintro ⟨recover, correct⟩
  exact different ((correct (atFive left)).symm.trans ((congrArg recover same).trans (correct (atFive right))))

/-- Two actual refusals report the same last-field forecast of one. The owner
threads both returned states before the fresh one-entry grant releases the tail. -/
theorem insufficient_retry_and_refill (bit useLast : Bool) :
    ∃ r : Replay false bit useLast, ∃ one two : Custody (atFive r) (permits (atFive r)),
      let c := atFive r
      let output := completed bit (!bit)
      one.current = some ⟨c, rfl, firstRetry r⟩ ∧ two.current = some ⟨c, rfl, secondRetry r⟩ ∧
      (prepare c copyLimits (initialOwner c) (stay c 0 (by decide) 3#usize) =
        ok (one, .refused c.current err)) ∧
      (prepare c copyLimits one (stay c 1 (by decide) 3#usize) = ok (two, .refused c.current err)) ∧
      (prepare c copyLimits two (refill c 1 (by decide)) = ok (two, .rejected)) ∧
      (attempt c copyLimits two (refill c 2 (by decide)) =
        ok (closed c, ok (.native output 0#usize (.Stopped r.execution) r.after ()))) ∧
      (∃ tail, Run invoker large r.paused r.middle () (.Stopped r.execution) r.after () [tail] 1 ∧
        Journal.receipt r.execution.journal 0#usize = ok (some r.first) ∧
        Journal.receipt r.execution.journal 1#usize = ok (some tail) ∧
        Execution.record_for_tail r.execution 0#usize = ok (some r.value) ∧
        r.after.trace.val = r.middle.trace.val ++ tail.outcome.trace.val) ∧
      Model.Admitted output ∧ outputCost c.current + outputCost output + (0#usize).val = (5#usize).val + 1 ∧
      prepare c copyLimits two (refill c 2 (by decide)) = ok (closed c, .dispatch output 0#usize large) := by
  obtain ⟨r⟩ := native_field_pause_resume false bit useLast
  let c := atFive r
  let credit := refill c 2 (by decide)
  have denied := duplicate_refusal bit (!bit) 1#usize 11#usize
  obtain ⟨_, one, firstHeld, firstRun, _⟩ :=
    retry_refused c copyLimits (initialOwner c) (initialLedger c) rfl (stay c 0 (by decide) 3#usize)
      rfl rfl _ err denied
  obtain ⟨_, two, secondHeld, secondRun, _⟩ :=
    retry_refused c copyLimits one (firstRetry r) firstHeld (stay c 1 (by decide) 3#usize)
      rfl rfl _ err denied
  have largeTail : copyLimits credit.generation c.origin.fields (completed bit (!bit)) = large := released 2 bit (!bit)
  have nativeCall := largeTail.symm ▸ r.resumeRun.emitted
  have checked : RecordsChecked r.start.prepared.source := r.startSource ▸
    Minerva.Verification.Vave.ReceiptIndexedBind.Examples.checked false bit useLast
  obtain ⟨tail, resumed, run, _, original, last, read, extended, typed, _, balance⟩ :=
    completed_extends c copyLimits two (secondRetry r) secondHeld credit rfl rfl _ 0#usize
      (duplicate_return bit (!bit) 4#usize 0#usize 1#usize 11#usize rfl)
      invocations checked (one_tail r) (middle_wf r) _ _ _ nativeCall r.complete
  refine ⟨r, one, two, firstHeld, secondHeld, firstRun, secondRun,
    stale_grant c copyLimits two (secondRetry r) secondHeld _ (by change 1 < 2; decide), resumed,
    ⟨tail, ?_, original, last, read, extended⟩, typed, balance, ?_⟩
  · rw [largeTail] at run
    exact run
  · rw [(prepare_dispatch c copyLimits two (secondRetry r) secondHeld credit rfl rfl _ _
      (duplicate_return bit (!bit) 4#usize 0#usize 1#usize 11#usize rfl)).1, largeTail]

/-- A stable release gives the same returned native outcome across an
administrative retry. An attempt-dependent ceiling can pause or finish. -/
theorem attempt_sensitive_release (bit useLast : Bool) :
    ∃ r : Replay false bit useLast, ∃ one : Custody (atFive r) (permits (atFive r)),
      let c := atFive r
      let output := completed bit (!bit)
      let policy := fun (g : Nat) (fields : List Bool) (m : Substitution) =>
        if g = 0 then small else copyLimits g fields m
      (attempt c copyLimits (initialOwner c) (refill c 0 (by decide)) =
        attempt c copyLimits one (refill c 1 (by decide))) ∧
      (prepare c policy (initialOwner c) (stay c 0 (by decide) 3#usize) = ok (one, .refused c.current err)) ∧
      (attempt c policy (initialOwner c) (refill c 0 (by decide)) =
        ok (closed c, ok (.native output 0#usize (.Paused .PrefixLimit r.paused) r.middle ()))) ∧
      (attempt c policy one (refill c 1 (by decide)) =
        ok (closed c, ok (.native output 0#usize (.Stopped r.execution) r.after ()))) ∧
      r.middle.trace.val = [.Write 0#usize bit] ∧
      r.after.trace.val = [.Write 0#usize bit, .Write 0#usize (operand false bit useLast)] := by
  obtain ⟨r⟩ := native_field_pause_resume false bit useLast
  let c := atFive r
  let policy := fun (g : Nat) (fields : List Bool) (m : Substitution) =>
    if g = 0 then small else copyLimits g fields m
  let left := refill c 0 (by decide)
  let right := refill c 1 (by decide)
  have charged := duplicate_return bit (!bit) 4#usize 0#usize 1#usize 11#usize rfl
  obtain ⟨_, one, held, first, _⟩ :=
    retry_refused c policy (initialOwner c) (initialLedger c) rfl (stay c 0 (by decide) 3#usize)
      rfl rfl _ err (duplicate_refusal bit (!bit) 1#usize 11#usize)
  have stable := stable_release c copyLimits copyLimits (initialOwner c) one (initialLedger c) (firstRetry r)
    rfl held left right rfl rfl rfl rfl rfl _ _ charged rfl
  have afterRetry : policy 1 c.origin.fields (completed bit (!bit)) = large := released 1 bit (!bit)
  refine ⟨r, one, stable, first, (resume_return c policy (initialOwner c) (initialLedger c) rfl left
    rfl rfl _ _ charged _ _ _ r.denied).1, (resume_return c policy one (firstRetry r) held right
    rfl rfl _ _ charged _ _ _ ?_).1, r.writes⟩
  change Residual.resume_with invoker r.paused r.middle (policy 1 c.origin.fields (completed bit (!bit))) () = _
  rw [afterRetry]
  exact r.resumeRun.emitted

private def resultOf {c : Cut invoker copyRecipe} {policy : Cut invoker copyRecipe → Nat → Nat → Prop}
    (result : Result (Custody c policy × Result (Reply Unit Unit))) : Result (Reply Unit Unit) := do
  let (_, reply) ← result
  reply

/-- The uninterrupted cap-six path and cap five plus one fresh entry have
different intermediate balances. Their stable native outcome and output map agree. -/
theorem cap_six_agrees_after_refill (bit useLast : Bool) :
    ∃ r : Replay false bit useLast, ∃ two : Custody (atFive r) (permits (atFive r)),
      let poor := atFive r
      let rich := atSix r
      rich.origin = poor.origin ∧ rich.current = poor.current ∧ rich.balance ≠ poor.balance ∧
      attempt rich copyLimits (initialOwner rich) (stay rich 0 (by decide) 4#usize) =
        ok (closed rich, ok (.native (completed bit (!bit)) 0#usize (.Stopped r.execution) r.after ())) ∧
      resultOf (attempt rich copyLimits (initialOwner rich) (stay rich 0 (by decide) 4#usize)) =
        resultOf (attempt poor copyLimits two (refill poor 2 (by decide))) := by
  obtain ⟨r, _, two, _, _, _, _, _, recovered, _⟩ := insufficient_retry_and_refill bit useLast
  let rich := atSix r
  let direct := stay rich 0 (by decide) 4#usize
  have exactLimit : copyLimits direct.generation rich.origin.fields (completed bit (!bit)) = large :=
    released 0 bit (!bit)
  have returned := (resume_return rich copyLimits (initialOwner rich) (initialLedger rich) rfl direct rfl rfl _ _
    (duplicate_return bit (!bit) 4#usize 0#usize 1#usize 11#usize rfl)
    _ _ _ (exactLimit.symm ▸ r.resumeRun.emitted)).1
  exact ⟨r, two, rfl, rfl, by change 4#usize ≠ 3#usize; decide, returned, by rw [returned, recovered]; rfl⟩

/-- Changing the actual recorded bits changes the complete first map. The
crossed equal-cost map selects the low ceiling and the generated tail pauses. -/
theorem opposite_receipts_change_context :
    ∃ (left : Replay false true false) (right : Replay false false false),
      let a := atFive left
      let b := atFive right
      a.origin.fields = [true, false] ∧ b.origin.fields = [false, true] ∧
      a.current ≠ b.current ∧ outputCost a.current = outputCost b.current ∧
      copyLimits 0 a.origin.fields (completed true false) = large ∧
      copyLimits 0 a.origin.fields (completed false true) = small ∧
      copyLimits 0 b.origin.fields (completed false true) = large ∧
      Residual.resume_with invoker left.paused left.middle (copyLimits 0 a.origin.fields (completed false true)) () =
        ok (.Paused .PrefixLimit left.paused, left.middle, ()) := by
  obtain ⟨a⟩ := native_field_pause_resume false true false
  obtain ⟨b⟩ := native_field_pause_resume false false false
  refine ⟨a, b, rfl, rfl, ?_, rfl, released 0 true false, ?_, released 0 false true, a.denied⟩
  · intro same
    have contents := congrArg (fun m : Substitution => m.terms.val) same
    cases contents
  · rfl

/-- The owner runs a no-credit retry and an authorized refill. Every request
carries only its grant. The driver threads each actual returned state. -/
def retrySchedule (c : Cut invoker copyRecipe) : Result (Custody c (permits c) × List Publication) :=
  (initialOwner c).run copyLimits [stay c 0 (by decide) c.balance, stay c 1 (by decide) c.balance, refill c 2 (by decide)]

theorem returned_cut_drives_retry (bit useLast : Bool) :
    ∃ r : Replay false bit useLast,
      let c := atFive r
      retrySchedule c = ok (closed c, [.refused c.current err, .refused c.current err,
        .dispatch (completed bit (!bit)) 0#usize large]) := by
  obtain ⟨r, one, two, _, _, first, retry, _, _, _, _, _, published⟩ := insufficient_retry_and_refill bit useLast
  exact ⟨r, Custody.cons_return first (Custody.cons_return retry (Custody.cons_return published rfl))⟩

/-- An authorized zero-credit grant pricing the initial cut at four fails
against the actual state. Generation zero has its genuine balance and no prior credit. -/
theorem inflated_cap_five_balance_refused (bit useLast : Bool) :
    ∃ r : Replay false bit useLast, ∃ two : Custody (atFive r) (permits (atFive r)),
      let c := atFive r
      (¬ ∃ l : Ledger c (permits c), l.generation = 0 ∧ l.balance = 4#usize) ∧
      (prepare c copyLimits (initialOwner c) (stay c 0 (by decide) 4#usize) =
        ok (initialOwner c, .rejected)) ∧
      (attempt c copyLimits two (refill c 2 (by decide)) =
        ok (closed c, ok (.native (completed bit (!bit)) 0#usize (.Stopped r.execution) r.after ()))) := by
  obtain ⟨r, _, two, _, _, _, _, _, resumed, _⟩ := insufficient_retry_and_refill bit useLast
  let c := atFive r
  refine ⟨r, two, ?_, ?_, resumed⟩
  · rintro ⟨l, generation, balance⟩
    have reached := l.reached
    rw [generation, balance] at reached
    exact (by decide : (4#usize : Usize) ≠ 3#usize) (reached.at_zero c).1
  · rfl

/-- Replaying a saved grant after refusal adds no context step. Replaying the
successful grant and the original grant after handoff adds no native call. -/
theorem saved_grants_rejected_after_use (bit useLast : Bool) :
    ∃ r : Replay false bit useLast, ∃ two : Custody (atFive r) (permits (atFive r)),
      let c := atFive r
      let old := stay c 0 (by decide) 3#usize
      let retry := stay c 1 (by decide) 3#usize
      let credit := refill c 2 (by decide)
      (initialOwner c).run copyLimits [old, old, retry, credit, credit, old] =
        ok (closed c, [.refused c.current err, .rejected, .refused c.current err,
          .dispatch (completed bit (!bit)) 0#usize large, .rejected, .rejected]) ∧
      attempt c copyLimits two credit = ok (closed c, ok (.native (completed bit (!bit)) 0#usize
        (.Stopped r.execution) r.after ())) ∧
      Journal.receipt r.execution.journal 0#usize = ok (some r.first) ∧
      Journal.receipt r.execution.journal 1#usize = ok (some r.second) := by
  obtain ⟨r, one, two, held, _, first, retry, _, resumed, _, _, _, published⟩ := insufficient_retry_and_refill bit useLast
  let c := atFive r
  let old := stay c 0 (by decide) 3#usize
  let credit := refill c 2 (by decide)
  have stale := stale_grant c copyLimits one (firstRetry r) held old (by change 0 < 1; decide)
  have suffix := no_replay_after_dispatch c copyLimits credit published [credit, old]
  exact ⟨r, two, Custody.cons_return first (Custody.cons_return stale (Custody.cons_return retry suffix)), resumed, r.order⟩

private def outerResult {α : Type} (diverges : Bool) : Result α :=
  if diverges then .div else .fail .panic

/-- Script only the invocation boundary at the larger ceiling. The protected
factory produces the whole initial small-limit run, including its first receipt. -/
private def outerInvoker (diverges : Bool) : vave.continuation.protected.Invoker Unit Unit :=
  ⟨fun provider store program owner limits =>
    if limits.«prefix» = small.«prefix» then invoker.invoke provider store program owner limits
    else outerResult diverges⟩

private theorem small_run (diverges : Bool) {residual : Residual} {before after : desc.Store}
    {progress : Progress Unit} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    {provider final : Unit} (run : Run invoker small residual before provider progress after final receipts attempts) :
    Run (outerInvoker diverges) small residual before provider progress after final receipts attempts := by
  induction run with
  | completed r s i n size finished => exact .completed r s i n size finished
  | denied r s i n p t j e size within picked call =>
    exact .denied r s i n p t j e size within picked call
  | stopped r s i n k p t j receipt stop size within length filled advance distance picked call tagged =>
    exact .stopped r s i n k p t j receipt stop size within length filled advance distance picked call tagged
  | continued r s i n k p t j receipt owner selected progress after final commits attempts size within length filled
      advance distance picked call tagged returned selection finished tail ih =>
    exact .continued r s i n k p t j receipt owner selected progress after final commits attempts size within length
      filled advance distance picked call tagged returned selection finished ih

private theorem outer_law (diverges : Bool) : InvocationLaw (outerInvoker diverges) := by
  constructor
  · intro i store program owner limits err j after call
    by_cases ordinary : limits.«prefix» = small.«prefix»
    · exact invocations.denied i store program owner limits err j after (by simpa [outerInvoker, ordinary] using call)
    · cases diverges <;> simp [outerInvoker, ordinary, outerResult] at call
  · intro i store req owner limits receipt j after empty wf call
    by_cases ordinary : limits.«prefix» = small.«prefix»
    · exact invocations.returned i store req owner limits receipt j after empty wf
        (by simpa [outerInvoker, ordinary] using call)
    · cases diverges <;> simp [outerInvoker, ordinary, outerResult] at call

private def outerCut (diverges : Bool) (r : Replay false true false) : Cut (outerInvoker diverges) copyRecipe :=
  { atSix r with origin := { issued r with issued := small_run diverges r.pauseRun } }

private theorem outer_resume (diverges : Bool) (r : Replay false true false) :
    Residual.resume_with (outerInvoker diverges) r.paused r.middle large () = outerResult diverges := by
  obtain ⟨count, size, countVal, _⟩ := compiled_count r.start.prepared r.startCut.compiled
  have active := (r.pauseRun.end_at _ _ [] r.startCut).2
  have within : r.paused.next < count := by
    change r.paused.next.val < count.val
    simpa only [countVal] using active
  have actualSize : Prepared.invocations r.paused.prepared = ok count := by simpa only [r.cut.prepared_eq] using size
  have atPending (residual : Residual) (size : Prepared.invocations residual.prepared = ok count)
      (within : residual.next < count) (picked : Residual.pending residual = ok (Desc.Source.primitive .Append (operand false true false))) :
      Residual.resume_with (outerInvoker diverges) residual r.middle large () = outerResult diverges := by
    cases residual with
    | mk prepared index selected owner journal =>
      unfold Residual.resume_with Residual.resume_with_loop
      rw [loop.eq_1]
      dsimp only
      cases diverges with
      | false =>
        rw [body_failed (outerInvoker false) ⟨prepared, index, selected, owner, journal⟩ r.middle large ()
          count _ .panic size within picked rfl]
        rfl
      | true =>
        rw [body_diverged (outerInvoker true) ⟨prepared, index, selected, owner, journal⟩ r.middle large ()
          count _ size within picked rfl]
        rfl
  exact atPending r.paused actualSize within r.stillPending

/-- Starting with an actual append and denial, the generated large-limit
resume fails or diverges at its pending invocation. The prior publication
charged four entries and rejects the same request on the separate owner thread. -/
theorem outer_native_spends (diverges : Bool) :
    ∃ r : Replay false true false,
      let c := outerCut diverges r
      let grant := stay c 0 (by decide) 4#usize
      let output := completed true false
      InvocationLaw (outerInvoker diverges) ∧
      c.origin.first = r.first ∧ Journal.receipt c.origin.paused.journal 0#usize = ok (some r.first) ∧
      prepare c copyLimits (initialOwner c) grant = ok (closed c, .dispatch output 0#usize large) ∧
      outputCost output + (0#usize).val = c.balance.val + grant.credit ∧
      Residual.resume_with (outerInvoker diverges) c.origin.paused c.origin.middle large c.origin.provider =
        (if diverges then .div else .fail .panic) ∧
      attempt c copyLimits (initialOwner c) grant = ok (closed c, if diverges then .div else .fail .panic) ∧
      (initialOwner c).run copyLimits [grant, grant] = ok (closed c, [.dispatch output 0#usize large, .rejected]) := by
  obtain ⟨r⟩ := native_field_pause_resume false true false
  let c := outerCut diverges r
  let grant := stay c 0 (by decide) 4#usize
  let output := completed true false
  obtain ⟨published, _, _, _, charged⟩ := prepare_dispatch c copyLimits (initialOwner c) (initialLedger c) rfl
    grant rfl rfl output 0#usize (duplicate_return true false 4#usize 0#usize 1#usize 11#usize rfl)
  have ceiling : copyLimits grant.generation c.origin.fields output = large := released 0 true false
  rw [ceiling] at published
  have failed : Residual.resume_with (outerInvoker diverges) c.origin.paused c.origin.middle large c.origin.provider =
      outerResult diverges := outer_resume diverges r
  refine ⟨r, outer_law diverges, rfl, r.initiallyRecorded, published, charged, failed, ?_, ?_⟩
  · rw [dispatched_attempt c copyLimits published, failed]
    cases diverges <;> rfl
  · exact no_replay_after_dispatch c copyLimits grant published [grant]

end Minerva.Verification.ReceiptIndexedResume.Examples

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.copyRecipe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.copyRecipe

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.copyLimits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.copyLimits

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.display' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.display

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.equal_display_distinct_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.equal_display_distinct_pending

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.no_display_decoder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.no_display_decoder

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.insufficient_retry_and_refill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.insufficient_retry_and_refill

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.attempt_sensitive_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.attempt_sensitive_release

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.cap_six_agrees_after_refill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.cap_six_agrees_after_refill

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.opposite_receipts_change_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.opposite_receipts_change_context

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.retrySchedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.retrySchedule

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.returned_cut_drives_retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.returned_cut_drives_retry

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.inflated_cap_five_balance_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.inflated_cap_five_balance_refused

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.saved_grants_rejected_after_use' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.saved_grants_rejected_after_use

/-- info: 'Minerva.Verification.ReceiptIndexedResume.Examples.outer_native_spends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptIndexedResume.Examples.outer_native_spends

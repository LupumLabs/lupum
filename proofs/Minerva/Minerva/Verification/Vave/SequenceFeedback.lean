import Minerva.Transition.FeedbackHandoff
import Minerva.Verification.Vave.SequenceReadoutExamples

/-!
# Recurrent feedback at a generated Vave pause

After the parity source's first pause, the environment may leave the store quiet
or make one accepted write with the copied handle. Both possibilities share the
initial controller view. Each retry installs a natural-number provider budget and
calls the generated resume function through the checked fixture invoker. The public
retry record contains the issued budget, preparation error, and returned budget.
The caller forwards the opaque residual and exact store. There is no later outside
write, repair, handle replacement, or hidden store test.

Visits are returning generated calls at the Aeneas interface. The checked invoker
is a logical fixture. The certificate checks the returned data, trace, frame and
next entry at this boundary; it does not model allocator behavior or internal
production microsteps. A completed execution with the expected trace is accepted.
Continued safe pauses also satisfy the finite-prefix safety objective.
-/

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open MinervaOrder.Spine (LTS)
open Minerva.Transition

namespace Minerva.Verification.Vave.Sequence.Feedback

open Readout.Examples (budgeted checkedInvoker)
open FeedbackHandoff (Exits JointWith Post RespectsPairs SafeFrom)
open TypedExitTesting (Position)

abbrev invoker := budgeted checkedInvoker ()
abbrev Receipt := desc.prepared.Receipt
abbrev Error := desc.prepared.PrepareError Unit

def retryError (budget : Nat) : Error :=
  if budget = 0 then .Storage () else .StepCount

/-- Data of one shared pause with its actual producing run, quiet return, alias
transaction and every stale retry. `inhabited_fixture` supplies these data. -/
structure Fixture (limits : desc.prepared.Limits) where
  start : Residual
  initial : desc.Store
  paused : Residual
  middle : desc.Store
  interfered : desc.Store
  finalStore : desc.Store
  execution : Execution
  aliasOutcome : desc.Outcome
  renewed : Option desc.Handle
  first : Receipt
  later : List Receipt
  attempts : Nat
  initialRun : Run invoker limits start initial 1 (.Paused (.Storage ()) paused) middle 0 [first] 2
  quietRun : Run invoker limits paused middle 1 (.Stopped execution) finalStore 0 later attempts
  committed : receiptTrace ([first] ++ later) = [.Write 0#usize false, .Write 0#usize true]
  tailEvents : receiptTrace later = [.Write 0#usize true]
  completed : execution.stop = .Completed
  quietTrace : finalStore.trace.val = [.Write 0#usize false, .Write 0#usize true]
  aliasWrite : desc.Store.run middle (Desc.Source.primitive .Append true) paused.attempted
    (Slice.new Bool) = ok (.Ok (aliasOutcome, renewed), interfered)
  aliasTrace : aliasOutcome.trace.val = [.Write paused.attempted.key true]
  sameStoreTrace : interfered.trace.val = finalStore.trace.val
  stale : desc.Store.view interfered paused.attempted = ok (.Err .Stale)
  retry : ∀ b, Run invoker limits paused interfered b (.Paused (retryError b) paused)
    interfered b.pred [] 1

theorem inhabited_fixture (limits : desc.prepared.Limits) : Nonempty (Fixture limits) := by
  obtain ⟨p, m, s, a, x, outcome, renewed, start, quiet, done, trace, write, aliasTrace,
    stale, _, retry⟩ := Readout.Examples.same_pause_quiet_or_fenced limits
  obtain ⟨p', m', a', first, x', later, attempts, run₀, run₁, receipts, _, _⟩ :=
    Readout.Examples.paused_parity_trace limits
  have firstEq := Result.ok.inj (run₀.emitted.symm.trans start)
  simp only [Prod.mk.injEq] at firstEq
  obtain ⟨pEq, mEq, _⟩ := firstEq
  have equalPaused : p' = p := (Progress.Paused.inj pEq).2
  subst p'
  subst m'
  have secondEq := Result.ok.inj (run₁.emitted.symm.trans quiet)
  simp only [Prod.mk.injEq] at secondEq
  obtain ⟨xEq, storeEq, _⟩ := secondEq
  have equalExecution : x' = x := Progress.Stopped.inj xEq
  subst x'
  subst a'
  obtain ⟨_, room, _⟩ := Readout.Examples.fixture_premises 2#u64
  obtain ⟨owned, bits, _, attempted, _, _, ownsMid, _, _, handleKey, _, _, prefixBits,
    lengthBits, events, middleTrace, _⟩ :=
    Readout.run_pause_from (Readout.Examples.budgeted_law Readout.Examples.checked_law ()) run₀
      _ Readout.Examples.parity_compiled rfl Readout.Examples.parity_records_checked
      ⟨[false], [true]⟩ Readout.Examples.generated_parity_and_complement.1 false _ [] rfl
      (Readout.Examples.start_owns 2#u64) room (by
        intro op even odd rest first
        change (owned.Operation.Append, false, false) :: _ = (op, even, odd) :: rest at first
        have head := (List.cons.inj first).1
        simp only [Prod.mk.injEq] at head
        obtain ⟨rfl, rfl, rfl⟩ := head
        rfl)
  obtain ⟨bit, bitsEq⟩ := List.length_eq_one_iff.mp (show bits.length = 1 from lengthBits.symm)
  subst bits
  change receiptTrace [first] = [.Write 0#usize bit] at events
  have joined : receiptTrace [first] ++ receiptTrace later =
      [.Write 0#usize false, .Write 0#usize true] := by
    simpa only [receiptTrace, List.flatMap_append] using receipts
  rw [events] at joined
  have bitEq := (desc.Event.Write.inj (List.cons.inj joined).1).2
  subst bit
  have tailEvents := (List.cons.inj joined).2
  change m.trace.val = receiptTrace [first] at middleTrace
  have middleOne := middleTrace.trans events
  have gapRoom : ∀ state, desc.Store.view m p.attempted = ok (.Ok state) →
      Desc.StoreRunRoom m (Desc.Source.primitive .Append true) state := by
    intro state viewed
    rw [attempted, ownsMid.head] at viewed
    cases core.result.Result.Ok.inj (ok.inj viewed)
    constructor
    · change owned.state.prefix.val.length + 1 ≤ Usize.max
      change owned.state.prefix.val = [false] at prefixBits
      rw [prefixBits]
      scalar_tac
    · change m.trace.val.length + 2 * 1 ≤ Usize.max
      rw [middleOne]
      scalar_tac
  obtain ⟨ret, changed, actual, _, shape⟩ := Desc.store_run_total m p.attempted
    (Desc.Source.primitive .Append true) (Slice.new Bool) ownsMid.invariant.shape
    (Desc.admitted_scoped (Desc.Source.request .Append true).admitted) gapRoom
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (write.symm.trans actual))
  have aliasStore := shape.2.2.1
  have keyZero : p.attempted.key = 0#usize := (congrArg desc.Handle.key attempted).trans handleKey
  rw [middleOne, aliasTrace, keyZero] at aliasStore
  exact ⟨{
    start := _
    initial := _
    paused := p
    middle := m
    interfered := s
    finalStore := a
    execution := x
    aliasOutcome := outcome
    renewed := renewed
    first := first
    later := later
    attempts := attempts
    initialRun := run₀
    quietRun := run₁
    committed := receipts
    tailEvents := tailEvents
    completed := done
    quietTrace := trace
    aliasWrite := write
    aliasTrace := aliasTrace
    sameStoreTrace := aliasStore.trans trace.symm
    stale := stale
    retry := retry }⟩

structure Entrance where
  residual : Residual
  store : desc.Store

structure Notice where
  issued : Nat
  error : Error
  remaining : Nat

abbrev History := List Notice

structure Pause where
  notice : Notice
  entry : Entrance

structure Ending where
  issued : Nat
  execution : Execution
  store : desc.Store
  remaining : Nat

abbrev Cut := Position Entrance Ending Pause

def dispatch (issued : Nat) (progress : Progress Unit) (after : desc.Store) (remaining : Nat) : Cut :=
  match progress with
  | .Stopped x => .terminal ⟨issued, x, after, remaining⟩
  | .Paused err r => .handoff ⟨⟨issued, err, remaining⟩, ⟨r, after⟩⟩

variable {limits : desc.prepared.Limits}

def quiet (f : Fixture limits) : Entrance := ⟨f.paused, f.middle⟩
def fenced (f : Fixture limits) : Entrance := ⟨f.paused, f.interfered⟩

def Roots (f : Fixture limits) (h : History) (p : Entrance) : Prop :=
  h = [] ∧ (p = quiet f ∨ p = fenced f)

def Envelope (f : Fixture limits) (h : History) (p : Entrance) : Prop :=
  (h = [] ∧ p = quiet f) ∨ p = fenced f

def resume (limits : desc.prepared.Limits) (p : Entrance) (b : Nat) :=
  Residual.resume_with invoker p.residual p.store limits b

/-- The only rows are generated returns, including the exact remaining provider.
The private selector supplies just a budget, independently of the current store. -/
def visit (f : Fixture limits) : TypedExitTesting.Module Entrance Pause where
  State := Entrance
  Command := Nat
  Terminal := Ending
  Policy := Nat
  entry := id
  choose b _ := b
  legal _ _ := True
  row p b dst := ∃ progress after remaining,
    resume limits p b = ok (progress, after, remaining) ∧ dst = dispatch b progress after remaining
  safe p := p = quiet f ∨ p = fenced f
  acceptTerminal t := t.execution.stop = .Completed ∧
    t.store.trace.val = [.Write 0#usize false, .Write 0#usize true]
  safeHandoff r := desc.Store.view r.entry.store r.entry.residual.attempted = ok (.Err .Stale)

def wiring : FeedbackHandoff.Wiring Entrance Pause History Notice where
  next h o := o :: h
  safeEntry _ _ := True
  row _ _ r o p' := o = r.notice ∧ p' = r.entry
  safeRow _ p r _ p' := p' = p ∧ r.entry = p

/-- At a returning call the private cuts are exactly the entrance and its one
generated output. All fields of the returned tuple are determined by the call. -/
theorem reached_iff_return (f : Fixture limits) (p : Entrance) (b : Nat)
    {g : Progress Unit} {s : desc.Store} {k : Nat} (emits : resume limits p b = ok (g,s,k))
    (cut : Cut) :
    ((visit f).play b).Reach (.inside p) cut ↔ cut = .inside p ∨ cut = dispatch b g s k := by
  constructor
  · intro path
    induction path with
    | refl => exact .inl rfl
    | @tail src dst _ step ih =>
        obtain ⟨cmd, row⟩ := step
        rcases ih with rfl | rfl
        · obtain ⟨rfl, _, g', s', k', actual, rfl⟩ := row
          have equal := Result.ok.inj (actual.symm.trans emits)
          simp only [Prod.mk.injEq] at equal
          obtain ⟨rfl, rfl, rfl⟩ := equal
          exact .inr rfl
        · cases g <;> contradiction
  · rintro (rfl | rfl)
    · exact .refl _ _
    · exact LTS.Reach.single (a := b) ⟨rfl, trivial, g, s, k, emits, rfl⟩

private theorem checks_return (f : Fixture limits) (p : Entrance) (b : Nat) (F : Pause → Prop)
    {g : Progress Unit} {s : desc.Store} {k : Nat} (emits : resume limits p b = ok (g,s,k))
    (prior : p = quiet f ∨ p = fenced f)
    (accepted : (visit f).GoodCut b (dispatch b g s k) ∧
      match dispatch b g s k with | .handoff r => F r | _ => True) :
    (visit f).ExitOKWith b p F := by
  intro cut path
  rcases (reached_iff_return f p b emits cut).1 path with rfl | rfl
  · exact ⟨⟨prior, trivial, _, g, s, k, emits, rfl⟩, trivial⟩
  · cases g <;> exact accepted

def retryNotice (b : Nat) : Notice := ⟨b, retryError b, b.pred⟩

private theorem fenced_exit_iff (f : Fixture limits) (b : Nat) (r : Pause) :
    Exits (visit f) b (fenced f) r ↔ r = ⟨retryNotice b, fenced f⟩ := by
  change ((visit f).play b).Reach (.inside (fenced f)) (.handoff r) ↔ _
  exact (reached_iff_return f (fenced f) b (f.retry b).emitted (.handoff r)).trans <| by
    constructor
    · rintro (no | yes)
      · cases no
      · exact Position.handoff.inj yes
    · exact fun h => .inr (congrArg Position.handoff h)

private theorem quiet_no_exit (f : Fixture limits) (r : Pause) :
    ¬ Exits (visit f) (1 : Nat) (quiet f) r := by
  intro h
  rcases (reached_iff_return f (quiet f) 1 f.quietRun.emitted _).1 h with h | h <;> cases h

/-! The typed client reads only the projection of the retry notice for the
budget-one policy. The acceptance test never inspects a store, handle, or residual. -/

def allowed : Notice → Bool
  | ⟨b, .StepCount, remaining⟩ => decide (b = 1 ∧ remaining = 0)
  | _ => false

private def observation : TypedExitTesting.Interface where
  View := Bool
  State _ := Unit
  Command _ := Empty
  Response cmd := nomatch cmd
  next := fun {_} {cmd} _ => nomatch (show Empty from cmd)
  Terminal := Empty
  row _ cmd _ := nomatch cmd
  total _ cmd := nomatch cmd

private def filterTest : TypedExitTesting.Test observation :=
  ⟨0, fun bit => .halt bit⟩

private def accepts (r : Pause) : Prop := allowed r.notice = true
private def deliver (r : Pause) : Σ v : observation.View, observation.State v :=
  ⟨allowed r.notice, ()⟩

private theorem enforces (f : Fixture limits) (h : History) :
    JointWith (visit f) (1 : Nat) (Envelope f h) accepts := by
  rintro p (⟨_, rfl⟩ | rfl)
  · exact checks_return f (quiet f) 1 accepts f.quietRun.emitted (.inl rfl)
      ⟨⟨f.completed, f.quietTrace⟩, trivial⟩
  · exact checks_return f (fenced f) 1 accepts (f.retry 1).emitted (.inr rfl) ⟨f.stale, rfl⟩

private def paired (f : Fixture limits) (p : Entrance) (r : Pause) : Prop :=
  r.entry = p ∧ (accepts r → p = fenced f)

private theorem pairs (f : Fixture limits) (h : History) :
    RespectsPairs (visit f) (1 : Nat) (Envelope f h) (paired f) := by
  rintro p r (⟨_, rfl⟩ | rfl) exit
  · exact (quiet_no_exit f r exit).elim
  · obtain rfl := (fenced_exit_iff f 1 r).1 exit
    exact ⟨rfl, fun _ => rfl⟩

private def certificate (f : Fixture limits) :
    FeedbackHandoff.EnvelopeCertificate (visit f) wiring (· = filterTest) Empty.elim deliver
      (Roots f) where
  env := Envelope f
  filter _ := accepts
  compatible _ := paired f
  root_mem := by
    rintro h p ⟨rfl, rfl | rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr rfl
  entry_safe _ _ _ := trivial
  measured h := ⟨⟨filterTest, rfl, fun r => (TypedExitTesting.Client.mustPass_halt_iff
    (I := observation) (depth := 0) (view := allowed r.notice) Empty.elim () (allowed r.notice)).symm⟩,
    (1 : Nat), enforces f h⟩
  transfer _ p r _ _ pair := ⟨⟨r.notice, r.entry, rfl, rfl⟩,
    fun _ _ row => ⟨row.2.trans pair.1, pair.1⟩⟩
  closed _ p r _ _ _ accept pair row := .inr (row.2.trans (pair.1.trans (pair.2 accept)))

/-- A single budget-one selector runs safely from the joint root under any finite
number of genuine resumes, including the branch that keeps returning `Paused`. -/
theorem recurrent_safety (f : Fixture limits) :
    SafeFrom (visit f) wiring (fun _ => (1 : Nat)) (Roots f) :=
  FeedbackHandoff.safeFrom_of_enforces (certificate f) _ (enforces f) (pairs f)

abbrev Policy := History → Nat

def retryHistory (policy : Policy) (initial : History) : Nat → History
  | 0 => initial
  | n + 1 =>
    let h := retryHistory policy initial n
    retryNotice (policy h) :: h

private theorem fenced_step_iff (f : Fixture limits) (policy : Policy)
    (h : History) (o : Notice) (dst : History × Entrance) :
    (FeedbackHandoff.boundary (visit f) wiring policy).step (h, fenced f) o dst ↔
    o = retryNotice (policy h) ∧ dst = (o :: h, fenced f) := by
  constructor
  · rintro ⟨memory, r, exit, obs, next⟩
    obtain rfl := (fenced_exit_iff f (policy h) r).1 exit
    exact ⟨obs, Prod.ext memory next⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, _, (fenced_exit_iff f (policy h) _).2 rfl, rfl, rfl⟩

/-- Starting at any public history, every successive edge in this infinite stream
returns the exact stale residual, entire store and remaining provider. The driver
run on that edge attempts once and issues no receipt. -/
theorem infinite_returning_retries (f : Fixture limits) (policy : Policy) (initial : History)
    (n : Nat) :
    let h := retryHistory policy initial n
    let b := policy h
    (FeedbackHandoff.boundary (visit f) wiring policy).step (h, fenced f) (retryNotice b)
      (retryHistory policy initial (n + 1), fenced f) ∧
    Run invoker limits f.paused f.interfered b (.Paused (retryError b) f.paused)
      f.interfered b.pred [] 1 ∧
    resume limits (fenced f) b = ok (.Paused (retryError b) f.paused, f.interfered, b.pred) :=
  ⟨(fenced_step_iff f policy _ _ _).2 ⟨rfl, rfl⟩, f.retry _, (f.retry _).emitted⟩

/-- Every driver derivation of a stale retry has the canonical accounting. An
accepted first invocation would contradict the actual denied invocation at the
same generated pending program. -/
theorem fenced_run_exact (f : Fixture limits) (b : Nat)
    {g : Progress Unit} {after : desc.Store} {left n : Nat} {receipts : List Receipt}
    (run : Run invoker limits f.paused f.interfered b g after left receipts n) :
    g = .Paused (retryError b) f.paused ∧ after = f.interfered ∧ left = b.pred ∧
      receipts = [] ∧ n = 1 := by
  have known := f.retry b
  obtain ⟨rfl, rfl, rfl⟩ := run.return_unique known
  refine ⟨rfl, rfl, rfl, ?_⟩
  generalize hres : f.paused = r at known run
  generalize hs : f.interfered = store at known run
  generalize herr : retryError b = err at known run
  generalize hleft : b.pred = spent at known run
  cases known with
  | denied _ _ _ _ program _ _ _ _ _ deniedPick deniedCall =>
    cases run with
    | denied => exact ⟨rfl, rfl⟩
    | continued _ _ _ _ _ other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ picked call =>
      have progEq := Result.ok.inj (deniedPick.symm.trans picked)
      subst other
      have impossible := Result.ok.inj (deniedCall.symm.trans call)
      cases impossible

/-- The two stores expose the same ordered writes. Only the quiet resume supplied
the tail write's receipt; on the other branch it belongs to the alias transaction. -/
theorem same_trace_distinct_receipts (f : Fixture limits) (b : Nat) :
    f.finalStore.trace.val = f.interfered.trace.val ∧
    receiptTrace f.later = [.Write 0#usize true] ∧
    f.aliasOutcome.trace.val = [.Write f.paused.attempted.key true] ∧
    ∀ g after left receipts attempts,
      Run invoker limits f.paused f.interfered b g after left receipts attempts →
        receipts = [] ∧ attempts = 1 := by
  exact ⟨f.sameStoreTrace.symm, f.tailEvents, f.aliasTrace,
    fun _ _ _ _ _ run => (fenced_run_exact f b run).2.2.2⟩

/-- All reachable retry entries from the stale gap are precisely the prefixes of
the displayed stream, including when a controller repeatedly changes the budget. -/
theorem fenced_reach_iff (f : Fixture limits) (policy : Policy) (initial : History)
    (dst : History × Entrance) :
    (FeedbackHandoff.boundary (visit f) wiring policy).Reach (initial, fenced f) dst ↔
      ∃ n, dst = (retryHistory policy initial n, fenced f) := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨0, rfl⟩
    | tail _ step ih =>
      obtain ⟨n, rfl⟩ := ih
      obtain ⟨o, edge⟩ := step
      obtain ⟨rfl, dstEq⟩ := (fenced_step_iff f policy _ o _).1 edge
      exact ⟨n + 1, dstEq⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact .refl _ _
    | succ n ih => exact LTS.Reach.tail ih (infinite_returning_retries f policy initial n).1

def CanStop (f : Fixture limits) (policy : Policy) (h : History) (p : Entrance) : Prop :=
  ∃ (dst : History × Entrance) (t : Ending),
    (FeedbackHandoff.boundary (visit f) wiring policy).Reach (h,p) dst ∧
    ((visit f).play (policy dst.1)).Reach (.inside dst.2) (.terminal t)

/-- No stopped return of any kind occurs at any reachable retry after the real
alias transaction. -/
theorem fenced_cannot_stop (f : Fixture limits) (policy : Policy) (initial : History) :
    ¬ CanStop f policy initial (fenced f) := by
  rintro ⟨dst, t, path, stopped⟩
  obtain ⟨n, rfl⟩ := (fenced_reach_iff f policy initial dst).1 path
  rcases (reached_iff_return f (fenced f) _ (f.retry _).emitted _).1 stopped with eq | eq <;> cases eq

/-- The two root frames have a common producing pause. A quiet budget-one call
reaches the accepted completion. After the alias write, every public budget policy
has an infinite returning execution and cannot reach completion. -/
theorem safe_without_sure_completion (limits : desc.prepared.Limits) :
    ∃ f : Fixture limits, SafeFrom (visit f) wiring (fun _ => (1 : Nat)) (Roots f) ∧
      CanStop f (fun _ => 1) [] (quiet f) ∧
      ∀ policy : Policy, ¬ CanStop f policy [] (fenced f) := by
  obtain ⟨f⟩ := inhabited_fixture limits
  refine ⟨f, recurrent_safety f, ?_, fun policy => fenced_cannot_stop f policy []⟩
  exact ⟨([], quiet f), ⟨1, f.execution, f.finalStore, 0⟩, .refl _ _,
    (reached_iff_return f (quiet f) 1 f.quietRun.emitted _).2 (.inr rfl)⟩

end Minerva.Verification.Vave.Sequence.Feedback

import Minerva.Verification.Desc.ResourceRealization.Sequence

/-!
Neutral unary shells are reference descriptors, not allocating native wrappers.
Their machine descends to one actual native selector and either rebuilds from
its actual saved leaf or retires the reserved shells after acceptance. Native
calls are atomic here; no pre-body custody or recursive-language refinement is
claimed. Public owner status is separate from spending the original entry.
-/

open Aeneas Aeneas.Std Result
open affectio

namespace Minerva.Verification.Desc.ResourceRealization.Forwarding

open _root_.Desc _root_.Desc.FrameSchedule

inductive Descriptor where
  | leaf (once : desc.Once)
  | forward (inner : Descriptor)

def erase : Descriptor → desc.Once
  | .leaf once => once
  | .forward inner => erase inner

def depth : Descriptor → ℕ
  | .leaf _ => 0
  | .forward inner => depth inner + 1

/-- The receipt contains only the reserved shell count, never another entry right. -/
def rebuild : ℕ → Descriptor → Descriptor
  | 0, saved => saved
  | n + 1, saved => rebuild n (.forward saved)

theorem rebuild_forward (n : ℕ) (saved : Descriptor) :
    rebuild n (.forward saved) = .forward (rebuild n saved) := by
  induction n generalizing saved with
  | zero => rfl
  | succ n ih => exact ih (.forward saved)

theorem rebuild_original (outer : Descriptor) :
    rebuild (depth outer) (.leaf (erase outer)) = outer := by
  induction outer with
  | leaf _ => rfl
  | forward inner ih => simpa [depth, erase, rebuild, rebuild_forward] using congrArg Descriptor.forward ih

theorem erase_rebuild (receipt : ℕ) (saved : Descriptor) : erase (rebuild receipt saved) = erase saved := by
  induction receipt generalizing saved with
  | zero => rfl
  | succ n ih => exact ih (.forward saved)

theorem depth_rebuild (receipt : ℕ) (saved : Descriptor) : depth (rebuild receipt saved) = receipt + depth saved := by
  induction receipt generalizing saved with
  | zero => simp [rebuild]
  | succ n ih => rw [rebuild, ih, depth]; omega

inductive Selector where
  | force
  | discard

def Success : Selector → Type
  | .force => desc.Outcome × Option desc.Handle
  | .discard => Unit

abbrev NativeResult (selector : Selector) :=
  core.result.Result (Success selector) (desc.Refusal × desc.Once)

abbrev RefResult (selector : Selector) :=
  core.result.Result (Success selector) (desc.Refusal × Descriptor)

def nativeCall : (selector : Selector) → desc.Once → desc.Store → Result (NativeResult selector × desc.Store)
  | .force, once, store => desc.Once.force once store
  | .discard, once, store => desc.Once.discard once store

/-- The refusal lift uses the actual backend return, not a saved original leaf. -/
def liftResult (outer : Descriptor) : {selector : Selector} → NativeResult selector → RefResult selector
  | _, .Err (reason, saved) => .Err (reason, rebuild (depth outer) (.leaf saved))
  | _, .Ok payload => .Ok payload

inductive Label where
  | admin
  | invoke
  deriving DecidableEq

inductive Phase (selector : Selector) where
  | descend (focus : Descriptor) (receipt : ℕ) (store : desc.Store)
  | restore (saved : Descriptor) (receipt : ℕ) (reason : desc.Refusal) (store : desc.Store)
  | cleanup (receipt : ℕ) (payload : Success selector) (store : desc.Store)
  | done (result : RefResult selector) (store : desc.Store)

/-- Every primitive invocation is witnessed by its actual generated equation.
Only descent/restoration/cleanup are administrative; they never edit the store. -/
inductive Step (selector : Selector) : Phase selector → Label → Phase selector → Prop where
  | descend {inner receipt store} :
      Step selector (.descend (.forward inner) receipt store) .admin (.descend inner (receipt + 1) store)
  | refused {once receipt store after reason saved}
      (called : nativeCall selector once store = ok (.Err (reason, saved), after)) :
      Step selector (.descend (.leaf once) receipt store) .invoke
        (.restore (.leaf saved) receipt reason after)
  | accepted {once receipt store after payload}
      (called : nativeCall selector once store = ok (.Ok payload, after)) :
      Step selector (.descend (.leaf once) receipt store) .invoke (.cleanup receipt payload after)
  | restore {saved receipt reason store} :
      Step selector (.restore saved (receipt + 1) reason store) .admin
        (.restore (.forward saved) receipt reason store)
  | restored {saved reason store} :
      Step selector (.restore saved 0 reason store) .admin (.done (.Err (reason, saved)) store)
  | cleanup {receipt payload store} :
      Step selector (.cleanup (receipt + 1) payload store) .admin (.cleanup receipt payload store)
  | cleaned {payload store} :
      Step selector (.cleanup 0 payload store) .admin (.done (.Ok payload) store)

def phaseStore : {selector : Selector} → Phase selector → desc.Store
  | _, .descend _ _ store | _, .restore _ _ _ store | _, .cleanup _ _ store | _, .done _ store => store

/-- Reserved shells retain only the one focused leaf; cleanup has no unentered offer. -/
def reserved : {selector : Selector} → Phase selector → Option Descriptor
  | _, .descend focus receipt _ | _, .restore focus receipt _ _ => some (rebuild receipt focus)
  | _, .done (.Err (_, saved)) _ => some saved
  | _, _ => none

theorem Step.admin_store {selector : Selector} {first last : Phase selector}
    (h : Step selector first .admin last) : phaseStore first = phaseStore last := by
  cases h <;> rfl

theorem Step.admin_receipt {selector : Selector} {first last : Phase selector}
    (h : Step selector first .admin last) : reserved first = reserved last := by
  cases h <;> rfl

inductive Run (selector : Selector) : Phase selector → List Label → Phase selector → Prop where
  | nil {phase} : Run selector phase [] phase
  | cons {first middle last label labels} (step : Step selector first label middle)
      (tail : Run selector middle labels last) : Run selector first (label :: labels) last

theorem Run.append {selector : Selector} {first middle last : Phase selector} {pre post : List Label}
    (a : Run selector first pre middle) (b : Run selector middle post last) :
    Run selector first (pre ++ post) last := by
  induction a with
  | nil => exact b
  | cons step _ ih => exact .cons step (ih b)

/-- The bound counts actual reference transitions; no physical stack capacity is inferred. -/
def rank : {selector : Selector} → Phase selector → ℕ
  | _, .descend focus receipt _ => 2 * depth focus + receipt + 2
  | _, .restore _ receipt _ _ | _, .cleanup receipt _ _ => receipt + 1
  | _, .done _ _ => 0

theorem Step.rank_eq {selector : Selector} {first last : Phase selector} {label : Label}
    (h : Step selector first label last) : rank first = rank last + 1 := by
  cases h <;> simp [rank, depth]
  all_goals omega

theorem Run.rank_length {selector : Selector} {first last : Phase selector} {labels : List Label}
    (h : Run selector first labels last) : rank first = rank last + labels.length := by
  induction h with
  | nil => simp
  | cons step tail ih => rw [step.rank_eq, ih]; simp; omega

private theorem descend_run (selector : Selector) (outer : Descriptor) (receipt : ℕ) (store : desc.Store) :
    Run selector (.descend outer receipt store) (List.replicate (depth outer) .admin)
      (.descend (.leaf (erase outer)) (receipt + depth outer) store) := by
  induction outer generalizing receipt with
  | leaf _ => simpa [depth, erase] using (Run.nil (selector := selector) (phase := .descend (.leaf _) receipt store))
  | forward inner ih =>
      have later := ih (receipt + 1)
      have result := Run.cons (Step.descend (selector := selector)) later
      have sum : receipt + 1 + depth inner = receipt + (depth inner + 1) := by omega
      simpa only [depth, erase, List.replicate_succ, sum] using result

private theorem restore_run (selector : Selector) (saved : Descriptor) (receipt : ℕ)
    (reason : desc.Refusal) (store : desc.Store) :
    Run selector (.restore saved receipt reason store) (List.replicate (receipt + 1) .admin)
      (.done (.Err (reason, rebuild receipt saved)) store) := by
  induction receipt generalizing saved with
  | zero => exact .cons .restored .nil
  | succ n ih =>
      simpa [rebuild, List.replicate_succ] using
        Run.cons (Step.restore (selector := selector)) (ih (.forward saved))

private theorem cleanup_run (selector : Selector) (receipt : ℕ) (payload : Success selector) (store : desc.Store) :
    Run selector (.cleanup receipt payload store) (List.replicate (receipt + 1) .admin)
      (.done (.Ok payload) store) := by
  induction receipt with
  | zero => exact .cons .cleaned .nil
  | succ n ih => simpa [List.replicate_succ] using Run.cons (Step.cleanup (selector := selector)) ih

def labels (outer : Descriptor) : List Label :=
  List.replicate (depth outer) .admin ++ .invoke :: List.replicate (depth outer + 1) .admin

/-- Canonical execution descends, invokes exactly once, and restores or cleans up.
No equivalence is defined by erasure: these are actual `Step` derivations. -/
theorem normalize_of_call {selector : Selector} (outer : Descriptor) {store after : desc.Store}
    {result : NativeResult selector}
    (called : nativeCall selector (erase outer) store = ok (result, after)) :
    Run selector (.descend outer 0 store) (labels outer) (.done (liftResult outer result) after) := by
  have first := descend_run selector outer 0 store
  simp only [Nat.zero_add] at first
  cases result with
  | Err pair =>
      obtain ⟨reason, saved⟩ := pair
      exact first.append (.cons (.refused called) (restore_run selector (.leaf saved) (depth outer) reason after))
  | Ok payload =>
      exact first.append (.cons (.accepted called) (cleanup_run selector (depth outer) payload after))

theorem labels_counts (outer : Descriptor) :
    (labels outer).count .invoke = 1 ∧ (labels outer).count .admin = 2 * depth outer + 1 ∧
      (labels outer).length = 2 * depth outer + 2 := by
  simp [labels, List.count_replicate]
  omega

/-- Every completed derivation has the same explicit total transition bound. -/
theorem completed_length {selector : Selector} {outer : Descriptor} {store after : desc.Store}
    {events : List Label} {result : RefResult selector}
    (run : Run selector (.descend outer 0 store) events (.done result after)) :
    events.length = 2 * depth outer + 2 := by
  simpa [rank] using run.rank_length.symm

/-- Remaining invocations in this attempt, not a count of live entry rights. -/
def pending : {selector : Selector} → Phase selector → ℕ
  | _, .descend _ _ _ => 1
  | _, _ => 0

private theorem Step.pending_eq {selector : Selector} {first last : Phase selector} {label : Label}
    (h : Step selector first label last) : pending first = pending last + [label].count .invoke := by
  cases h <;> rfl

theorem Run.pending_count {selector : Selector} {first last : Phase selector} {events : List Label}
    (h : Run selector first events last) : pending first = pending last + events.count .invoke := by
  induction h with
  | nil => simp
  | @cons first middle last label events step tail ih =>
      rw [step.pending_eq, ih]
      cases label <;> simp
      all_goals omega

private theorem count_partition (events : List Label) :
    events.count .admin + events.count .invoke = events.length := by
  induction events with
  | nil => rfl
  | cons label rest ih =>
      cases label <;> simp_all
      all_goals omega

/-- Every completed operational attempt, not just the canonical witness, invokes
the leaf exactly once and obeys the explicit administrative bound. -/
theorem completed_counts {selector : Selector} {outer : Descriptor} {store after : desc.Store}
    {events : List Label} {result : RefResult selector}
    (run : Run selector (.descend outer 0 store) events (.done result after)) :
    events.count .invoke = 1 ∧ events.count .admin = 2 * depth outer + 1 := by
  have calls : events.count .invoke = 1 := by simpa [pending] using run.pending_count.symm
  have length := completed_length run
  have partition := count_partition events
  exact ⟨calls, by omega⟩

theorem Step.deterministic {selector : Selector} {first left right : Phase selector} {a b : Label}
    (h₁ : Step selector first a left) (h₂ : Step selector first b right) :
    a = b ∧ left = right := by
  cases h₁ <;> cases h₂ <;> simp_all

def IsDone : {selector : Selector} → Phase selector → Prop
  | _, .done _ _ => True
  | _, _ => False

private theorem done_no_step {selector : Selector} {first last : Phase selector} {label : Label}
    (terminal : IsDone first) (step : Step selector first label last) : False := by
  cases step <;> exact terminal

theorem Run.terminal_unique {selector : Selector} {first left right : Phase selector}
    {pre post : List Label} (h₁ : Run selector first pre left) (h₂ : Run selector first post right)
    (leftDone : IsDone left) (rightDone : IsDone right) : pre = post ∧ left = right := by
  induction h₁ generalizing post right with
  | nil =>
      cases h₂ with
      | nil => exact ⟨rfl, rfl⟩
      | cons step _ => exact False.elim (done_no_step leftDone step)
  | cons firstStep tail ih =>
      cases h₂ with
      | nil => exact False.elim (done_no_step rightDone firstStep)
      | cons secondStep later =>
          obtain ⟨rfl, rfl⟩ := firstStep.deterministic secondStep
          obtain ⟨same, endpoint⟩ := ih later leftDone rightDone
          exact ⟨congrArg (List.cons _) same, endpoint⟩

/-- Soundness and completeness against an actual native call retain the whole
endpoint store and selector-specific result, including the returned saved leaf. -/
theorem correspondence_of_call {selector : Selector} (outer : Descriptor) {store after : desc.Store}
    {native : NativeResult selector}
    (called : nativeCall selector (erase outer) store = ok (native, after))
    {events : List Label} {result : RefResult selector} {finish : desc.Store} :
    Run selector (.descend outer 0 store) events (.done result finish) ↔
      events = labels outer ∧ result = liftResult outer native ∧ finish = after := by
  constructor
  · intro executed
    obtain ⟨same, endpoint⟩ := executed.terminal_unique (normalize_of_call outer called) trivial trivial
    have fields := Phase.done.inj endpoint
    exact ⟨same, fields.1, fields.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact normalize_of_call outer called

def command : Selector → Command
  | .force => .force
  | .discard => .discard

def nativeReply : (selector : Selector) → NativeResult selector → Reply
  | .force, result => .force result
  | .discard, result => .discard result

def nativeHolding : (selector : Selector) → desc.Once → NativeResult selector → Holding
  | .force, once, result => Holding.ofForce once result
  | .discard, once, result => Holding.ofDiscard once result

/-- Ghost origin of an actual accepted atomic selector. This is not terminal
public consumption, and its fields assume no desired forwarding or custody law. -/
structure EntryOrigin (selector : Selector) (once : desc.Once) (before after : desc.Store)
    (payload : Success selector) (state : desc.State) (frame : List Claim) : Prop where
  owned : Realizes before (.suspended once) (.live state) frame
  admitted : Admissible before (command selector) (.suspended once) (.live state)
  called : nativeCall selector once before = ok (.Ok payload, after)

/-- Both old selector calls are refused with the exact original saved leaf and
unchanged endpoint store, even when the accepted force returned a live owner. -/
theorem EntryOrigin.old_refused {selector : Selector} {once : desc.Once} {before after : desc.Store}
    {payload : Success selector} {state : desc.State} {frame : List Claim}
    (origin : EntryOrigin selector once before after payload state frame) :
    desc.Once.force once after = ok (.Err (.Stale, once), after) ∧
      desc.Once.discard once after = ok (.Err (.Stale, once), after) := by
  cases selector with
  | force =>
      obtain ⟨result, target, call, post⟩ := origin.owned.force origin.admitted.1 origin.admitted.2
      have actual := origin.called
      change desc.Once.force once before = ok (.Ok payload, after) at actual
      rw [actual] at call
      cases call
      exact ⟨post.2.2.2.1, post.2.2.2.2.1⟩
  | discard =>
      have post := discard_realizes origin.owned origin.admitted origin.called
      have stale := post.1.2.stale
      dsimp only [owner] at stale
      exact ⟨force_refused stale, discard_refused stale⟩

/-- Full native postconditions instantiate the new origin only in its actual
accepted branch. Refusal returns the backend's real saved leaf. -/
theorem native_realizes {selector : Selector} {once : desc.Once} {store after : desc.Store}
    {state : desc.State} {frame : List Claim} {result : NativeResult selector}
    (owned : Realizes store (.suspended once) (.live state) frame)
    (ready : Admissible store (command selector) (.suspended once) (.live state))
    (called : nativeCall selector once store = ok (result, after)) :
    Realizes after (nativeHolding selector once result)
      (nextStatus (.live state) (nativeReply selector result)) frame ∧
    after.trace.val = store.trace.val ++ events (.suspended once) state (nativeReply selector result) ∧
    match result with
    | .Err (_, saved) => saved = once ∧ after = store
    | .Ok payload => EntryOrigin selector once store after payload state frame := by
  cases selector with
  | force =>
      obtain ⟨r, target, call, post⟩ := owned.force ready.1 ready.2
      change desc.Once.force once store = ok (result, after) at called
      rw [called] at call
      cases call
      have realized := force_realizes owned ready.1 ready.2 called
      refine ⟨realized.1, realized.2.1, ?_⟩
      cases result with
      | Err _ => exact post
      | Ok payload => exact ⟨owned, ready, called⟩
  | discard =>
      obtain ⟨r, target, call, post⟩ := owned.discard ready
      change desc.Once.discard once store = ok (result, after) at called
      rw [called] at call
      cases call
      have realized := discard_realizes owned ready called
      refine ⟨realized.1, realized.2.1, ?_⟩
      cases result with
      | Err _ => exact post
      | Ok payload => exact ⟨owned, ready, called⟩

theorem EntryOrigin.public_endpoint {selector : Selector} {once : desc.Once} {before after : desc.Store}
    {payload : Success selector} {state : desc.State} {frame : List Claim}
    (origin : EntryOrigin selector once before after payload state frame) :
    Realizes after (nativeHolding selector once (.Ok payload))
      (nextStatus (.live state) (nativeReply selector (.Ok payload))) frame ∧
    after.trace.val = before.trace.val ++ events (.suspended once) state (nativeReply selector (.Ok payload)) := by
  have post := native_realizes origin.owned origin.admitted origin.called
  exact ⟨post.1, post.2.1⟩

private theorem exists_native {selector : Selector} {once : desc.Once} {store : desc.Store}
    {state : desc.State} {frame : List Claim}
    (owned : Realizes store (.suspended once) (.live state) frame)
    (ready : Admissible store (command selector) (.suspended once) (.live state)) :
    ∃ result after, nativeCall selector once store = ok (result, after) := by
  cases selector with
  | force =>
      obtain ⟨result, after, call, _⟩ := owned.force ready.1 ready.2
      exact ⟨result, after, call⟩
  | discard =>
      obtain ⟨result, after, call, _⟩ := owned.discard ready
      exact ⟨result, after, call⟩

/-- An admitted attempt normalizes with the exact native endpoint and complete
payload. The actual saved leaf plus receipt reconstructs the exact outer value. -/
theorem attempt_normalizes (selector : Selector) (outer : Descriptor) {store : desc.Store}
    {state : desc.State} {frame : List Claim}
    (owned : Realizes store (.suspended (erase outer)) (.live state) frame)
    (ready : Admissible store (command selector) (.suspended (erase outer)) (.live state)) :
    ∃ result after,
      nativeCall selector (erase outer) store = ok (result, after) ∧
      Run selector (.descend outer 0 store) (labels outer) (.done (liftResult outer result) after) ∧
      Realizes after (nativeHolding selector (erase outer) result)
        (nextStatus (.live state) (nativeReply selector result)) frame ∧
      after.trace.val = store.trace.val ++ events (.suspended (erase outer)) state (nativeReply selector result) ∧
      match result with
      | .Err (reason, saved) => saved = erase outer ∧ after = store ∧
          liftResult outer result = .Err (reason, outer)
      | .Ok payload => EntryOrigin selector (erase outer) store after payload state frame := by
  obtain ⟨result, after, called⟩ := exists_native owned ready
  obtain ⟨realized, trace, post⟩ := native_realizes owned ready called
  refine ⟨result, after, called, normalize_of_call outer called, realized, trace, ?_⟩
  cases result with
  | Err pair =>
      obtain ⟨reason, saved⟩ := pair
      exact ⟨post.1, post.2, by simp [liftResult, post.1, rebuild_original]⟩
  | Ok payload => exact post

def wrapResult : {selector : Selector} → RefResult selector → RefResult selector
  | _, .Err (reason, saved) => .Err (reason, .forward saved)
  | _, .Ok payload => .Ok payload

def unwrapResult : {selector : Selector} → RefResult selector → RefResult selector
  | _, .Err (reason, .forward saved) => .Err (reason, saved)
  | _, result => result

theorem unwrap_wrap {selector : Selector} (result : RefResult selector) :
    unwrapResult (wrapResult result) = result := by
  cases result <;> rfl

theorem lift_forward {selector : Selector} (outer : Descriptor) (result : NativeResult selector) :
    liftResult (.forward outer) result = wrapResult (liftResult outer result) := by
  cases result <;> simp [liftResult, wrapResult, depth, rebuild, rebuild_forward]

/-- Forwarding is proved by actual runs and the same actual native call, with
the correct outer refusal packet. Accepted payloads are unchanged. -/
theorem forwarding_of_call {selector : Selector} (outer : Descriptor) {store after : desc.Store}
    {result : NativeResult selector}
    (called : nativeCall selector (erase outer) store = ok (result, after)) :
    Run selector (.descend outer 0 store) (labels outer) (.done (liftResult outer result) after) ∧
    Run selector (.descend (.forward outer) 0 store) (labels (.forward outer))
      (.done (wrapResult (liftResult outer result)) after) := by
  exact ⟨normalize_of_call outer called, by
    simpa only [lift_forward] using normalize_of_call (.forward outer) called⟩

/-- Cancellation follows from operational uniqueness and receipt reconstruction,
not from defining an observation quotient by erasure. -/
theorem cancel_forward_result {selector : Selector} (outer : Descriptor) {store after finish : desc.Store}
    {native : NativeResult selector} {result : RefResult selector} {events : List Label}
    (called : nativeCall selector (erase outer) store = ok (native, after))
    (executed : Run selector (.descend (.forward outer) 0 store) events (.done result finish)) :
    unwrapResult result = liftResult outer native ∧ finish = after := by
  obtain ⟨_, rfl, rfl⟩ := (correspondence_of_call (.forward outer) called).mp executed
  exact ⟨by rw [lift_forward, unwrap_wrap], rfl⟩

/-- Recover the actual native result of an observed completed attempt. -/
theorem completed_native {selector : Selector} {outer : Descriptor} {store after : desc.Store}
    {state : desc.State} {frame : List Claim} {events : List Label} {result : RefResult selector}
    (owned : Realizes store (.suspended (erase outer)) (.live state) frame)
    (ready : Admissible store (command selector) (.suspended (erase outer)) (.live state))
    (executed : Run selector (.descend outer 0 store) events (.done result after)) :
    ∃ native, nativeCall selector (erase outer) store = ok (native, after) ∧
      result = liftResult outer native := by
  obtain ⟨native, target, called⟩ := exists_native owned ready
  obtain ⟨_, same, endpoint⟩ := (correspondence_of_call outer called).mp executed
  subst target
  exact ⟨native, called, same⟩

theorem completed_refusal {selector : Selector} {outer saved : Descriptor} {store after : desc.Store}
    {state : desc.State} {frame : List Claim} {events : List Label} {reason : desc.Refusal}
    (owned : Realizes store (.suspended (erase outer)) (.live state) frame)
    (ready : Admissible store (command selector) (.suspended (erase outer)) (.live state))
    (executed : Run selector (.descend outer 0 store) events (.done (.Err (reason, saved)) after)) :
    saved = outer ∧ after = store ∧
      nativeCall selector (erase outer) store = ok (.Err (reason, erase saved), after) := by
  obtain ⟨native, called, same⟩ := completed_native owned ready executed
  cases native with
  | Ok payload => simp [liftResult] at same
  | Err pair =>
      obtain ⟨why, leaf⟩ := pair
      have post := (native_realizes owned ready called).2.2
      simp only [liftResult, core.result.Result.Err.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, eqSaved⟩ := same
      have exactOuter : saved = outer := by simpa [post.1, rebuild_original] using eqSaved
      exact ⟨exactOuter, post.2, by simpa [post.1, exactOuter] using called⟩

theorem completed_accepted {selector : Selector} {outer : Descriptor} {store after : desc.Store}
    {state : desc.State} {frame : List Claim} {events : List Label} {payload : Success selector}
    (owned : Realizes store (.suspended (erase outer)) (.live state) frame)
    (ready : Admissible store (command selector) (.suspended (erase outer)) (.live state))
    (executed : Run selector (.descend outer 0 store) events (.done (.Ok payload) after)) :
    EntryOrigin selector (erase outer) store after payload state frame := by
  obtain ⟨native, called, same⟩ := completed_native owned ready executed
  cases native with
  | Err _ => simp [liftResult] at same
  | Ok actual =>
      have : payload = actual := by simpa [liftResult] using same
      subst actual
      exact ⟨owned, ready, called⟩

abbrev Response := (selector : Selector) × RefResult selector

inductive Endpoint where
  | available (outer : Descriptor) (store : desc.Store)
  | entered (selector : Selector) (once : desc.Once) (payload : Success selector) (store : desc.Store)

/-- A finite interaction may retry either selector only after startup refusal.
Acceptance is the last response of the old offer, even for a domain refusal. -/
inductive History : Descriptor → desc.Store → List Response → Endpoint → Prop where
  | stop {outer store} : History outer store [] (.available outer store)
  | refused {outer store selector events reason saved after responses finish}
      (attempt : Run selector (.descend outer 0 store) events (.done (.Err (reason, saved)) after))
      (tail : History saved after responses finish) :
      History outer store (⟨selector, .Err (reason, saved)⟩ :: responses) finish
  | entered {outer store selector events payload after}
      (attempt : Run selector (.descend outer 0 store) events (.done (.Ok payload) after)) :
      History outer store [⟨selector, .Ok payload⟩] (.entered selector (erase outer) payload after)

def EndpointOwns (outer : Descriptor) (store : desc.Store) (state : desc.State) (frame : List Claim) :
    Endpoint → Prop
  | .available saved after => saved = outer ∧ after = store ∧
      Realizes after (.suspended (erase saved)) (.live state) frame
  | .entered selector once payload after => once = erase outer ∧
      EntryOrigin selector once store after payload state frame ∧
      Realizes after (nativeHolding selector once (.Ok payload))
        (nextStatus (.live state) (nativeReply selector (.Ok payload))) frame ∧
      after.trace.val = store.trace.val ++ events (.suspended once) state (nativeReply selector (.Ok payload))

theorem History.realizes {outer : Descriptor} {store : desc.Store} {responses : List Response}
    {finish : Endpoint} {state : desc.State} {frame : List Claim}
    (history : History outer store responses finish)
    (owned : Realizes store (.suspended (erase outer)) (.live state) frame)
    (ready : ∀ selector, Admissible store (command selector) (.suspended (erase outer)) (.live state)) :
    EndpointOwns outer store state frame finish := by
  induction history with
  | stop => exact ⟨rfl, rfl, owned⟩
  | refused attempt tail ih =>
      obtain ⟨rfl, rfl, _⟩ := completed_refusal owned (ready _) attempt
      exact ih owned ready
  | entered attempt =>
      have origin := completed_accepted owned (ready _) attempt
      exact ⟨rfl, origin, origin.public_endpoint⟩

def eraseResult : {selector : Selector} → RefResult selector → NativeResult selector
  | _, .Err (reason, saved) => .Err (reason, erase saved)
  | _, .Ok payload => .Ok payload

def historySchedule (responses : List Response) : Schedule 1 :=
  responses.map (fun response => (0, command response.1))

def historyReplies (responses : List Response) : List (Fin 1 × Reply) :=
  responses.map (fun response => (0, nativeReply response.1 (eraseResult response.2)))

def endpointStore : Endpoint → desc.Store
  | .available _ store | .entered _ _ _ store => store

def endpointHolding : Endpoint → Holding
  | .available outer _ => .suspended (erase outer)
  | .entered selector once payload _ => nativeHolding selector once (.Ok payload)

private theorem step_of_native {selector : Selector} {once : desc.Once} {store after : desc.Store}
    {result : NativeResult selector} (called : nativeCall selector once store = ok (result, after)) :
    step (command selector) (.suspended once) store =
      ok ((nativeReply selector result, nativeHolding selector once result), after) := by
  cases selector with
  | force =>
      change desc.Once.force once store = ok (result, after) at called
      change (desc.Once.force once store >>= fun pair =>
        ok ((Reply.force pair.1, Holding.ofForce once pair.1), pair.2)) = _
      rw [called]
      rfl
  | discard =>
      change desc.Once.discard once store = ok (result, after) at called
      change (desc.Once.discard once store >>= fun pair =>
        ok ((Reply.discard pair.1, Holding.ofDiscard once pair.1), pair.2)) = _
      rw [called]
      rfl

private theorem refused_along {selector : Selector} {once : desc.Once} {store : desc.Store}
    {state : desc.State} {frame : List Claim} {reason : desc.Refusal}
    (owned : Realizes store (.suspended once) (.live state) frame)
    (ready : Admissible store (command selector) (.suspended once) (.live state))
    (called : nativeCall selector once store = ok (.Err (reason, once), store)) :
    Sequence.Along frame [(0, command selector)] (.suspended once) (.live state) store
      [(0, nativeReply selector (.Err (reason, once)))] [(once.handle.key, [])] (.suspended once) store := by
  have call := step_of_native called
  cases selector <;>
    exact .cons owned ready call (by simp [emitted, events, nativeReply]) rfl
      (fun _ => ⟨rfl, rfl⟩) (.nil owned)

private theorem accepted_along {selector : Selector} {once : desc.Once} {before after : desc.Store}
    {state : desc.State} {frame : List Claim} {payload : Success selector}
    (origin : EntryOrigin selector once before after payload state frame) :
    Sequence.Along frame [(0, command selector)] (.suspended once) (.live state) before
      [(0, nativeReply selector (.Ok payload))]
      [(once.handle.key, events (.suspended once) state (nativeReply selector (.Ok payload)))]
      (nativeHolding selector once (.Ok payload)) after := by
  have call := step_of_native origin.called
  have post := origin.public_endpoint
  refine .cons origin.owned origin.admitted call post.2 ?_ ?_ (.nil post.1)
  · cases selector <;> trivial
  · cases selector <;> exact False.elim

/-- Finite selector interactions reuse the existing runner and its per-step
authority evidence. No duplicate native execution language is introduced. -/
theorem History.native_along {outer : Descriptor} {store : desc.Store} {responses : List Response}
    {finish : Endpoint} {state : desc.State} {frame : List Claim}
    (history : History outer store responses finish)
    (owned : Realizes store (.suspended (erase outer)) (.live state) frame)
    (ready : ∀ selector, Admissible store (command selector) (.suspended (erase outer)) (.live state)) :
    ∃ log, Sequence.Along frame (historySchedule responses) (.suspended (erase outer)) (.live state) store
      (historyReplies responses) log (endpointHolding finish) (endpointStore finish) := by
  induction history with
  | stop => exact ⟨[], .nil owned⟩
  | @refused outer store selector events reason saved after responses finish attempt tail ih =>
      obtain ⟨sameOuter, sameStore, called⟩ := completed_refusal owned (ready selector) attempt
      subst saved
      subst after
      obtain ⟨log, later⟩ := ih owned ready
      have first := refused_along owned (ready selector) called
      have unchanged : Sequence.statusAfter (.live state)
          [(0, nativeReply selector (.Err (reason, erase outer)))] = .live state := by
        cases selector <;> rfl
      rw [← unchanged] at later
      exact ⟨_, first.append later⟩
  | entered attempt =>
      have origin := completed_accepted owned (ready _) attempt
      exact ⟨_, accepted_along origin⟩

theorem History.native_run {outer : Descriptor} {store : desc.Store} {responses : List Response}
    {finish : Endpoint} {state : desc.State} {frame : List Claim}
    (history : History outer store responses finish)
    (owned : Realizes store (.suspended (erase outer)) (.live state) frame)
    (ready : ∀ selector, Admissible store (command selector) (.suspended (erase outer)) (.live state)) :
    ∃ log, exec (historySchedule responses) (fun _ => .suspended (erase outer)) store =
        ok ((historyReplies responses, log, fun _ => endpointHolding finish), endpointStore finish) ∧
      Realizes (endpointStore finish) (endpointHolding finish)
        (Sequence.statusAfter (.live state) (historyReplies responses)) frame ∧
      (endpointStore finish).trace.val = store.trace.val ++ flatten log := by
  obtain ⟨log, along⟩ := history.native_along owned ready
  have call := along.exec_eq
  exact ⟨log, call, along.endpoint,
    (trace_eq_flatten _ _ _ _ _ _ _ owned.frame.invariant.shape call).2⟩

/-- All requested choices run while the offer remains available. Acceptance
stops at a prefix; a zero-attempt available history cannot skip nonempty input. -/
def Follows (choices : List Selector) (responses : List Response) : Endpoint → Prop
  | .available _ _ => responses.map Sigma.fst = choices
  | .entered _ _ _ _ => ∃ unused, choices = responses.map Sigma.fst ++ unused

private theorem exists_history (choices : List Selector) {outer : Descriptor} {store : desc.Store}
    {state : desc.State} {frame : List Claim}
    (owned : Realizes store (.suspended (erase outer)) (.live state) frame)
    (ready : ∀ selector, Admissible store (command selector) (.suspended (erase outer)) (.live state)) :
    ∃ responses finish, History outer store responses finish ∧ Follows choices responses finish := by
  induction choices with
  | nil => exact ⟨[], .available outer store, .stop, rfl⟩
  | cons selector rest ih =>
      obtain ⟨result, after, _, executed, _, _, post⟩ := attempt_normalizes selector outer owned (ready selector)
      cases result with
      | Err pair =>
          obtain ⟨reason, saved⟩ := pair
          have refused : Run selector (.descend outer 0 store) (labels outer)
              (.done (.Err (reason, outer)) store) := by simpa [post.2.1, post.2.2] using executed
          obtain ⟨responses, finish, history, follows⟩ := ih
          refine ⟨⟨selector, .Err (reason, outer)⟩ :: responses, finish, .refused refused history, ?_⟩
          cases finish with
          | available _ _ => exact congrArg (List.cons selector) follows
          | entered _ _ _ _ =>
              obtain ⟨unused, same⟩ := follows
              exact ⟨unused, congrArg (List.cons selector) same⟩
      | Ok payload =>
          exact ⟨[⟨selector, .Ok payload⟩], .entered selector (erase outer) payload after,
            .entered executed, rest, rfl⟩

/-- Finite clients are normalized, not merely assumed to have a completed run.
The result does not imply progress for an unbounded refusal/retry client. -/
theorem finite_client (choices : List Selector) {outer : Descriptor} {store : desc.Store}
    {state : desc.State} {frame : List Claim}
    (owned : Realizes store (.suspended (erase outer)) (.live state) frame)
    (ready : ∀ selector, Admissible store (command selector) (.suspended (erase outer)) (.live state)) :
    ∃ responses finish, History outer store responses finish ∧ Follows choices responses finish ∧
      EndpointOwns outer store state frame finish := by
  obtain ⟨responses, finish, history, follows⟩ := exists_history choices owned ready
  exact ⟨responses, finish, history, follows, history.realizes owned ready⟩

end Minerva.Verification.Desc.ResourceRealization.Forwarding

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Descriptor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Descriptor

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.erase

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.depth' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.depth

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.rebuild' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.rebuild

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.rebuild_forward' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.rebuild_forward

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.rebuild_original' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.rebuild_original

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.erase_rebuild' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.erase_rebuild

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.depth_rebuild' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.depth_rebuild

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Selector' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Selector

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Success

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.NativeResult' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.NativeResult

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.RefResult' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.RefResult

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.nativeCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.nativeCall

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.liftResult' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.liftResult

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Label' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Label

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Phase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Phase

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Step

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.phaseStore' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.phaseStore

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.reserved' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.reserved

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Step.admin_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Step.admin_store

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Step.admin_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Step.admin_receipt

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Run

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Run.append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Run.append

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.rank' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.rank

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Step.rank_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Step.rank_eq

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Run.rank_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Run.rank_length

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.labels' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.labels

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.normalize_of_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.normalize_of_call

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.labels_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.labels_counts

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.completed_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.completed_length

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.pending' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.pending

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Run.pending_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Run.pending_count

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.completed_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.completed_counts

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Step.deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Step.deterministic

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.IsDone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.IsDone

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Run.terminal_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Run.terminal_unique

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.correspondence_of_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.correspondence_of_call

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.command' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.command

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.nativeReply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.nativeReply

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.nativeHolding' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.nativeHolding

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.EntryOrigin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.EntryOrigin

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.EntryOrigin.old_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.EntryOrigin.old_refused

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.native_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.native_realizes

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.EntryOrigin.public_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.EntryOrigin.public_endpoint

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.attempt_normalizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.attempt_normalizes

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.wrapResult' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.wrapResult

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.unwrapResult' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.unwrapResult

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.unwrap_wrap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.unwrap_wrap

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.lift_forward' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.lift_forward

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.forwarding_of_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.forwarding_of_call

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.cancel_forward_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.cancel_forward_result

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.completed_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.completed_native

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.completed_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.completed_refusal

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.completed_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.completed_accepted

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Response' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Response

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Endpoint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Endpoint

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.History' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.History

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.EndpointOwns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.EndpointOwns

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.History.realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.History.realizes

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.eraseResult' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.eraseResult

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.historySchedule' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.historySchedule

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.historyReplies' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.historyReplies

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.endpointStore' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.endpointStore

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.endpointHolding' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.endpointHolding

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.History.native_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.History.native_along

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.History.native_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.History.native_run

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.Follows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.Follows

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Forwarding.finite_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Forwarding.finite_client

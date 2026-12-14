import Minerva.Transition.FixedCapNormal
import Minerva.Transition.PairedReplyPeaks
import Std.Data.HashSet.Lemmas

set_option autoImplicit false

/-! # Executable fixed-cap queries for an exact priced table

The table supplies all paired outcomes and fees at each state. A command's
budget test scans every alternative before advancing the selected reply.
Saturation discards numerical peaks but preserves support and source reasons.
-/

namespace Minerva.Transition.FixedCapTableEvaluation

open TypedExitTesting PairedRowSpend PairedRowBudget FixedCapHistory FixedCapNormal

universe i
variable {I : Interface.{i}} {p : Pricing I} {v : I.View} {b : Nat}

private abbrev Body (I : Interface.{i}) (b : Nat) (v : I.View) :=
  (I.State v → Bool) ⊕ Peaks I b v

private def bodySupported (body : Body I b v) (s : I.State v) : Bool :=
  match body with
  | .inl support => support s
  | .inr peaks => (peaks s).isSome

def supported (n : Node I b v) (s : I.State v) : Bool := bodySupported n.2 s

theorem supported_iff (n : Node I b v) (s : I.State v) :
    supported n s = true ↔ ∃ k, (decode n).history s k := by
  obtain ⟨seen, support | peaks⟩ := n
  · change support s = true ↔ ∃ k : Nat, support s = true ∧ k = 0
    simp
  · change (peaks s).isSome = true ↔ ∃ k, (peaks s).map Fin.val = some k
    cases peaks s <;> simp

private def bodyLive (T : Table p) (body : Body I b v) : Bool :=
  (T.states v).any (bodySupported body)

def live (T : Table p) (n : Node I b v) : Bool := bodyLive T n.2

theorem live_iff (T : Table p) (n : Node I b v) :
    live T n = true ↔ Eval p n .live := by
  change (T.states v).any (supported n) = true ↔ Live (decode n).history
  simp only [List.any_eq_true, supported_iff, Live]
  exact ⟨fun ⟨s, _, k, hit⟩ => ⟨s, k, hit⟩, fun ⟨s, k, hit⟩ => ⟨s, T.allStates s, k, hit⟩⟩

theorem seen_iff (p : Pricing I) (n : Node I b v) (z : I.Terminal) :
    n.1 z = true ↔ Eval p n (.seen z) := by
  obtain ⟨seen, support | peaks⟩ := n <;> rfl

private def bodyWithin (body : Body I b v) : Bool :=
  match body with
  | .inl _ => false
  | .inr _ => true

def within (n : Node I b v) : Bool := bodyWithin n.2

theorem within_iff (p : Pricing I) (n : Node I b v) :
    within n = true ↔ Eval p n .within := by
  obtain ⟨seen, support | peaks⟩ := n
  · simp [within, bodyWithin, Eval, Query.Holds, decode]
  · change true = true ↔ True ∧ Within peaks.history b
    exact ⟨fun _ => ⟨True.intro, fun _ _ h => peaks.history_le h⟩, fun _ => rfl⟩

private def bodyWithinAfter (T : Table p) (body : Body I b v) (a : I.Command v) : Bool :=
  match body with
  | .inl _ => false
  | .inr peaks => affordable T peaks a

def withinAfter (T : Table p) (n : Node I b v) (a : I.Command v) : Bool := bodyWithinAfter T n.2 a

theorem withinAfter_iff (T : Table p) (n : Node I b v) (a : I.Command v) :
    withinAfter T n a = true ↔ Eval p n (.withinAfter a) := by
  change withinAfter T n a = true ↔ WithinAfter p b (decode n) a
  rw [withinAfter_iff_rows]
  obtain ⟨seen, support | peaks⟩ := n
  · simp [withinAfter, bodyWithinAfter, decode]
  · simpa only [withinAfter, bodyWithinAfter, decode, true_and] using affordable_iff T peaks a

/-- Collect each actual outcome at a supported source. The cost test and
peak update still use the full paired rows in their original source cells. -/
private def outcomes (T : Table p) (body : Body I b v) (a : I.Command v) : List (Outcome a) :=
  ((T.states v).filter (bodySupported body)).flatMap fun s => (T.rows s a).map Prod.fst

private theorem mem_outcomes_iff (T : Table p) (n : Node I b v) (a : I.Command v) (o : Outcome a) :
    o ∈ outcomes T n.2 a ↔ ∃ s k, (decode n).history s k ∧ I.row s a o := by
  simp only [outcomes, List.mem_flatMap, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨s, ⟨_, hit⟩, ⟨⟨_, inc⟩, row, rfl⟩⟩
    obtain ⟨k, present⟩ := (supported_iff n s).1 hit
    exact ⟨s, k, present, (p.project ..).2 ⟨inc, (T.exactRow ..).1 row⟩⟩
  · rintro ⟨s, k, present, row⟩
    obtain ⟨inc, paid⟩ := (p.project ..).1 row
    exact ⟨s, ⟨T.allStates s, (supported_iff n s).2 ⟨k, present⟩⟩,
      ⟨(o, inc), (T.exactRow ..).2 paid, rfl⟩⟩

private def terminalOf {a : I.Command v} : Outcome a → Option I.Terminal
  | .inl _ => none
  | .inr z => some z

private theorem mem_terminalOf {a : I.Command v} (os : List (Outcome a)) (z : I.Terminal) :
    z ∈ os.filterMap terminalOf ↔ (Sum.inr z : Outcome a) ∈ os := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, mem, hit⟩
    cases o with
    | inl _ => cases hit
    | inr reason =>
      have same : reason = z := Option.some.inj hit
      exact same ▸ mem
  · intro mem
    exact ⟨.inr z, mem, rfl⟩

private def emittedReasons {a : I.Command v} [DecidableEq I.Terminal] [Hashable I.Terminal]
    (os : List (Outcome a)) : Std.HashSet I.Terminal :=
  Std.HashSet.ofList (os.filterMap terminalOf)

@[macro_inline] private def addReasons [DecidableEq I.Terminal] [Hashable I.Terminal]
    (seen : I.Terminal → Bool) (emitted : Std.HashSet I.Terminal) : I.Terminal → Bool :=
  fun z => seen z || emitted.contains z

@[macro_inline] def sourceAt (T : Table p) (n : Node I b v) (a : I.Command v)
    [DecidableEq I.Terminal] [Hashable I.Terminal] : I.Terminal → Bool :=
  let emitted := emittedReasons (outcomes T n.2 a)
  addReasons n.1 emitted

theorem sourceAt_iff (T : Table p) (n : Node I b v) (a : I.Command v) [DecidableEq I.Terminal] [Hashable I.Terminal]
    (z : I.Terminal) : sourceAt T n a z = true ↔ Eval p n (.sourceAt a z) := by
  change sourceAt T n a z = true ↔ ReasonAt (decode n) a z
  simp only [sourceAt, addReasons, emittedReasons, Bool.or_eq_true, ← Std.HashSet.mem_iff_contains,
    Std.HashSet.mem_ofList, List.contains_iff_mem, mem_terminalOf,
    mem_outcomes_iff, ReasonAt, LocalReason]
  exact or_congr (seen_iff p n z) Iff.rfl

private def targetOf {a : I.Command v} (r : I.Response a) [DecidableEq (I.Response a)] :
    Outcome a → Option (I.State (I.next r))
  | .inl ⟨q, t⟩ => if same : q = r then some (same ▸ t) else none
  | .inr _ => none

private theorem targetOf_eq_some {a : I.Command v} (r : I.Response a) [DecidableEq (I.Response a)]
    (o : Outcome a) (t : I.State (I.next r)) :
    targetOf r o = some t ↔ o = .inl ⟨r, t⟩ := by
  constructor
  · cases o with
    | inl rt =>
      obtain ⟨q, u⟩ := rt
      intro hit
      by_cases same : q = r
      · subst q
        have eq : u = t := by simpa [targetOf] using hit
        subst u
        rfl
      · simp [targetOf, same] at hit
    | inr reason => simp [targetOf]
  · rintro rfl
    simp [targetOf]

@[macro_inline] private def targetSupport {S : Type i} [DecidableEq S] [Hashable S]
    (ts : List S) : S → Bool :=
  let targets := Std.HashSet.ofList ts
  fun t => targets.contains t

@[macro_inline] private def arrivingSupport {a : I.Command v} (r : I.Response a)
    [DecidableEq (I.Response a)] [DecidableEq (I.State (I.next r))] [Hashable (I.State (I.next r))]
    (os : List (Outcome a)) : I.State (I.next r) → Bool :=
  targetSupport (os.filterMap (targetOf r))

private theorem arrivingSupport_iff (T : Table p) (n : Node I b v) (a : I.Command v) (r : I.Response a)
    [DecidableEq (I.Response a)] [DecidableEq (I.State (I.next r))] [Hashable (I.State (I.next r))]
    (t : I.State (I.next r)) :
    arrivingSupport r (outcomes T n.2 a) t = true ↔
      ∃ s k, (decode n).history s k ∧ I.row s a (.inl ⟨r, t⟩) := by
  simp only [arrivingSupport, targetSupport, ← Std.HashSet.mem_iff_contains, Std.HashSet.mem_ofList,
    List.contains_iff_mem, List.mem_filterMap, targetOf_eq_some, exists_eq_right, mem_outcomes_iff]

private def selectedTargets (T : Table p) (body : Body I b v) (a : I.Command v)
    (r : I.Response a) [DecidableEq (I.Response a)] : List (I.State (I.next r)) :=
  ((T.states v).filter (bodySupported body)).flatMap fun s =>
    (T.rows s a).filterMap fun row => targetOf r row.1

private theorem selectedTargets_eq (T : Table p) (body : Body I b v) (a : I.Command v)
    (r : I.Response a) [DecidableEq (I.Response a)] :
    selectedTargets T body a r = (outcomes T body a).filterMap (targetOf r) := by
  simp only [selectedTargets, outcomes, List.filterMap_flatMap, List.filterMap_map,
    Function.comp_def]

-- Build the selected reply's index before returning its lookup.
private def advanceBody (T : Table p) (body : Body I b v) (a : I.Command v) (r : I.Response a)
    [DecidableEq (I.Response a)] [DecidableEq (I.State (I.next r))] [Hashable (I.State (I.next r))] :
    Body I b (I.next r) :=
  match body with
  | .inl _ => .inl (targetSupport (selectedTargets T body a r))
  | .inr peaks =>
    if ok : affordable T peaks a = true then .inr (advancePeaks T peaks a r ok)
    else .inl (targetSupport (selectedTargets T body a r))

/-- Evaluate the exact selected reply while keeping the budget and source
reasons from every outcome of the issued command. -/
@[macro_inline] def step (T : Table p) (n : Node I b v) (a : I.Command v) (r : I.Response a)
    [DecidableEq I.Terminal] [Hashable I.Terminal] [DecidableEq (I.Response a)] [DecidableEq (I.State (I.next r))]
    [Hashable (I.State (I.next r))] :
    Node I b (I.next r) :=
  (sourceAt T n a, advanceBody T n.2 a r)

private theorem next_saturated (T : Table p) (n : Node I b v) (a : I.Command v) (r : I.Response a)
    [DecidableEq (I.Response a)] [DecidableEq (I.State (I.next r))]
    [Hashable (I.State (I.next r))]
    (blocked : ¬ withinAfter T n a = true) :
    (FixedCapNormal.next p n a r).2 = .inl (arrivingSupport r (outcomes T n.2 a)) := by
  have noFit : ¬ WithinAfter p b (decode n) a := fun h => blocked ((withinAfter_iff T n a).2 h)
  obtain ⟨bits, eq, support⟩ := saturated_step (decode n) a r noFit
  have same : bits = arrivingSupport r (outcomes T n.2 a) :=
    funext fun t => Bool.eq_iff_iff.2 ((support t).trans (arrivingSupport_iff T n a r t).symm)
  simpa only [FixedCapNormal.next, same] using eq

theorem step_eq_next (T : Table p) (n : Node I b v) (a : I.Command v) (r : I.Response a)
    [DecidableEq I.Terminal] [Hashable I.Terminal] [DecidableEq (I.Response a)] [DecidableEq (I.State (I.next r))]
    [Hashable (I.State (I.next r))] :
    step T n a r = FixedCapNormal.next p n a r := by
  apply Prod.ext
  · funext z
    apply Bool.eq_iff_iff.2
    change sourceAt T n a z = true ↔ (normalize b (FixedCapHistory.step p b (decode n) a r)).1 z = true
    rw [sourceAt_iff]
    classical
    simp [Eval, Query.Holds, normalize, FixedCapHistory.step]
  · obtain ⟨seen, bits | peaks⟩ := n
    · simpa only [step, advanceBody, selectedTargets_eq, arrivingSupport] using
        (next_saturated T (seen, .inl bits) a r (by simp [withinAfter, bodyWithinAfter])).symm
    · by_cases ok : affordable T peaks a = true
      · simpa only [step, advanceBody, dif_pos ok] using (next_affordable T seen peaks a r ok).symm
      · simpa only [step, advanceBody, dif_neg ok, selectedTargets_eq, arrivingSupport] using
          (next_saturated T (seen, .inr peaks) a r ok).symm

variable [stateEq : ∀ w, DecidableEq (I.State w)]
  [stateHash : ∀ w, Hashable (I.State w)]

/-- A command's final probes and its typed children share the same row results. -/
structure CommandScan {I : Interface.{i}} [DecidableEq I.Terminal] [Hashable I.Terminal]
    (b : Nat) {v : I.View} (a : I.Command v) where
  emitted : Std.HashSet I.Terminal
  reasons : I.Terminal → Bool
  fits : Bool
  child : (r : I.Response a) → Node I b (I.next r)

private def saturatedScan {a : I.Command v} [DecidableEq I.Terminal] [Hashable I.Terminal]
    [DecidableEq (I.Response a)] [Hashable (I.Response a)] (emitted : Std.HashSet I.Terminal)
    (reasons : I.Terminal → Bool) (os : List (Outcome a)) : CommandScan b a :=
  let support := prepareSupport os
  ⟨emitted, reasons, false, fun r => (reasons, .inl (support r))⟩

/-- Prepare source reasons, affordability, and every typed successor for one command. -/
def scan (T : Table p) (n : Node I b v) (a : I.Command v)
    [DecidableEq I.Terminal] [Hashable I.Terminal] [DecidableEq (I.Response a)] [Hashable (I.Response a)] :
    CommandScan b a :=
  let os := outcomes T n.2 a
  let emitted := emittedReasons os
  let reasons := addReasons n.1 emitted
  match n.2 with
  | .inl _ => saturatedScan emitted reasons os
  | .inr peaks =>
    if ok : affordable T peaks a = true then
      let children := preparePeaks T peaks a ok
      ⟨emitted, reasons, true, fun r => (reasons, .inr (children r))⟩
    else saturatedScan emitted reasons os

theorem scan_reasons (T : Table p) (n : Node I b v) (a : I.Command v)
    [DecidableEq I.Terminal] [Hashable I.Terminal] [DecidableEq (I.Response a)] [Hashable (I.Response a)] :
    (scan T n a).reasons = sourceAt T n a := by
  obtain ⟨seen, bits | peaks⟩ := n
  · rfl
  · by_cases ok : affordable T peaks a = true <;> simp [scan, saturatedScan, sourceAt, ok]

theorem scan_reason (T : Table p) (n : Node I b v) (a : I.Command v)
    [DecidableEq I.Terminal] [Hashable I.Terminal] [DecidableEq (I.Response a)] [Hashable (I.Response a)]
    (z : I.Terminal) :
    (scan T n a).reasons z = (n.1 z || (scan T n a).emitted.contains z) := by
  obtain ⟨seen, bits | peaks⟩ := n
  · rfl
  · by_cases ok : affordable T peaks a = true <;> simp [scan, saturatedScan, addReasons, ok]

theorem scan_fits (T : Table p) (n : Node I b v) (a : I.Command v)
    [DecidableEq I.Terminal] [Hashable I.Terminal] [DecidableEq (I.Response a)] [Hashable (I.Response a)] :
    (scan T n a).fits = withinAfter T n a := by
  obtain ⟨seen, bits | peaks⟩ := n
  · rfl
  · by_cases ok : affordable T peaks a = true <;>
      simp [scan, saturatedScan, withinAfter, bodyWithinAfter, ok]

private theorem prepareSupport_eq_arrivingSupport {a : I.Command v} [DecidableEq (I.Response a)]
    [Hashable (I.Response a)] (r : I.Response a) (os : List (Outcome a)) :
    prepareSupport os r = arrivingSupport r os := by
  funext t
  apply Bool.eq_iff_iff.2
  rw [prepareSupport_iff]
  simp only [arrivingSupport, targetSupport, ← Std.HashSet.mem_iff_contains, Std.HashSet.mem_ofList,
    List.contains_iff_mem, List.mem_filterMap, targetOf_eq_some, exists_eq_right]

theorem scan_child (T : Table p) (n : Node I b v) (a : I.Command v)
    [DecidableEq I.Terminal] [Hashable I.Terminal] [DecidableEq (I.Response a)] [Hashable (I.Response a)]
    (r : I.Response a) : (scan T n a).child r = step T n a r := by
  obtain ⟨seen, bits | peaks⟩ := n
  · simp only [scan, saturatedScan, step, advanceBody, sourceAt, prepareSupport_eq_arrivingSupport,
      selectedTargets_eq, arrivingSupport]
  · by_cases ok : affordable T peaks a = true
    · simp only [scan, step, advanceBody, sourceAt, dif_pos ok, preparePeaks_eq_advancePeaks]
    · simp only [scan, saturatedScan, step, advanceBody, sourceAt, dif_neg ok,
        prepareSupport_eq_arrivingSupport, selectedTargets_eq, arrivingSupport]

variable [responseEq : ∀ {w} (a : I.Command w), DecidableEq (I.Response a)] [DecidableEq I.Terminal]

private def hasReason (T : Table p) (body : Body I b v) (a : I.Command v) (z : I.Terminal) : Bool :=
  (T.states v).any fun s =>
    bodySupported body s && (T.rows s a).any fun row => decide (terminalOf row.1 = some z)

omit stateEq stateHash responseEq in
private theorem hasReason_iff (T : Table p) (n : Node I b v) (a : I.Command v) (z : I.Terminal) :
    hasReason T n.2 a z = true ↔ z ∈ (outcomes T n.2 a).filterMap terminalOf := by
  simp only [hasReason, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_filterMap,
    outcomes, List.mem_flatMap, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨s, listed, reached, row, hasRow, terminal⟩
    exact ⟨row.1, ⟨s, ⟨listed, reached⟩, row, hasRow, rfl⟩, terminal⟩
  · rintro ⟨o, ⟨s, ⟨listed, reached⟩, row, hasRow, rfl⟩, terminal⟩
    exact ⟨s, listed, reached, row, hasRow, terminal⟩

omit stateEq stateHash responseEq in
private theorem reasonAfter_eq [Hashable I.Terminal] (T : Table p) (n : Node I b v)
    (a : I.Command v) (z : I.Terminal) :
    (n.1 z || hasReason T n.2 a z) = sourceAt T n a z := by
  apply Bool.eq_iff_iff.2
  simp only [Bool.or_eq_true, hasReason_iff, sourceAt, addReasons, emittedReasons,
    ← Std.HashSet.mem_iff_contains, Std.HashSet.mem_ofList, List.contains_iff_mem]

private def seenIn (n : Node I b v) : Channel I.Terminal → Bool
  | .source z => n.1 z
  | _ => false

private def recordReason (T : Table p) (channel : Channel I.Terminal) (body : Body I b v)
    (seen : Bool) (a : I.Command v) : Bool :=
  match channel with
  | .source z => seen || hasReason T body a z
  | _ => false

private theorem recordReason_eq [Hashable I.Terminal]
    (T : Table p) (channel : Channel I.Terminal) (n : Node I b v)
    (a : I.Command v) (r : I.Response a) :
    recordReason T channel n.2 (seenIn n channel) a = seenIn (step T n a r) channel := by
  cases channel
  · rfl
  · exact reasonAfter_eq T n a _
  · rfl

private def replay (T : Table p) (channel : Channel I.Terminal) :
    {w : I.View} → Body I b w → Bool → Query I w → Bool
  | _, body, _, .live => bodyLive T body
  | _, _, seen, .seen _ => seen
  | _, body, _, .within => bodyWithin body
  | _, body, seen, .sourceAt a z => seen || hasReason T body a z
  | _, body, _, .withinAfter a => bodyWithinAfter T body a
  | _, body, seen, .follow a r tail =>
    let seen := recordReason T channel body seen a
    replay T channel (advanceBody T body a r) seen tail

/-- Replay the typed public spine. A source query carries a bit for its selected
reason. Liveness and cap queries use only the current support or peaks. -/
def eval [Hashable I.Terminal] (T : Table p) : {w : I.View} → Node I b w → Query I w → Bool
  | _, n, q =>
    let channel := q.channel
    replay T channel n.2 (seenIn n channel) q

variable [Hashable I.Terminal] in
theorem eval_iff (T : Table p) (n : Node I b v) (q : Query I v) :
    eval T n q = true ↔ Eval p n q := by
  change replay T q.channel n.2 (seenIn n q.channel) q = true ↔ Eval p n q
  induction q with
  | live => exact live_iff T n
  | seen z => exact seen_iff p n z
  | within => exact within_iff p n
  | sourceAt a z =>
    change (n.1 z || hasReason T n.2 a z) = true ↔ Eval p n (.sourceAt a z)
    rw [reasonAfter_eq]
    exact sourceAt_iff T n a z
  | withinAfter a => exact withinAfter_iff T n a
  | follow a r q ih =>
    change replay T q.channel (step T n a r).2
      (recordReason T q.channel n.2 (seenIn n q.channel) a) q = true ↔ Eval p n (.follow a r q)
    rw [recordReason_eq, ih, step_eq_next]
    exact (eval_follow n a r q).symm

end Minerva.Transition.FixedCapTableEvaluation

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.live' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.live

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.live_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.live_iff

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.seen_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.seen_iff

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.within' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.within

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.within_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.within_iff

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.withinAfter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.withinAfter

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.withinAfter_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.withinAfter_iff

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.sourceAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.sourceAt

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.sourceAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.sourceAt_iff

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.step

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.step_eq_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.step_eq_next

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.eval

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.eval_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.eval_iff

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.supported_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.supported_iff

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.scan

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.scan_reasons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.scan_reasons

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.scan_reason' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.scan_reason

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.scan_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.scan_fits

/-- info: 'Minerva.Transition.FixedCapTableEvaluation.scan_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableEvaluation.scan_child

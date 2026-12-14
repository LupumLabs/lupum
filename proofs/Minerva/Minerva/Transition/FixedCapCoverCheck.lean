import Minerva.Transition.FixedCapCover
import Minerva.Transition.FixedCapTableCutoff
import Minerva.Transition.FixedCapTableEvaluation
import Std.Data.HashSet.Lemmas

set_option autoImplicit false

/-! # Executable cover checking

The certificate supplies indexed links. The checker recomputes each local
test and derivative from the exact table. The finite reason registry
includes the table's actual labels and explicitly supplied earlier labels.
-/

namespace Minerva.Transition.FixedCapCoverCheck

open TypedExitTesting PairedRowSpend PairedRowBudget FixedCapHistory FixedCapNormal FixedCapCover

universe i
variable {I : Interface.{i}} {p : Pricing I} {b : Nat} {v : I.View}
variable [DecidableEq I.Terminal] [Hashable I.Terminal]

structure Reasons (T : Table p) where
  labels : Std.HashSet I.Terminal
  contains : ∀ {v} (s : I.State v) (a : I.Command v) (z : I.Terminal),
    I.row s a (.inr z) → z ∈ labels

def Reasons.ofTable (T : Table p) (earlier : List I.Terminal) : Reasons T where
  labels := Std.HashSet.ofList (FixedCapTableCutoff.reasons T ++ earlier)
  contains s a z row := by
    rw [Std.HashSet.mem_ofList, List.contains_iff_mem]
    exact List.mem_append_left _ (FixedCapTableCutoff.reason_mem T s a z row)

/-- Store the reasons already seen, with membership in the declared registry. -/
structure IndexedNode (I : Interface.{i}) [DecidableEq I.Terminal] [Hashable I.Terminal]
    (b : Nat) (v : I.View) (labels : Std.HashSet I.Terminal) where
  seen : Std.HashSet I.Terminal
  seenWithin : ∀ z ∈ seen, z ∈ labels
  body : (I.State v → Bool) ⊕ Peaks I b v

def IndexedNode.expand {labels : Std.HashSet I.Terminal} (n : IndexedNode I b v labels) : Node I b v :=
  (n.seen.contains, n.body)

-- A derivative can enumerate inherited and emitted reasons separately.
private def Enumerates (sets : List (Std.HashSet I.Terminal)) (seen : I.Terminal → Bool) : Prop :=
  ∀ z, seen z = true → ∃ labels ∈ sets, z ∈ labels

private theorem IndexedNode.enumerates {labels : Std.HashSet I.Terminal}
    (n : IndexedNode I b v labels) : Enumerates [n.seen] n.expand.1 := by
  intro z hit
  exact ⟨n.seen, List.mem_singleton_self n.seen, Std.HashSet.mem_iff_contains.2 hit⟩

private def implies (left right : Bool) : Bool := !left || right

private theorem implies_iff {left right : Bool} :
    implies left right = true ↔ (left = true → right = true) := by
  cases left <;> cases right <;> decide

private def capOrder (T : Table p) (L R : Node I b v) : Bool :=
  match R.2 with
  | .inl _ => true
  | .inr right =>
    match L.2 with
    | .inl _ => false
    | .inr left => (T.states v).all fun s =>
      match left s with
      | none => true
      | some l => (right s).any fun r => l.val ≤ r.val

omit [DecidableEq I.Terminal] [Hashable I.Terminal] in
private theorem capOrder_sound (T : Table p) {L R : Node I b v}
    (checked : capOrder T L R = true) :
    Good b (decode R) → Good b (decode L) ∧ Dominated (decode L).history (decode R).history := by
  obtain ⟨rs, support | right⟩ := R
  · intro good
    exact good.1.elim
  obtain ⟨ls, leftSupport | left⟩ := L
  · cases checked
  intro _
  refine ⟨⟨trivial, fun _ _ h => left.history_le h⟩, ?_⟩
  intro s k paid
  obtain ⟨l, found, rfl⟩ := Option.map_eq_some_iff.1 paid
  have atState := List.all_eq_true.1 checked s (T.allStates s)
  simp only [found] at atState
  cases target : right s with
  | none => simp [target] at atState
  | some r =>
    exact ⟨r.val, by change (right s).map Fin.val = _; simp [target],
      of_decide_eq_true (by simpa only [target, Option.any] using atState)⟩

private def bodyIncluded (T : Table p) (L R : Node I b v) : Bool :=
  (T.states v).all (fun s => implies (FixedCapTableEvaluation.supported L s) (FixedCapTableEvaluation.supported R s)) &&
    capOrder T L R

omit [DecidableEq I.Terminal] [Hashable I.Terminal] in
private theorem included_sound (T : Table p) {L R : Node I b v}
    (checked : bodyIncluded T L R = true) (seen : ∀ z, L.1 z = true → R.1 z = true) :
    Sub b (decode L) (decode R) := by
  simp only [bodyIncluded, Bool.and_eq_true] at checked
  refine ⟨?_, ?_, capOrder_sound T checked.2⟩
  · intro s hit
    exact (FixedCapTableEvaluation.supported_iff ..).1 (implies_iff.1 (List.all_eq_true.1 checked.1 s
      (T.allStates s)) ((FixedCapTableEvaluation.supported_iff ..).2 hit))
  · intro z hit
    exact (FixedCapTableEvaluation.seen_iff p R z).1 (seen z ((FixedCapTableEvaluation.seen_iff p L z).2 hit))

private def reasonsIncluded (sets : List (Std.HashSet I.Terminal)) (R : I.Terminal → Bool) : Bool :=
  sets.all (fun seen => seen.all R)

private theorem reasonsIncluded_sound {sets : List (Std.HashSet I.Terminal)} {L R : I.Terminal → Bool}
    (enumerated : Enumerates sets L) (checked : reasonsIncluded sets R = true) :
    ∀ z, L z = true → R z = true := by
  intro z hit
  obtain ⟨labels, listed, mem⟩ := enumerated z hit
  have every := List.all_eq_true.1 checked labels listed
  exact Std.HashSet.all_eq_true_iff_forall_mem.1 every z mem

private def horizonEnough (required available : Horizon) : Bool :=
  match required, available with
  | _, .unbounded => true
  | .unbounded, .bounded _ => false
  | .bounded d, .bounded h => decide (d ≤ h)

private theorem horizonEnough_sound {required available : Horizon}
    (checked : horizonEnough required available = true) {d : Nat}
    (h : required.Allows d) : available.Allows d := by
  cases available with
  | unbounded => trivial
  | bounded n =>
    cases required with
    | unbounded => cases checked
    | bounded m => exact Nat.le_trans h (of_decide_eq_true checked)

private def canIssue : Horizon → Bool
  | .bounded h => decide (1 ≤ h)
  | .unbounded => true

private theorem canIssue_iff (h : Horizon) : canIssue h = true ↔ h.Allows 1 := by
  cases h <;> simp [canIssue, Horizon.Allows]

structure Evidence {T : Table p} (reasons : Reasons T) (b : Nat) where
  count : Nat
  view : Fin count → I.View
  left : (i : Fin count) → IndexedNode I b (view i) reasons.labels
  right : (i : Fin count) → IndexedNode I b (view i) reasons.labels
  horizon : Fin count → Horizon
  branch : (i : Fin count) → (a : I.Command (view i)) → (r : I.Response a) →
    Option {j : Fin count // view j = I.next r}

abbrev Evidence.family {T : Table p} {reasons : Reasons T} (e : Evidence reasons b) :
    Family I b :=
  ⟨e.count, e.view, (fun i => ((e.left i).expand, (e.right i).expand)), e.horizon⟩

private def commandTargets {T : Table p} {reasons : Reasons T} (e : Evidence reasons b)
    (i : Fin e.count) (a : I.Command (e.view i)) (replies : List (I.Response a)) :
    Std.HashSet (Fin e.count) :=
  Std.HashSet.ofList (replies.filterMap fun r => (e.branch i a r).map Subtype.val)

private theorem commandTarget_mem {T : Table p} {reasons : Reasons T} (e : Evidence reasons b)
    (i : Fin e.count) (a : I.Command (e.view i)) (r : I.Response a)
    (j : {j : Fin e.count // e.view j = I.next r}) (supplied : e.branch i a r = some j) :
    j.val ∈ commandTargets e i a (T.responses a) := by
  rw [commandTargets, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_filterMap]
  exact ⟨r, T.allResponses r, by simp [supplied]⟩

private def localCurrent {labels : Std.HashSet I.Terminal} (T : Table p)
    (left right : IndexedNode I b v labels) : Bool :=
  implies (FixedCapTableEvaluation.live T left.expand) (FixedCapTableEvaluation.live T right.expand) &&
    implies (FixedCapTableEvaluation.within right.expand) (FixedCapTableEvaluation.within left.expand) &&
    left.seen.all right.seen.contains

private theorem current_reasons {T : Table p} {labels : Std.HashSet I.Terminal}
    {left right : IndexedNode I b v labels} (checked : localCurrent T left right = true) :
    ∀ z, left.expand.1 z = true → right.expand.1 z = true := by
  intro z hit
  exact Std.HashSet.all_eq_true_iff_forall_mem.1 (Bool.and_eq_true_iff.1 checked).2 z
    (Std.HashSet.mem_iff_contains.2 hit)

private theorem current_sound {T : Table p} {labels : Std.HashSet I.Terminal}
    {left right : IndexedNode I b v labels} (checked : localCurrent T left right = true) :
    (¬ Differs p (left.expand, right.expand) (.live : Query I v)) ∧
    (¬ Differs p (left.expand, right.expand) (.within : Query I v)) ∧
      ∀ z, ¬ Differs p (left.expand, right.expand) (.seen z) := by
  have seen := current_reasons checked
  simp only [localCurrent, Bool.and_eq_true, implies_iff] at checked
  rcases checked with ⟨⟨live, within⟩, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨yes, no⟩
    exact no ((FixedCapTableEvaluation.live_iff ..).1
      (live ((FixedCapTableEvaluation.live_iff ..).2 yes)))
  · rintro ⟨no, yes⟩
    exact no ((FixedCapTableEvaluation.within_iff ..).1
      (within ((FixedCapTableEvaluation.within_iff ..).2 yes)))
  · rintro z ⟨yes, no⟩
    exact no ((FixedCapTableEvaluation.seen_iff ..).1
      (seen z ((FixedCapTableEvaluation.seen_iff ..).2 yes)))

private def checkLinkBodies {T : Table p} {reasons : Reasons T} {e : Evidence reasons b}
    (nodes : Pair I b v) (required : Horizon) (ref : Ref e.family v) : Bool :=
  horizonEnough required ref.horizon &&
    (let target := ref.pair
     bodyIncluded T nodes.1 target.1 && bodyIncluded T target.2 nodes.2)

private def checkLinkReasons {T : Table p} {reasons : Reasons T} (e : Evidence reasons b)
    (sets : List (Std.HashSet I.Terminal)) (right : I.Terminal → Bool) (j : Fin e.count) : Bool :=
  reasonsIncluded sets (e.left j).seen.contains &&
    reasonsIncluded [(e.right j).seen] right

private theorem checkLinkReasons_sound {T : Table p} {reasons : Reasons T} {e : Evidence reasons b}
    {sets : List (Std.HashSet I.Terminal)} {nodes : Pair I b v} {ref : Ref e.family v}
    (enumerated : Enumerates sets nodes.1.1)
    (checked : checkLinkReasons e sets nodes.2.1 ref.index = true) :
    (∀ z, nodes.1.1 z = true → ref.pair.1.1 z = true) ∧
      (∀ z, ref.pair.2.1 z = true → nodes.2.1 z = true) := by
  obtain ⟨j, same⟩ := ref
  change e.view j = v at same
  subst v
  simp only [checkLinkReasons, Bool.and_eq_true] at checked
  exact ⟨reasonsIncluded_sound enumerated checked.1, reasonsIncluded_sound (e.right j).enumerates checked.2⟩

private def linkOfChecks {T : Table p} {reasons : Reasons T} {e : Evidence reasons b}
    {sets : List (Std.HashSet I.Terminal)} {nodes : Pair I b v} {required : Horizon} {ref : Ref e.family v}
    (enumerated : Enumerates sets nodes.1.1)
    (bodies : checkLinkBodies nodes required ref = true)
    (reasonsChecked : checkLinkReasons e sets nodes.2.1 ref.index = true) : Link e.family nodes required := by
  have seen := checkLinkReasons_sound (ref := ref) enumerated reasonsChecked
  simp only [checkLinkBodies, Bool.and_eq_true] at bodies
  exact ⟨ref, ⟨included_sound T bodies.2.1 seen.1, included_sound T bodies.2.2 seen.2⟩,
    horizonEnough_sound bodies.1⟩

private def checkLink {T : Table p} {reasons : Reasons T} {e : Evidence reasons b}
    (sets : List (Std.HashSet I.Terminal)) (nodes : Pair I b v) (required : Horizon)
    (ref : Ref e.family v) : Bool :=
  checkLinkBodies nodes required ref && checkLinkReasons e sets nodes.2.1 ref.index

private def linkOfCheck {T : Table p} {reasons : Reasons T} {e : Evidence reasons b}
    {sets : List (Std.HashSet I.Terminal)} {nodes : Pair I b v} {required : Horizon} {ref : Ref e.family v}
    (enumerated : Enumerates sets nodes.1.1)
    (checked : checkLink sets nodes required ref = true) : Link e.family nodes required :=
  linkOfChecks enumerated (Bool.and_eq_true_iff.1 checked).1 (Bool.and_eq_true_iff.1 checked).2

variable [∀ w, DecidableEq (I.State w)] [∀ w, Hashable (I.State w)]
  [∀ {w} (a : I.Command w), DecidableEq (I.Response a)]

/-- Replay the proposed query at both original roots against their actual rows. -/
def checkDifference (T : Table p) (nodes : Pair I b v) (q : Query I v) : Bool :=
  let left := FixedCapTableEvaluation.eval T nodes.1 q
  let right := FixedCapTableEvaluation.eval T nodes.2 q
  match q.channel with
  | .cap => !left && right
  | _ => left && !right

theorem checkDifference_iff (T : Table p) (nodes : Pair I b v) (q : Query I v) :
    checkDifference T nodes q = true ↔ Differs p nodes q := by
  have left := FixedCapTableEvaluation.eval_iff T nodes.1 q
  have right := FixedCapTableEvaluation.eval_iff T nodes.2 q
  have no (test : Bool) : (!test) = true ↔ ¬ test = true := by cases test <;> decide
  cases h : q.channel with
  | cap =>
    simp only [checkDifference, Differs, Witness, h, Bool.and_eq_true, no]
    exact and_congr (not_congr left) right
  | verdictTrue | source =>
    simp only [checkDifference, Differs, Witness, h, Bool.and_eq_true, no]
    exact and_congr left (not_congr right)

variable [∀ {w} (a : I.Command w), Hashable (I.Response a)]

private def localFinal {a : I.Command v} (left right : FixedCapTableEvaluation.CommandScan b a) : Bool :=
  implies right.fits left.fits &&
    left.emitted.all right.reasons

private theorem final_sound {T : Table p} {nodes : Pair I b v}
    (prior : ∀ z, nodes.1.1 z = true → nodes.2.1 z = true) (a : I.Command v)
    (checked : localFinal (FixedCapTableEvaluation.scan T nodes.1 a)
      (FixedCapTableEvaluation.scan T nodes.2 a) = true) :
    (¬ Differs p nodes (.withinAfter a)) ∧ ∀ z, ¬ Differs p nodes (.sourceAt a z) := by
  simp only [localFinal, Bool.and_eq_true, Std.HashSet.all_eq_true_iff_forall_mem, implies_iff,
    FixedCapTableEvaluation.scan_fits] at checked
  rcases checked with ⟨within, source⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨no, yes⟩
    exact no ((FixedCapTableEvaluation.withinAfter_iff ..).1
      (within ((FixedCapTableEvaluation.withinAfter_iff ..).2 yes)))
  · rintro z ⟨yes, no⟩
    apply no
    apply (FixedCapTableEvaluation.sourceAt_iff T nodes.2 a z).1
    rw [← FixedCapTableEvaluation.scan_reasons T nodes.2 a]
    have hit := (FixedCapTableEvaluation.sourceAt_iff T nodes.1 a z).2 yes
    rw [← FixedCapTableEvaluation.scan_reasons T nodes.1 a, FixedCapTableEvaluation.scan_reason,
      Bool.or_eq_true] at hit
    rcases hit with old | emitted
    · rw [FixedCapTableEvaluation.scan_reason, Bool.or_eq_true]
      exact Or.inl (prior z old)
    · exact source z (Std.HashSet.mem_iff_contains.2 emitted)

private def executableDerivative (T : Table p) (nodes : Pair I b v)
    (a : I.Command v) (r : I.Response a) : Pair I b (I.next r) :=
  ((FixedCapTableEvaluation.scan T nodes.1 a).child r, (FixedCapTableEvaluation.scan T nodes.2 a).child r)

private theorem executableDerivative_eq (T : Table p) (nodes : Pair I b v)
    (a : I.Command v) (r : I.Response a) :
    executableDerivative T nodes a r = derivative p nodes a r := by
  simp only [executableDerivative, derivative, FixedCapTableEvaluation.scan_child,
    FixedCapTableEvaluation.step_eq_next]

private theorem scan_child_reasons (T : Table p) (n : Node I b v) (a : I.Command v) (r : I.Response a) :
    ((FixedCapTableEvaluation.scan T n a).child r).1 = (FixedCapTableEvaluation.scan T n a).reasons := by
  rw [FixedCapTableEvaluation.scan_child, FixedCapTableEvaluation.scan_reasons]
  rfl

private theorem executableDerivative_enumerates (T : Table p) {labels : Std.HashSet I.Terminal}
    (left : IndexedNode I b v labels) (right : Node I b v) (a : I.Command v) (r : I.Response a) :
    Enumerates [left.seen, (FixedCapTableEvaluation.scan T left.expand a).emitted]
      (executableDerivative T (left.expand, right) a r).1.1 := by
  intro z hit
  change ((FixedCapTableEvaluation.scan T left.expand a).child r).1 z = true at hit
  rw [scan_child_reasons, FixedCapTableEvaluation.scan_reason, Bool.or_eq_true] at hit
  rcases hit with old | emitted
  · exact ⟨left.seen, by simp, Std.HashSet.mem_iff_contains.2 old⟩
  · exact ⟨_, by simp, Std.HashSet.mem_iff_contains.2 emitted⟩

private def entry {T : Table p} {reasons : Reasons T} (e : Evidence reasons b)
    (i : Fin e.count) : Ref e.family (e.view i) := ⟨i, rfl⟩

private def checkReply {T : Table p} {reasons : Reasons T} (e : Evidence reasons b)
    (i : Fin e.count) (a : I.Command (e.view i)) (r : I.Response a)
    (required : Horizon) (next : Pair I b (I.next r)) : Bool :=
  match e.branch i a r with
  | none => false
  | some j => checkLinkBodies next required (⟨j.val, j.property⟩ : Ref e.family (I.next r))

private def checkCommand {T : Table p} {reasons : Reasons T} (e : Evidence reasons b)
    (i : Fin e.count) (a : I.Command (e.view i)) : Bool :=
  let pair := (entry e i).pair
  let left := FixedCapTableEvaluation.scan T pair.1 a
  let right := FixedCapTableEvaluation.scan T pair.2 a
  let replies := T.responses a
  let required := (entry e i).horizon.afterCommand
  let sets := [(e.left i).seen, left.emitted]
  localFinal left right &&
    replies.all (fun r => checkReply e i a r required (left.child r, right.child r)) &&
    (commandTargets e i a replies).all (checkLinkReasons e sets right.reasons)

private def checkNode {T : Table p} {reasons : Reasons T} (e : Evidence reasons b)
    (i : Fin e.count) : Bool :=
  let ref := entry e i
  localCurrent T (e.left i) (e.right i) &&
    (if canIssue ref.horizon then (T.commands (e.view i)).all (checkCommand e i) else true)

def check {T : Table p} {reasons : Reasons T} (e : Evidence reasons b) : Bool :=
  (List.finRange e.count).all (checkNode e)

private theorem checkedCommand {T : Table p} {reasons : Reasons T} {e : Evidence reasons b}
    (checked : check e = true) (i : Fin e.count) (a : I.Command (e.view i))
    (issue : (entry e i).horizon.Allows 1) : checkCommand e i a = true := by
  have node := List.all_eq_true.1 checked i (List.mem_finRange _)
  have commands := (Bool.and_eq_true_iff.1 node).2
  rw [if_pos ((canIssue_iff (entry e i).horizon).2 issue)] at commands
  exact List.all_eq_true.1 commands a (T.allCommands a)

/-- Accepted evidence constructs the kernel's directed cover with the same indices. -/
noncomputable def certificateOfCheck {T : Table p} {reasons : Reasons T} (e : Evidence reasons b)
    (checked : check e = true) : Certificate p e.family where
  checkLocal := by
    intro w ref q localQuery allowed
    obtain ⟨i, view⟩ := ref
    change e.view i = w at view
    subst w
    let ref := entry e i
    have node := List.all_eq_true.1 checked i (List.mem_finRange _)
    have currentChecked := (Bool.and_eq_true_iff.1 node).1
    have current := current_sound currentChecked
    have final (a : I.Command (e.view i)) (issue : ref.horizon.Allows 1) :=
      final_sound (current_reasons currentChecked) a
        (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (checkedCommand checked i a issue)).1).1
    cases q with
    | live => exact current.1
    | within => exact current.2.1
    | seen z => exact current.2.2 z
    | sourceAt a z => exact (final a allowed).2 z
    | withinAfter a => exact (final a allowed).1
    | follow a r q => cases localQuery
  next := by
    intro w ref a r issue
    obtain ⟨i, view⟩ := ref
    change e.view i = w at view
    subst w
    let ref := entry e i
    have processed := Bool.and_eq_true_iff.1 (checkedCommand checked i a issue)
    have edge := List.all_eq_true.1 (Bool.and_eq_true_iff.1 processed.1).2 r (T.allResponses r)
    cases supplied : e.branch i a r with
    | none => simp [checkReply, supplied] at edge
    | some j =>
      let target : Ref e.family (I.next r) := ⟨j.val, j.property⟩
      have reason := Std.HashSet.all_eq_true_iff_forall_mem.1 processed.2 j.val
        (commandTarget_mem e i a r j supplied)
      change Link e.family (derivative p ref.pair a r) ref.horizon.afterCommand
      rw [← executableDerivative_eq T ref.pair a r]
      apply linkOfChecks (ref := target) (executableDerivative_enumerates T (e.left i) (e.right i).expand a r)
      · simpa only [checkReply, ref, supplied, executableDerivative, target, entry, Ref.pair,
          Evidence.family] using edge
      · simpa only [executableDerivative, scan_child_reasons, target, ref, entry, Ref.pair,
          Evidence.family] using reason

def checkAgreement {T : Table p} {reasons : Reasons T} (e : Evidence reasons b)
    (left right : IndexedNode I b v reasons.labels) (horizon : Horizon)
    (forward reverse : Ref e.family v) : Bool :=
  check e && checkLink [left.seen] (left.expand, right.expand) horizon forward &&
    checkLink [right.seen] (right.expand, left.expand) horizon reverse

theorem queries_of_checkAgreement {T : Table p} {reasons : Reasons T} (e : Evidence reasons b)
    {left right : IndexedNode I b v reasons.labels} {horizon : Horizon}
    {forward reverse : Ref e.family v}
    (checked : checkAgreement e left right horizon forward reverse = true)
    (q : Query I v) (allowed : horizon.Allows q.depth) :
    Eval p left.expand q ↔ Eval p right.expand q := by
  simp only [checkAgreement, Bool.and_eq_true] at checked
  exact (certificateOfCheck e checked.1.1).agree
    (linkOfCheck left.enumerates checked.1.2) (linkOfCheck right.enumerates checked.2) q allowed

theorem clients_of_checkAgreement {T : Table p} {reasons : Reasons T} (e : Evidence reasons b)
    {left right : IndexedNode I b v reasons.labels} {horizon : Horizon}
    {forward reverse : Ref e.family v} {L R : History I v}
    (leftRoot : left.expand = normalize b (root L)) (rightRoot : right.expand = normalize b (root R))
    (checked : checkAgreement e left right horizon forward reverse = true)
    {depth : Nat} (c : Client I depth v) (allowed : horizon.Allows depth) :
    ClientAgree p b (root L) (root R) c := by
  simp only [checkAgreement, Bool.and_eq_true] at checked
  have f := linkOfCheck (nodes := (left.expand, right.expand)) (ref := forward) left.enumerates checked.1.2
  have r := linkOfCheck (nodes := (right.expand, left.expand)) (ref := reverse) right.enumerates checked.2
  rw [leftRoot, rightRoot] at f r
  exact (certificateOfCheck e checked.1.1).agreeOnClients f r c allowed

theorem minimum_of_checks {T : Table p} {reasons : Reasons T} (e : Evidence reasons b)
    {left right : IndexedNode I b v reasons.labels} {L R : History I v}
    (leftRoot : left.expand = normalize b (root L)) (rightRoot : right.expand = normalize b (root R))
    (q : Query I v) (replayed : checkDifference T (left.expand, right.expand) q = true)
    (earlier : 0 < q.depth → ∃ forward reverse : Ref e.family v,
      checkAgreement e left right (.bounded (q.depth - 1)) forward reverse = true) :
    (¬ ClientAgree p b (root L) (root R) (q.spine.toClient false)) ∧
      ∀ (depth : Nat) (client : Client I depth v),
        ¬ ClientAgree p b (root L) (root R) client → q.depth ≤ depth := by
  have hit := (checkDifference_iff ..).1 replayed
  change Differs p (left.expand, right.expand) q at hit
  rw [leftRoot, rightRoot] at hit
  refine ⟨separates_of_differs q hit, ?_⟩
  intro depth client mismatch
  by_contra smaller
  have k := Nat.lt_of_not_ge smaller
  obtain ⟨_, _, checked⟩ := earlier (Nat.zero_lt_of_lt k)
  exact mismatch (clients_of_checkAgreement e leftRoot rightRoot checked
    client (Nat.le_sub_of_add_le (Nat.succ_le_of_lt k)))

end Minerva.Transition.FixedCapCoverCheck

/-- info: 'Minerva.Transition.FixedCapCoverCheck.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverCheck.check

/-- info: 'Minerva.Transition.FixedCapCoverCheck.certificateOfCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverCheck.certificateOfCheck

/-- info: 'Minerva.Transition.FixedCapCoverCheck.checkAgreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverCheck.checkAgreement

/-- info: 'Minerva.Transition.FixedCapCoverCheck.queries_of_checkAgreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverCheck.queries_of_checkAgreement

/-- info: 'Minerva.Transition.FixedCapCoverCheck.checkDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverCheck.checkDifference

/-- info: 'Minerva.Transition.FixedCapCoverCheck.checkDifference_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverCheck.checkDifference_iff

/-- info: 'Minerva.Transition.FixedCapCoverCheck.clients_of_checkAgreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverCheck.clients_of_checkAgreement

/-- info: 'Minerva.Transition.FixedCapCoverCheck.minimum_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverCheck.minimum_of_checks

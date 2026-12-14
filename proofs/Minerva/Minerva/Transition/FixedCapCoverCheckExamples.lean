import Minerva.Transition.FixedCapCoverCheck
import Minerva.Transition.FixedCapHistoryExamples

set_option autoImplicit false

/-! # Executable controls for fixed-cap covers -/

namespace Minerva.Transition.FixedCapCoverCheckExamples

open TypedExitTesting PairedRowSpend PairedRowBudget FixedCapHistory FixedCapNormal
  FixedCapHistoryExamples FixedCapCover FixedCapCoverCheck

private local instance : DecidableEq terminalOnly.Terminal :=
  inferInstanceAs (DecidableEq Bool)

private local instance : Hashable terminalOnly.Terminal := inferInstanceAs (Hashable Bool)

private local instance (v : terminalOnly.View) : DecidableEq (terminalOnly.State v) :=
  inferInstanceAs (DecidableEq Bool)

private local instance (v : terminalOnly.View) : Hashable (terminalOnly.State v) :=
  inferInstanceAs (Hashable Bool)

private local instance {v : terminalOnly.View} (a : terminalOnly.Command v) :
    Hashable (terminalOnly.Response a) := ⟨fun r => nomatch r⟩

private def terminalTable : Table terminalPrice where
  views := [()]
  states _ := [false, true]
  commands _ := [()]
  responses _ := []
  allViews v := by cases v; simp
  allStates s := by cases s <;> simp
  allCommands a := by cases a; simp
  allResponses r := nomatch r
  rows s _ := [(.inr s, 2)]
  exactRow s a o inc := by
    cases o with
    | inl ret => exact nomatch ret.1
    | inr z =>
      change ((Sum.inr z : (Σ _ : Empty, Bool) ⊕ Bool), inc) ∈ [(Sum.inr s, 2)] ↔
        (show Bool from z) = s ∧ inc = 2
      constructor
      · intro h
        have eq := List.mem_singleton.mp h
        exact ⟨Sum.inr.inj (congrArg Prod.fst eq), congrArg Prod.snd eq⟩
      · rintro ⟨rfl, rfl⟩
        exact List.mem_singleton.mpr rfl

private def terminalReasons := Reasons.ofTable terminalTable []

private def terminalPointAt (state : Bool) (spend : Fin 5) :
    IndexedNode terminalOnly 4 () terminalReasons.labels :=
  ⟨∅, by simp, .inr fun s => if (show Bool from s) = state then some spend else none⟩

private def terminalPoint (spend : Fin 5) : IndexedNode terminalOnly 4 () terminalReasons.labels :=
  terminalPointAt true spend

private def terminalEntries (horizon : Horizon) : Evidence terminalReasons 4 where
  count := 2
  view _ := ()
  left i := if i.val = 0 then terminalPoint 3 else terminalPoint 2
  right i := if i.val = 0 then terminalPoint 2 else terminalPoint 3
  horizon _ := horizon
  branch _ _ r := nomatch r

private def terminalAgreement (horizon : Horizon) : Bool :=
  let e := terminalEntries (.bounded 0)
  checkAgreement e (terminalPoint 3) (terminalPoint 2) horizon ⟨⟨0, Nat.zero_lt_succ 1⟩, rfl⟩ ⟨⟨1, Nat.lt_succ_self 1⟩, rfl⟩

private def terminalProbe : Query terminalOnly () := .withinAfter ()

private def terminalPair : Pair terminalOnly 4 () :=
  ((terminalPoint 3).expand, (terminalPoint 2).expand)

-- Both prefixes pass every depth-zero query. Their cap behavior differs on the action.
#guard terminalAgreement (.bounded 0)
#guard checkDifference terminalTable terminalPair terminalProbe
#guard !checkDifference terminalTable (terminalPair.2, terminalPair.1) terminalProbe
#guard !terminalAgreement .unbounded
#guard !check (terminalEntries .unbounded)

-- Both action outcomes report the reason, which is absent before the action.
#guard !FixedCapTableEvaluation.eval terminalTable terminalPair.1 (.seen true)
#guard FixedCapTableEvaluation.eval terminalTable terminalPair.1 (.sourceAt () true)
#guard FixedCapTableEvaluation.eval terminalTable terminalPair.2 (.sourceAt () true)
#guard !checkDifference terminalTable terminalPair (.sourceAt () true)

private def singletonTerminalEntries (depth : Nat)
    (left right : IndexedNode terminalOnly 4 () terminalReasons.labels) :
    Evidence terminalReasons 4 where
  count := 1
  view _ := ()
  left _ := left
  right _ := right
  horizon _ := .bounded depth
  branch _ _ r := nomatch r

-- Both actual rows cost two and fit the cap. Only their reasons differ.
#guard check (singletonTerminalEntries 0 (terminalPointAt true 2) (terminalPointAt false 2))
#guard !check (singletonTerminalEntries 1 (terminalPointAt true 2) (terminalPointAt false 2))

private def terminalWithEarlier : IndexedNode terminalOnly 4 () terminalReasons.labels where
  seen := Std.HashSet.ofList [true]
  seenWithin := by
    intro z member
    rw [Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_singleton] at member
    subst z
    exact terminalReasons.contains (v := ()) true () true rfl
  body := (terminalPoint 2).body

-- This pair starts at the same state and spend, with a reason already seen on the left.
#guard !check (singletonTerminalEntries 0 terminalWithEarlier (terminalPoint 2))

private def saturatedTerminalPoint : IndexedNode terminalOnly 4 () terminalReasons.labels :=
  { terminalPoint 2 with body := .inl (fun s => s) }

-- Equal support alone cannot hide an overflow.
#guard check (singletonTerminalEntries 0 saturatedTerminalPoint saturatedTerminalPoint)
#guard !check (singletonTerminalEntries 0 saturatedTerminalPoint (terminalPoint 2))

private theorem terminalPoint_root (spend : Fin 5) :
    (terminalPoint spend).expand = normalize 4 (terminalRoot true spend.val) := by
  rw [← normalize_decode (terminalPoint spend).expand]
  congr 1
  simp only [terminalPoint, terminalPointAt, IndexedNode.expand, decode, terminalRoot, root]
  congr 1
  · funext s k
    cases s <;> simp [Peaks.history, point, eq_comm]
  · funext z
    simp

/-- Acceptance at zero and a replay at one certify the minimum client depth. -/
theorem terminal_minimum (checked : terminalAgreement (.bounded 0) = true) :
    (¬ ClientAgree terminalPrice 4 (terminalRoot true 3) (terminalRoot true 2)
      (terminalProbe.spine.toClient false)) ∧
      ∀ (depth : Nat) (client : Client terminalOnly depth ()),
        ¬ ClientAgree terminalPrice 4 (terminalRoot true 3) (terminalRoot true 2) client →
          1 ≤ depth := by
  exact minimum_of_checks (terminalEntries (.bounded 0)) (terminalPoint_root 3) (terminalPoint_root 2)
    terminalProbe (by decide) (fun _ => ⟨⟨⟨0, Nat.zero_lt_succ 1⟩, rfl⟩,
      ⟨⟨1, Nat.lt_succ_self 1⟩, rfl⟩, checked⟩)

private def freeLoop : Interface where
  View := Unit
  State _ := Unit
  Command _ := Unit
  Response _ := Bool
  next _ := ()
  Terminal := Empty
  row _ _
    | .inl ret => ret.1 = false
    | .inr reason => nomatch reason
  total _ _ := ⟨.inl ⟨false, ()⟩, rfl⟩

private local instance : DecidableEq freeLoop.Terminal :=
  inferInstanceAs (DecidableEq Empty)

private local instance : Hashable freeLoop.Terminal := ⟨fun z => nomatch z⟩

private local instance (v : freeLoop.View) : DecidableEq (freeLoop.State v) :=
  inferInstanceAs (DecidableEq Unit)

private local instance (v : freeLoop.View) : Hashable (freeLoop.State v) :=
  inferInstanceAs (Hashable Unit)

private local instance {v : freeLoop.View} (a : freeLoop.Command v) :
    DecidableEq (freeLoop.Response a) := inferInstanceAs (DecidableEq Bool)

private local instance {v : freeLoop.View} (a : freeLoop.Command v) :
    Hashable (freeLoop.Response a) := inferInstanceAs (Hashable Bool)

private def freePrice : Pricing freeLoop := uniform fun _ => 0

private def freeTable : Table freePrice where
  views := [()]
  states _ := [()]
  commands _ := [()]
  responses _ := [false, true]
  allViews v := by cases v; simp
  allStates s := by cases s; simp
  allCommands a := by cases a; simp
  allResponses r := by cases r <;> simp
  rows _ _ := [(.inl ⟨false, ()⟩, 0)]
  exactRow s a o inc := by
    cases o with
    | inl ret =>
      obtain ⟨r, t⟩ := ret
      cases t
      change ((Sum.inl ⟨r, ()⟩ : (Σ _ : Bool, Unit) ⊕ Empty), inc) ∈
        [(Sum.inl ⟨false, ()⟩, 0)] ↔ (show Bool from r) = false ∧ inc = 0
      cases r <;> simp
    | inr reason => exact nomatch reason

private def freeReasons := Reasons.ofTable freeTable []

private def freePoint (peak : Option (Fin 1)) : IndexedNode freeLoop 0 () freeReasons.labels :=
  ⟨∅, by simp, .inr fun _ => peak⟩

private def freeHistory (peak : Option (Fin 1)) : History freeLoop () :=
  Peaks.history (I := freeLoop) (v := ()) (b := 0) (fun _ => peak)

private theorem freePoint_root (peak : Option (Fin 1)) :
    (freePoint peak).expand = normalize 0 (root (freeHistory peak)) := by
  rw [← normalize_decode (freePoint peak).expand]
  congr 1
  simp only [freePoint, IndexedNode.expand, decode, root, freeHistory]
  congr 1
  funext z
  simp

private def noFreeEntries : Evidence freeReasons 0 where
  count := 0
  view i := Fin.elim0 i
  left i := Fin.elim0 i
  right i := Fin.elim0 i
  horizon i := Fin.elim0 i
  branch i := Fin.elim0 i

private def freeLiveProbe : Query freeLoop () := .live

/-- A depth-zero separator needs no comparison links. -/
theorem zero_minimum :
    (¬ ClientAgree freePrice 0 (root (freeHistory (some 0))) (root (freeHistory none))
      (freeLiveProbe.spine.toClient false)) ∧
      ∀ (depth : Nat) (client : Client freeLoop depth ()),
        ¬ ClientAgree freePrice 0 (root (freeHistory (some 0))) (root (freeHistory none)) client →
          0 ≤ depth := by
  exact minimum_of_checks noFreeEntries (freePoint_root (some 0)) (freePoint_root none)
    freeLiveProbe (by decide) (fun positive => (Nat.lt_irrefl 0 positive).elim)

private inductive LinkControl
  | exact
  | missingUnused
  | wrongDerivative

private def freeEntries (control : LinkControl) : Evidence freeReasons 0 where
  count := 2
  view _ := ()
  left i := freePoint (if i.val = 0 then some 0 else none)
  right i := freePoint (if i.val = 0 then some 0 else none)
  horizon _ := .unbounded
  branch i _ r :=
    match (show Bool from r), control with
    | true, .missingUnused => none
    | true, _ | false, .wrongDerivative => some ⟨⟨1, Nat.lt_succ_self 1⟩, rfl⟩
    | false, _ => some ⟨i, rfl⟩

private def freeAgreement (control : LinkControl) : Bool :=
  let e := freeEntries control
  checkAgreement e (freePoint (some 0)) (freePoint (some 0)) .unbounded ⟨⟨0, Nat.zero_lt_succ 1⟩, rfl⟩ ⟨⟨0, Nat.zero_lt_succ 1⟩, rfl⟩

-- The reachable zero-spend peak survives its loop. The unused declared reply goes
-- to the empty entry, and the checker still requires a link for that reply.
#guard freeAgreement .exact
#guard !freeAgreement .missingUnused
#guard !freeAgreement .wrongDerivative
#guard check noFreeEntries
#guard checkDifference freeTable ((freePoint (some 0)).expand, (freePoint none).expand) freeLiveProbe

private def CrossState : Bool → Type
  | false => Unit
  | true => Bool

private def CrossCommand : Bool → Type
  | false => Unit
  | true => Empty

private def crossView : Interface where
  View := Bool
  State := CrossState
  Command := CrossCommand
  Response _ := Unit
  next _ := true
  Terminal := Unit
  row _ _
    | .inl ret => (show Bool from ret.2) = true
    | .inr _ => True
  total _ _ := ⟨.inl ⟨(), true⟩, rfl⟩

private local instance : DecidableEq crossView.Terminal := inferInstanceAs (DecidableEq Unit)

private local instance : Hashable crossView.Terminal := inferInstanceAs (Hashable Unit)

private local instance (v : crossView.View) : DecidableEq (crossView.State v) := by
  cases v
  · exact inferInstanceAs (DecidableEq Unit)
  · exact inferInstanceAs (DecidableEq Bool)

private local instance (v : crossView.View) : Hashable (crossView.State v) := by
  cases v
  · exact inferInstanceAs (Hashable Unit)
  · exact inferInstanceAs (Hashable Bool)

private local instance {v : crossView.View} (a : crossView.Command v) : DecidableEq (crossView.Response a) :=
  inferInstanceAs (DecidableEq Unit)

private local instance {v : crossView.View} (a : crossView.Command v) : Hashable (crossView.Response a) :=
  inferInstanceAs (Hashable Unit)

private def crossPrice : Pricing crossView := uniform fun _ => 1

private def crossTable : Table crossPrice where
  views := [false, true]
  states v := match v with
    | false => [()]
    | true => [false, true]
  commands v := match v with
    | false => [()]
    | true => []
  responses _ := [()]
  allViews v := by cases v <;> simp
  allStates {v} s := by cases v <;> cases s <;> simp
  allCommands {v} a := by
    cases v with
    | false =>
      cases a
      simp
    | true => exact nomatch a
  allResponses r := by cases r; simp
  rows _ _ := [(.inl ⟨(), true⟩, 1), (.inr (), 1)]
  exactRow _ _ o inc := by
    cases o with
    | inr reason =>
      cases reason
      change ((Sum.inr () : (Σ _ : Unit, Bool) ⊕ Unit), inc) ∈
        [(Sum.inl ⟨(), true⟩, 1), (Sum.inr (), 1)] ↔ True ∧ inc = 1
      simp
    | inl ret =>
      obtain ⟨r, target⟩ := ret
      cases r
      change ((Sum.inl ⟨(), target⟩ : (Σ _ : Unit, Bool) ⊕ Unit), inc) ∈
        [(Sum.inl ⟨(), true⟩, 1), (Sum.inr (), 1)] ↔ (show Bool from target) = true ∧ inc = 1
      cases target <;> simp

private def crossReasons := Reasons.ofTable crossTable []

private def crossEntryView : Fin 2 → crossView.View := Fin.cases false (fun _ => true)

private def crossMask (seen : Bool) : Std.HashSet crossView.Terminal :=
  if seen then Std.HashSet.ofList [()] else ∅

private theorem crossMaskWithin (seen : Bool) : ∀ z ∈ crossMask seen, z ∈ crossReasons.labels := by
  intro z member
  cases seen with
  | false => simp [crossMask] at member
  | true =>
    cases z
    exact crossReasons.contains (v := false) () () () trivial

private def crossPoint {cap : Nat} (target : Bool) (peak : Fin (cap + 1)) (seen : Bool) (i : Fin 2) :
    IndexedNode crossView cap (crossEntryView i) crossReasons.labels :=
  Fin.cases (motive := fun j => IndexedNode crossView cap (crossEntryView j) crossReasons.labels)
    ⟨∅, by simp, .inr fun _ => some 0⟩
    (fun _ => ⟨crossMask seen, crossMaskWithin seen,
      .inr fun s => if (show Bool from s) = target then some peak else none⟩) i

private def crossEntries (target : Bool) : Evidence crossReasons 1 where
  count := 2
  view := crossEntryView
  left := crossPoint target 1 true
  right := crossPoint target 1 true
  horizon _ := .unbounded
  branch _ _ _ := some ⟨1, rfl⟩

-- The issued command crosses from Unit to Bool and charges one on the actual true successor.
#guard check (crossEntries true)
#guard !check (crossEntries false)

private def boundedCrossEntries (targetDepth : Nat) (keepReason : Bool := true) (rightPeak : Fin 3 := 1) :
    Evidence crossReasons 2 where
  count := 2
  view := crossEntryView
  left := crossPoint true 2 keepReason
  right := crossPoint true rightPeak keepReason
  horizon := Fin.cases (.bounded 2) (fun _ => .bounded targetDepth)
  branch _ _ _ := some ⟨1, rfl⟩

-- The target covers the derivative in the required direction with a strictly higher left peak.
#guard
  let e := boundedCrossEntries 1
  let root := e.left (0 : Fin 2)
  let cover := e.left (1 : Fin 2)
  let a : crossView.Command false := ()
  let derivative := (FixedCapTableEvaluation.scan (v := false) crossTable root.expand a).child ()
  match derivative.2, cover.expand.2 with
  | .inr actual, .inr target => actual true == some 1 && target true == some 2
  | _, _ => false

-- A reply at depth two requires one further level even though that view has no commands.
#guard check (boundedCrossEntries 1)
#guard !check (boundedCrossEntries 0)

-- Dropping the accumulated reason on both target sides leaves their local checks unchanged.
#guard !check (boundedCrossEntries 1 false)

-- Keeping the support but raising the right peak fails the directed link.
#guard !check (boundedCrossEntries 1 (rightPeak := 2))

private def SparseReply {width : Nat} : Option (Fin width) → Type
  | none => Fin (width + 1)
  | some _ => Empty

private def sparseOutcomes {width : Nat} (a : Option (Fin width)) :
    List ((Σ _ : SparseReply a, Unit) ⊕ Fin width) :=
  match a with
  | none => .inl ⟨(0 : Fin (width + 1)), ()⟩ :: (List.finRange width).map Sum.inr
  | some label => [.inr label]

private def sparseModel (width : Nat) : Interface where
  View := Unit
  State _ := Unit
  Command _ := Option (Fin width)
  Response := SparseReply
  next _ := ()
  Terminal := Fin width
  row _ a o := o ∈ sparseOutcomes a
  total _ a := by
    cases a with
    | none => exact ⟨.inl ⟨(0 : Fin (width + 1)), ()⟩, List.mem_cons_self⟩
    | some label => exact ⟨.inr label, List.mem_singleton_self _⟩

private local instance {width : Nat} : DecidableEq (sparseModel width).Terminal :=
  inferInstanceAs (DecidableEq (Fin width))

private local instance {width : Nat} : Hashable (sparseModel width).Terminal :=
  inferInstanceAs (Hashable (Fin width))

private local instance {width : Nat} (v : (sparseModel width).View) : DecidableEq ((sparseModel width).State v) :=
  inferInstanceAs (DecidableEq Unit)

private local instance {width : Nat} (v : (sparseModel width).View) : Hashable ((sparseModel width).State v) :=
  inferInstanceAs (Hashable Unit)

private local instance {width : Nat} {v : (sparseModel width).View} (a : (sparseModel width).Command v) :
    DecidableEq ((sparseModel width).Response a) := by
  cases a
  · exact inferInstanceAs (DecidableEq (Fin (width + 1)))
  · exact inferInstanceAs (DecidableEq Empty)

private local instance {width : Nat} {v : (sparseModel width).View} (a : (sparseModel width).Command v) :
    Hashable ((sparseModel width).Response a) := by
  cases a
  · exact inferInstanceAs (Hashable (Fin (width + 1)))
  · exact ⟨fun r => nomatch r⟩

private def sparsePrice (width : Nat) : Pricing (sparseModel width) := uniform fun _ => 0

private def sparseTable (width : Nat) : Table (sparsePrice width) where
  views := [()]
  states _ := [()]
  commands _ := none :: (List.finRange width).map some
  responses a := match a with
    | none => List.finRange (width + 1)
    | some _ => []
  allViews v := by cases v; simp
  allStates s := by cases s; simp
  allCommands a := by cases a <;> simp
  allResponses {v} {a} r := by
    cases a with
    | none => exact List.mem_finRange r
    | some _ => exact nomatch r
  rows _ a := (sparseOutcomes a).map fun o => (o, 0)
  exactRow _ a o k := by
    change Option (Fin width) at a
    change (Σ _ : SparseReply a, Unit) ⊕ Fin width at o
    change (o, k) ∈ (sparseOutcomes a).map (fun r => (r, 0)) ↔ o ∈ sparseOutcomes a ∧ k = 0
    constructor
    · intro member
      obtain ⟨r, hr, eq⟩ := List.mem_map.1 member
      cases eq
      exact ⟨hr, rfl⟩
    · rintro ⟨member, rfl⟩
      exact List.mem_map.2 ⟨o, member, rfl⟩

private def sparseReasons (width : Nat) := Reasons.ofTable (sparseTable width) []

private def sparsePoint {width : Nat} (reasons : Reasons (sparseTable width)) (i : Fin 3) :
    IndexedNode (sparseModel width) 0 () reasons.labels where
  seen := if i.val = 0 then ∅ else reasons.labels
  seenWithin := by
    intro z member
    split at member
    · simp at member
    · exact member
  body := .inr fun _ => if i.val < 2 then some 0 else none

private def sparseEvidence (width : Nat) : Evidence (sparseReasons width) 0 :=
  let reasons := sparseReasons width
  { count := 3
    view _ := ()
    left := sparsePoint reasons
    right := sparsePoint reasons
    horizon i := Fin.cases (.bounded 1) (fun _ => .bounded 0) i
    branch _ a r :=
      match a, r with
      | none, r => some ⟨if (show Fin (width + 1) from r) = 0 then 1 else 2, rfl⟩
      | some _, r => nomatch r }

-- The wide command emits every reason and only one of its declared replies has support.
#guard check (sparseEvidence 10000)

end Minerva.Transition.FixedCapCoverCheckExamples

/-- info: 'Minerva.Transition.FixedCapCoverCheckExamples.terminal_minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverCheckExamples.terminal_minimum

/-- info: 'Minerva.Transition.FixedCapCoverCheckExamples.zero_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverCheckExamples.zero_minimum

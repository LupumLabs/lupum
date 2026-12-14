import Mathlib.Data.Set.Basic

/-! Observed-remove histories under a common external schedule. A dot has a
fixed payload identity. Each effect exposes the present dots. -/

namespace Minerva.Verification.PeerRelativeSummary

inductive DotState where
  | unseen
  | removed
  | present
  deriving DecidableEq, Repr

inductive Mention where
  | silent
  | cover
  | offer
  deriving DecidableEq, Repr

def DotState.visible : DotState → Bool
  | .present => true
  | _ => false

def DotState.seen : DotState → Bool
  | .unseen => false
  | _ => true

def DotState.merge : DotState → Mention → DotState
  | state, .silent => state
  | _, .cover => .removed
  | .removed, .offer => .removed
  | _, .offer => .present

def firstOffer : List Mention → Prop
  | [] => False
  | .silent :: rest => firstOffer rest
  | .cover :: _ => False
  | .offer :: _ => True

/-- The observation after each effect, including no-op effects. -/
def outputs (state : DotState) : List Mention → List Bool
  | [] => []
  | action :: rest =>
    let next := state.merge action
    next.visible :: outputs next rest

private theorem removed_unseen_outputs (history : List Mention) :
    outputs .removed history = outputs .unseen history ↔ ¬firstOffer history := by
  induction history with
  | nil => simp [outputs, firstOffer]
  | cons head rest ih =>
    cases head <;> simp [outputs, DotState.merge, DotState.visible, firstOffer, ih]

private theorem same_outputs_iff (left right : DotState) (history : List Mention)
    (visible : left.visible = right.visible) :
    outputs left history = outputs right history ↔ (firstOffer history → left.seen = right.seen) := by
  cases left <;> cases right <;>
    simp_all [DotState.visible, DotState.seen, removed_unseen_outputs, eq_comm]

abbrev Effect (Dot : Type*) := Dot → Mention
abbrev Schedule (Dot : Type*) := Set (List (Effect Dot))
abbrev State (Dot : Type*) := Dot → DotState

def Relevant {Dot : Type*} (language : Schedule Dot) (dot : Dot) : Prop :=
  ∃ history ∈ language, firstOffer (history.map fun effect => effect dot)

def SameOutputs {Dot : Type*} (language : Schedule Dot) (left right : State Dot) : Prop :=
  ∀ history ∈ language, ∀ dot,
    outputs (left dot) (history.map fun effect => effect dot) =
      outputs (right dot) (history.map fun effect => effect dot)

/-- Only first offers observe an initial difference between two absent states. -/
theorem sameOutputs_iff {Dot : Type*} {language : Schedule Dot} {left right : State Dot}
    (visible : ∀ dot, (left dot).visible = (right dot).visible) :
    SameOutputs language left right ↔
      ∀ dot, Relevant language dot → (left dot).seen = (right dot).seen := by
  constructor
  · rintro same dot ⟨history, legal, offered⟩
    exact (same_outputs_iff _ _ _ (visible dot)).mp (same history legal dot) offered
  · intro same history legal dot
    exact (same_outputs_iff _ _ _ (visible dot)).mpr
      (fun offered => same dot ⟨history, legal, offered⟩)

/-- Compare two states with equal predecessor traces at the same effect boundary. -/
theorem sameOutputs_transport_iff {Dot : Type*} {previous next : Schedule Dot}
    {left right : State Dot} (visible : ∀ dot, (left dot).visible = (right dot).visible)
    (previously : SameOutputs previous left right) :
    SameOutputs next left right ↔
      ∀ dot, Relevant next dot → ¬Relevant previous dot → (left dot).seen = (right dot).seen := by
  classical
  rw [sameOutputs_iff visible]
  constructor
  · exact fun same dot h _ => same dot h
  · intro newly dot h
    by_cases old : Relevant previous dot
    · exact (sameOutputs_iff visible).mp previously dot old
    · exact newly dot h old

structure Controller (Control Dot : Type*) where
  Edge : Control → Control → Type
  effect : {source target : Control} → Edge source target → Effect Dot

namespace Controller

variable {Control Dot : Type*} (machine : Controller Control Dot)

inductive History : Control → List (Effect Dot) → Prop where
  | stop (atState : Control) : History atState []
  | take {source target history} (edge : machine.Edge source target)
      (tail : History target history) : History source (machine.effect edge :: history)

inductive Needs : Control → Dot → Prop where
  | offer {source target dot} (edge : machine.Edge source target)
      (offered : machine.effect edge dot = .offer) : Needs source dot
  | silent {source target dot} (edge : machine.Edge source target)
      (unmentioned : machine.effect edge dot = .silent)
      (later : Needs target dot) : Needs source dot

/-- The least backward dependency consists of exactly the finite first-offer paths. -/
theorem needs_iff_relevant {atState : Control} {dot : Dot} :
    machine.Needs atState dot ↔ Relevant {history | machine.History atState history} dot := by
  constructor
  · intro needs
    induction needs with
    | offer edge offered =>
      exact ⟨[machine.effect edge], .take edge (.stop _), by simp [firstOffer, offered]⟩
    | silent edge unmentioned _ ih =>
      obtain ⟨history, allowed, later⟩ := ih
      exact ⟨machine.effect edge :: history, .take edge allowed,
        by simpa [firstOffer, unmentioned] using later⟩
  · rintro ⟨history, allowed, offered⟩
    induction allowed with
    | stop => exact (show False from offered).elim
    | take edge _ ih =>
      cases action : machine.effect edge dot with
      | silent => exact .silent edge action (ih (by simpa [firstOffer, action] using offered))
      | cover => simp [firstOffer, action] at offered
      | offer => exact .offer edge action

/-- Proof indices specify which absent dots require retained membership bits. -/
structure Summary (atState : Control) where
  visible : Dot → Bool
  seen : (dot : Dot) → machine.Needs atState dot → visible dot = false → Bool

def summarize (atState : Control) (full : State Dot) : machine.Summary atState where
  visible dot := (full dot).visible
  seen dot _ _ := (full dot).seen

structure Denotes {atState : Control} (compact : machine.Summary atState)
    (full : State Dot) : Prop where
  visible : ∀ dot, compact.visible dot = (full dot).visible
  seen : ∀ dot needed absent, compact.seen dot needed absent = (full dot).seen

def advance {source target : Control} (edge : machine.Edge source target)
    (compact : machine.Summary source) : machine.Summary target where
  visible dot :=
    if offered : machine.effect edge dot = .offer then
      if absent : compact.visible dot = false then
        !(compact.seen dot (.offer edge offered) absent)
      else true
    else if machine.effect edge dot = .cover then false
    else compact.visible dot
  seen dot needed _ :=
    if silent : machine.effect edge dot = .silent then
      if absent : compact.visible dot = false then
        compact.seen dot (.silent edge silent needed) absent
      else true
    else true

/-- Advance computes the exact visible state and every required successor bit. -/
theorem advance_denotes {source target : Control} (edge : machine.Edge source target)
    {compact : machine.Summary source} {full : State Dot} (correct : machine.Denotes compact full) :
    machine.Denotes (machine.advance edge compact)
      (fun dot => (full dot).merge (machine.effect edge dot)) := by
  constructor
  · intro dot
    cases action : machine.effect edge dot with
    | silent => simpa [advance, action, DotState.merge] using correct.visible dot
    | cover => simp [advance, action, DotState.merge, DotState.visible]
    | offer =>
      by_cases absent : compact.visible dot = false
      · have yes := correct.seen dot (.offer edge action) absent
        have no := (correct.visible dot).symm.trans absent
        cases state : full dot <;> simp_all [advance, DotState.visible, DotState.merge, DotState.seen]
      · have yes := (correct.visible dot)
        cases state : full dot <;> simp_all [advance, DotState.visible, DotState.merge]
  · intro dot needed _
    cases action : machine.effect edge dot with
    | silent =>
      by_cases absent : compact.visible dot = false
      · simpa [advance, action, absent, DotState.merge] using
          correct.seen dot (.silent edge action needed) absent
      · have yes := correct.visible dot
        cases state : full dot <;> simp_all [advance, DotState.visible, DotState.merge, DotState.seen]
    | cover => simp [advance, action, DotState.merge, DotState.seen]
    | offer => cases state : full dot <;> simp [advance, action, DotState.merge, DotState.seen]

end Controller

/-- A receipt with no effect cannot substitute for a cover. The later cover
cannot erase the exposed prefix. -/
theorem silent_then_offer_distinguishes :
    outputs .removed [.silent, .offer, .cover] ≠ outputs .unseen [.silent, .offer, .cover] := by
  decide

/-- The same offer is safe after the common cover has taken effect. -/
theorem cover_before_offer_agrees :
    outputs .removed [.cover, .offer] = outputs .unseen [.cover, .offer] := rfl

/-- info: 'Minerva.Verification.PeerRelativeSummary.sameOutputs_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms sameOutputs_iff

/-- info: 'Minerva.Verification.PeerRelativeSummary.sameOutputs_transport_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sameOutputs_transport_iff

/-- info: 'Minerva.Verification.PeerRelativeSummary.Controller.needs_iff_relevant' does not depend on any axioms -/
#guard_msgs in
#print axioms Controller.needs_iff_relevant

/-- info: 'Minerva.Verification.PeerRelativeSummary.Controller.advance_denotes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Controller.advance_denotes

/-- info: 'Minerva.Verification.PeerRelativeSummary.silent_then_offer_distinguishes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms silent_then_offer_distinguishes

/-- info: 'Minerva.Verification.PeerRelativeSummary.cover_before_offer_agrees' depends on axioms: [propext] -/
#guard_msgs in
#print axioms cover_before_offer_agrees

end Minerva.Verification.PeerRelativeSummary

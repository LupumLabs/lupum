import Minerva.Transition.AffineProbeBudget

set_option autoImplicit false

/-!
# Affine probe budget controls

A free demonic selector preserves one slot and makes both bit queries relevant
to the must test. A cheap negative witness can coexist with an expensive
alternative that a uniform-charge prune removes. In the row-priced example a
single command has both cheap and expensive outcomes. The delivered slot
inventory is the same in both cases.
-/

namespace Minerva.Transition.AffineProbeBudgetExamples

open Minerva.Transition.TypedExitTesting
open Minerva.Transition.AffineProbeBudget

private def noTerminal : Empty → Bool := Empty.elim

private inductive Slot
  | live
  | spent

private inductive Point
  | both
  | firstOnly
  | secondOnly

private def Point.bit (second : Bool) : Point → Bool
  | .both => true
  | .firstOnly => !second
  | .secondOnly => second

private inductive SelectorCommand : Slot → Type
  | await : SelectorCommand .live
  | probe (second : Bool) : SelectorCommand .live

private abbrev selector : Interface where
  View := Slot
  State _ := Point
  Command := SelectorCommand
  Response _ := Bool
  next {_} {command} _ := match command with
    | .await => .live
    | .probe _ => .spent
  Terminal := Empty
  row point command
    | .inl ⟨response, successor⟩ =>
      match command with
      | .await => successor = point
      | .probe second => response = point.bit second ∧ successor = point
    | .inr reason => nomatch reason
  total point command := by
    cases command with
    | await => exact ⟨.inl ⟨false, point⟩, rfl⟩
    | probe second => exact ⟨.inl ⟨point.bit second, point⟩, rfl, rfl⟩

private def selectorCharge : Charge selector
  | _, .await => 0
  | _, .probe _ => 1

private theorem selector_await_mustPass {depth : Nat} (point : Point)
    (branch : Bool → Client selector depth Slot.live) :
    (Client.act (interface := selector) SelectorCommand.await branch).MustPass noTerminal point ↔
      ∀ second, (branch second).MustPass noTerminal point := by
  rw [Client.mustPass_act_iff]
  constructor
  · exact fun passes second => passes.2 second point rfl
  · intro passes
    refine ⟨fun reason _ => reason.elim, ?_⟩
    intro second successor row
    change successor = point at row
    subst successor
    exact passes second

private theorem selector_probe_mustPass {depth : Nat} (point : Point) (second : Bool)
    (branch : Bool → Client selector depth Slot.spent) :
    (Client.act (interface := selector) (SelectorCommand.probe second) branch).MustPass
      noTerminal point ↔ (branch (point.bit second)).MustPass noTerminal point := by
  rw [Client.mustPass_act_iff]
  constructor
  · exact fun passes => passes.2 _ _ ⟨rfl, rfl⟩
  · intro passes
    refine ⟨fun reason _ => reason.elim, ?_⟩
    intro response successor row
    change response = point.bit second ∧ successor = point at row
    obtain ⟨responseEq, successorEq⟩ := row
    change (branch response).MustPass noTerminal successor
    rw [responseEq, successorEq]
    exact passes

private def selectorTree : Client selector 2 Slot.live :=
  .act .await fun second => .act (.probe second) Client.halt

/-- Both selector deliveries are legal at every point. Each point can pass,
while only the point with two ones passes on both deliveries. -/
theorem free_selector_must_and_may (point : Point) :
    (selectorTree.MustPass noTerminal point ↔ point = Point.both) ∧
    selectorTree.MayPass noTerminal point := by
  constructor
  · rw [selectorTree, selector_await_mustPass]
    simp only [selector_probe_mustPass, Client.mustPass_halt_iff]
    constructor
    · intro passes
      cases point with
      | both => rfl
      | firstOnly => exact Bool.noConfusion (passes true)
      | secondOnly => exact Bool.noConfusion (passes false)
    · rintro rfl _
      rfl
  · have passing (second : Bool) (bit : point.bit second = true) :
        selectorTree.MayPass noTerminal point := by
      refine ⟨.verdict true, ?_, rfl⟩
      exact Or.inr ⟨second, point, rfl,
        Or.inr ⟨true, point, ⟨bit.symm, rfl⟩, rfl⟩⟩
    cases point with
    | both => exact passing false rfl
    | firstOnly => exact passing false rfl
    | secondOnly => exact passing true rfl

private theorem selectorTree_within_one (point : Point) :
    Within selectorCharge selectorTree point 1 := by
  rw [selectorTree, within_act_iff]
  refine ⟨by decide, ?_⟩
  intro second successor _
  rw [within_act_iff]
  refine ⟨Nat.le_refl 1, ?_⟩
  intro response next _ ending spent runs
  obtain ⟨_, rfl⟩ := runs
  exact Nat.zero_le _

/-- A zero-spend obligation with both signs inhabited is closed under the
state-independent free await, through the case chosen to witness failure. -/
private def selectorZeroCertificate : LosingCertificate selectorCharge noTerminal where
  listed := fun budget P N => budget = 0 ∧ (∃ p, P p) ∧ ∃ n, N n
  blocksHalt := by
    rintro _ _ _ _ ⟨_, ⟨p, hp⟩, ⟨n, hn⟩⟩ _ positive negative
    exact negative n hn (positive p hp)
  blocksAction := by
    rintro _ _ _ _ ⟨rfl, ⟨p, hp⟩, ⟨n, hn⟩⟩ command K affordable _ route
    cases command with
    | await =>
        rcases route n hn with ⟨reason, _, _⟩ | ⟨response, successor, _, negative⟩
        · exact reason.elim
        · exact ⟨response, rfl, ⟨p, p, hp, rfl⟩, ⟨successor, negative⟩⟩
    | probe => exact ((by decide : ¬ 1 ≤ 0) affordable).elim

/-- Both signs persist in a common response at zero spend. Repeating the free
await can revisit the obligation but cannot give it a finite derivation. -/
theorem free_selector_zero_losing_certificate :
    ∃ cert : LosingCertificate selectorCharge noTerminal,
      cert.listed (v := Slot.live) 0 (· = Point.both) (· ≠ Point.both) :=
  ⟨selectorZeroCertificate, rfl, ⟨Point.both, rfl⟩, ⟨Point.firstOnly, by intro h; cases h⟩⟩

/-- The offered slot is fixed across the two thresholds. -/
theorem free_selector_minimum_spend_one :
    Feasible (view := Slot.live) selectorCharge noTerminal
      (· = Point.both) (· ≠ Point.both) (fun _ => True) 1 ∧
    ∀ budget, Feasible (view := Slot.live) selectorCharge noTerminal
      (· = Point.both) (· ≠ Point.both) (fun _ => True) budget → 1 ≤ budget := by
  apply optimum_of_losing_predecessor selectorCharge noTerminal (fun _ _ => trivial)
  · refine ⟨2, selectorTree, ⟨?_, ?_⟩, fun point _ => selectorTree_within_one point⟩
    · exact fun point positive => (free_selector_must_and_may point).1.2 positive
    · intro point negative
      have rejects (second : Bool) (bit : point.bit second = false) :
          ∃ ending, selectorTree.Ends point ending ∧ ¬ ending.Accepted noTerminal :=
        ⟨.verdict false, Or.inr ⟨second, point, rfl,
          Or.inr ⟨false, point, ⟨bit.symm, rfl⟩, rfl⟩⟩, Bool.noConfusion⟩
      cases point with
      | both => exact (negative rfl).elim
      | firstOnly => exact rejects true rfl
      | secondOnly => exact rejects false rfl
  · exact Or.inr free_selector_zero_losing_certificate

private inductive AlternativeView
  | incoming
  | ready
  | spent

private inductive AlternativeReply
  | accept
  | reject
  | alternate

private inductive AlternativeCommand : AlternativeView → Type
  | await : AlternativeCommand .incoming
  | probe : AlternativeCommand .ready

private def AlternativeResponse {view : AlternativeView} : AlternativeCommand view → Type
  | .await => AlternativeReply
  | .probe => Unit

private abbrev alternatives : Interface where
  View := AlternativeView
  State _ := Bool
  Command := AlternativeCommand
  Response := AlternativeResponse
  next {_} {command} _ := match command with
    | .await => .ready
    | .probe => .spent
  Terminal := Empty
  row state command result :=
    match command, result with
    | .await, .inl ⟨reply, successor⟩ =>
        successor = state ∧
          if state then reply = .accept else reply = .reject ∨ reply = .alternate
    | .probe, .inl ⟨_, successor⟩ => successor = state
    | _, .inr reason => nomatch reason
  total state command := by
    cases command with
    | await =>
        cases state with
        | false => exact ⟨.inl ⟨.reject, false⟩, rfl, Or.inl rfl⟩
        | true => exact ⟨.inl ⟨.accept, true⟩, rfl, rfl⟩
    | probe => exact ⟨.inl ⟨(), state⟩, rfl⟩

private def alternativeCharge : Charge alternatives
  | _, .await => 0
  | _, .probe => 1

private def alternativeBranch : AlternativeReply → Client alternatives 1 AlternativeView.ready
  | .accept => .halt true
  | .reject => .halt false
  | .alternate => .act .probe fun _ => .halt true

private def untrimmed : Client alternatives 2 AlternativeView.incoming :=
  .act .await alternativeBranch

private theorem alternative_filter {depth : Nat}
    (branch : AlternativeReply → Client alternatives depth AlternativeView.ready)
    (positive : (branch .accept).MustPass noTerminal true)
    (negative : ¬ (branch .reject).MustPass noTerminal false) (state : Bool) :
    (Client.act (interface := alternatives) AlternativeCommand.await branch).MustPass
      noTerminal state ↔ state = true := by
  rw [Client.mustPass_act_iff]
  constructor
  · intro passes
    cases state with
    | true => rfl
    | false => exact (negative (passes.2 .reject false ⟨rfl, Or.inl rfl⟩)).elim
  · rintro rfl
    refine ⟨fun reason _ => reason.elim, ?_⟩
    intro reply successor row
    change successor = true ∧ reply = AlternativeReply.accept at row
    obtain ⟨rfl, rfl⟩ := row
    exact positive

/-- The positive and a failing run from the negative spend zero. A second
actual run from the negative spends one and passes. -/
theorem cheap_negative_does_not_certify_untrimmed :
    (∀ state, untrimmed.MustPass noTerminal state ↔ state = true) ∧
    Within alternativeCharge untrimmed true 0 ∧
    CheapReject alternativeCharge noTerminal untrimmed false 0 ∧
    Runs alternativeCharge untrimmed false (.verdict true) 1 ∧
    ¬ Within alternativeCharge untrimmed false 0 := by
  have overspends : Runs alternativeCharge untrimmed false (.verdict true) 1 :=
    Or.inr ⟨.alternate, false, 1, ⟨rfl, Or.inr rfl⟩,
      Or.inr ⟨(), false, 0, rfl, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  refine ⟨?_, ?_, ?_, overspends, fun within => (by decide : ¬ 1 ≤ 0) (within _ _ overspends)⟩
  · intro state
    exact alternative_filter alternativeBranch ((Client.mustPass_halt_iff _ _ _).2 rfl)
      (fun pass => Bool.noConfusion (pass _ rfl)) state
  · rw [untrimmed, within_act_iff]
    refine ⟨by decide, ?_⟩
    intro reply successor row
    change successor = true ∧ reply = AlternativeReply.accept at row
    obtain ⟨rfl, rfl⟩ := row
    intro ending spent runs
    obtain ⟨_, rfl⟩ := runs
    exact Nat.zero_le _
  · refine ⟨.verdict false, 0, ?_, Bool.noConfusion, by decide⟩
    exact Or.inr ⟨.reject, false, 0, ⟨rfl, Or.inl rfl⟩, ⟨rfl, rfl⟩, rfl⟩

/-- The trim uses a passing halt on the alternative and keeps the exact must
filter. It charges zero even on that alternative. -/
theorem passing_trim_repairs_negative_alternative :
    (∀ state, (trim alternativeCharge 0 untrimmed).MustPass noTerminal state ↔ state = true) ∧
    (∀ state, Within alternativeCharge (trim alternativeCharge 0 untrimmed) state 0) ∧
    Runs alternativeCharge (trim alternativeCharge 0 untrimmed) false (.verdict true) 0 := by
  refine ⟨?_, fun state => within_trim alternativeCharge 0 untrimmed state, ?_⟩
  · intro state
    change (Client.act (interface := alternatives) AlternativeCommand.await
      (fun reply => trim alternativeCharge 0 (alternativeBranch reply))).MustPass
        noTerminal state ↔ state = true
    apply alternative_filter
    · intro ending ends
      change ending = .verdict true at ends
      subst ending
      rfl
    · intro passes
      exact Bool.noConfusion (passes _ rfl)
  · exact Or.inr ⟨.alternate, false, 0, ⟨rfl, Or.inr rfl⟩, ⟨rfl, rfl⟩, rfl⟩

private inductive HiddenCommand : Slot → Type
  | probe : HiddenCommand .live

/-- Every reply removes the slot from the client's inventory. A removal is an
uncharged relinquishment on the cheap rows and a charged use on one row. -/
private abbrev hidden : Interface where
  View := Slot
  State _ := Bool
  Command := HiddenCommand
  Response _ := Bool
  next {_} {command} _ := match command with
    | .probe => .spent
  Terminal := Empty
  row state command
    | .inl ⟨response, successor⟩ =>
      match command with
      | .probe => (response = true ∨ state = false) ∧ successor = state
    | .inr reason => nomatch reason
  total state command := by
    cases command
    exact ⟨.inl ⟨true, state⟩, Or.inl rfl, rfl⟩

private def hiddenCharge (state response : Bool) : Nat :=
  match state, response with
  | false, true => 1
  | _, _ => 0

/-- The only non-halt command removes the remaining slot. Its actual row
determines the charge, and its spent child supplies the ending. -/
private def HiddenRuns : {depth : Nat} → {view : hidden.View} →
    Client hidden depth view → Bool → Ending Empty → Nat → Prop
  | _, _, .halt pass, _, ending, spent => ending = .verdict pass ∧ spent = 0
  | _, _, .act .probe branch, state, ending, spent =>
      ∃ response successor, hidden.row state HiddenCommand.probe (.inl ⟨response, successor⟩) ∧
        (branch response).Ends successor ending ∧ spent = hiddenCharge state response

private def HiddenWithin {depth : Nat} {view : hidden.View}
    (client : Client hidden depth view) (state : Bool) (budget : Nat) : Prop :=
  ∀ ending spent, HiddenRuns client state ending spent → spent ≤ budget

private def hiddenTree : Client hidden 1 Slot.live :=
  .act .probe Client.halt

/-- Positive runs and the designated negative failure are cheap. The same
positive reply is delivered on an expensive negative alternative. -/
theorem hidden_charge_has_cheap_signed_witnesses :
    (∀ state, hiddenTree.MustPass noTerminal state ↔ state = true) ∧
    HiddenWithin hiddenTree true 0 ∧
    HiddenRuns hiddenTree false (.verdict false) 0 ∧
    HiddenRuns hiddenTree false (.verdict true) 1 ∧
    (∀ state, HiddenWithin hiddenTree state 1) := by
  refine ⟨?_, ?_, ⟨false, false, ⟨Or.inr rfl, rfl⟩, rfl, rfl⟩,
    ⟨true, false, ⟨Or.inl rfl, rfl⟩, rfl, rfl⟩, ?_⟩
  · intro state
    rw [hiddenTree, Client.mustPass_act_iff]
    constructor
    · intro passes
      cases state with
      | true => rfl
      | false =>
          exact (Client.mustPass_halt_iff _ _ _).1 (passes.2 false false ⟨Or.inr rfl, rfl⟩)
    · rintro rfl
      refine ⟨fun reason _ => reason.elim, ?_⟩
      intro response successor row
      change (response = true ∨ true = false) ∧ successor = true at row
      have returnsTrue := row.1.resolve_right Bool.noConfusion
      exact (Client.mustPass_halt_iff _ _ _).2 returnsTrue
  · intro ending spent runs
    obtain ⟨_, _, _, _, rfl⟩ := runs
    exact Nat.le_refl _
  · intro state ending spent runs
    obtain ⟨response, _, _, _, rfl⟩ := runs
    cases state <;> cases response <;> decide

/-- Any exact test must invoke the probe. The expensive row charges the
client before it sees a reply, which rules out every repair at budget zero. -/
theorem hidden_charge_blocks_zero_budget_repair :
    ¬ ∃ (depth : Nat) (client : Client hidden depth Slot.live),
      (∀ state, client.MustPass noTerminal state ↔ state = true) ∧
      (∀ state, HiddenWithin client state 0) := by
  rintro ⟨_, client, filter, within⟩
  refine Client.casesOn (motive := fun _ _ program =>
    (∀ state, program.MustPass noTerminal state ↔ state = true) →
    (∀ state, HiddenWithin program state 0) → False) client ?_ ?_ filter within
  · intro depth view pass realizes _
    have accepts := (Client.mustPass_halt_iff _ _ _).1 ((realizes true).2 rfl)
    have alsoAccepts :=
      (Client.mustPass_halt_iff (I := hidden) (view := view) (depth := depth) noTerminal false pass).2 accepts
    exact Bool.noConfusion ((realizes false).1 alsoAccepts)
  · intro depth view command branch _ budget
    cases command
    obtain ⟨ending, ends⟩ := (branch true).exists_ending false
    have expensive : HiddenRuns (Client.act (interface := hidden) HiddenCommand.probe branch)
        false ending 1 := ⟨true, false, ⟨Or.inl rfl, rfl⟩, ends, rfl⟩
    exact (by decide : ¬ 1 ≤ 0) (budget false _ _ expensive)

end Minerva.Transition.AffineProbeBudgetExamples

/-- info: 'Minerva.Transition.AffineProbeBudgetExamples.free_selector_must_and_may' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudgetExamples.free_selector_must_and_may

/-- info: 'Minerva.Transition.AffineProbeBudgetExamples.free_selector_zero_losing_certificate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudgetExamples.free_selector_zero_losing_certificate

/-- info: 'Minerva.Transition.AffineProbeBudgetExamples.free_selector_minimum_spend_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudgetExamples.free_selector_minimum_spend_one

/-- info: 'Minerva.Transition.AffineProbeBudgetExamples.cheap_negative_does_not_certify_untrimmed' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudgetExamples.cheap_negative_does_not_certify_untrimmed

/-- info: 'Minerva.Transition.AffineProbeBudgetExamples.passing_trim_repairs_negative_alternative' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudgetExamples.passing_trim_repairs_negative_alternative

/-- info: 'Minerva.Transition.AffineProbeBudgetExamples.hidden_charge_has_cheap_signed_witnesses' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudgetExamples.hidden_charge_has_cheap_signed_witnesses

/-- info: 'Minerva.Transition.AffineProbeBudgetExamples.hidden_charge_blocks_zero_budget_repair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudgetExamples.hidden_charge_blocks_zero_budget_repair

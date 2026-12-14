import Minerva.Transition.FixedCapTableCutoff
import Minerva.Transition.FixedCapHistoryExamples

set_option autoImplicit false

/-! # Sharpness and correlation controls for fixed-cap comparison -/

namespace Minerva.Transition.FixedCapNormalExamples

open TypedExitTesting PairedRowSpend FixedCapHistory FixedCapHistoryExamples FixedCapNormal FixedCapCutoff

private noncomputable def sharpPair : StatePair terminalOnly 4 :=
  pair (normalize 4 (terminalRoot true 2)) (normalize 4 (terminalRoot true 3))

theorem terminal_pair_count_one : reachableCount terminalPrice sharpPair = 1 := by
  have single : ∀ x : Reachable terminalPrice sharpPair, x.val = sharpPair :=
    reachable_invariant terminalPrice sharpPair (fun n => n = sharpPair) rfl
      (fun _ _ _ ⟨_, r, _⟩ => nomatch r)
  let one : Reachable terminalPrice sharpPair ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨sharpPair, [], rfl⟩
      left_inv := fun x => Subtype.ext (single x).symm
      right_inv := fun _ => rfl }
  exact (Nat.card_congr one).trans (by simp)

private theorem zero_agrees {v : terminalOnly.View} (q : Query terminalOnly v) (zero : q.depth = 0) :
    let L : Residual terminalOnly v := root (point true 2)
    let R : Residual terminalOnly v := root (point true 3)
    q.Holds terminalPrice 4 L ↔ q.Holds terminalPrice 4 R := by
  cases q with
  | live => exact ⟨fun _ => ⟨_, _, rfl, rfl⟩, fun _ => ⟨_, _, rfl, rfl⟩⟩
  | seen _ => rfl
  | within =>
    refine ⟨fun _ => ⟨True.intro, ?_⟩, fun _ => ⟨True.intro, ?_⟩⟩
    · rintro _ _ ⟨_, rfl⟩; decide
    · rintro _ _ ⟨_, rfl⟩; decide
  | sourceAt _ _ => cases zero
  | withinAfter _ => cases zero
  | follow _ r _ => exact nomatch r

/-- Exactly one pair is reachable, all depth-zero queries agree, and a single
last command distinguishes the two prefix spends. -/
theorem final_action_attains_bound :
    reachableCount terminalPrice sharpPair = 1 ∧
    (∀ q : Query terminalOnly (), q.depth = 0 →
      (q.Holds terminalPrice 4 (terminalRoot true 2) ↔ q.Holds terminalPrice 4 (terminalRoot true 3))) ∧
    ∃ q : Query terminalOnly (), q.depth = reachableCount terminalPrice sharpPair ∧
      q.Holds terminalPrice 4 (terminalRoot true 2) ∧ ¬ q.Holds terminalPrice 4 (terminalRoot true 3) := by
  refine ⟨terminal_pair_count_one, fun q h => zero_agrees q h, .withinAfter (), ?_,
    terminal_fee_without_reply.2⟩
  exact terminal_pair_count_one.symm

/-- Both body states are possible with prefix spends zero and one. The side
parameter selects the state carrying one. Only the true body state can incur
the outgoing fee three. -/
def assigned (side : Bool) : History (table .costs) () :=
  fun s k => s.1 = .body ∧ k = (if s.2 = side then 1 else 0)

theorem assignment_marginals :
    (∀ s, (∃ k, assigned true s k) ↔ ∃ k, assigned false s k) ∧
    (∀ k, (∃ s, assigned true s k) ↔ ∃ s, assigned false s k) := by
  constructor
  · intro s
    exact ⟨fun ⟨_, h, _⟩ => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => ⟨_, h, rfl⟩⟩
  · intro k
    constructor <;> rintro ⟨⟨phase, side⟩, _, rfl⟩ <;> cases side
    · exact ⟨(.body, true), rfl, rfl⟩
    · exact ⟨(.body, false), rfl, rfl⟩
    · exact ⟨(.body, true), rfl, rfl⟩
    · exact ⟨(.body, false), rfl, rfl⟩

theorem assignment_breaks_unpaired_order :
    Witness (price .costs) 3 (root (assigned true)) (root (assigned false)) (.withinAfter ()) := by
  constructor
  · intro safe
    have paid : (price .costs).priced (v := ()) (.body, true) () (.inl ⟨true, (.body, true)⟩) 3 :=
      ⟨rfl, rfl⟩
    exact (by decide : ¬ 1 + 3 ≤ 3) ((withinAfter_iff_rows ..).1 safe |>.2 _ 1 ⟨rfl, rfl⟩ _ 3 paid)
  · apply (withinAfter_iff_rows ..).2
    refine ⟨True.intro, ?_⟩
    rintro ⟨phase, side⟩ _ ⟨h, rfl⟩ (⟨r, t⟩ | z) inc ⟨row, rfl⟩
    · obtain rfl : phase = .body := h
      cases side <;> cases r <;> simp [fee]
    · exact nomatch row.1

/-- A typed reply may have no concrete delivery. The earlier terminal costs
two, so after selecting that absent reply the residual is empty and saturated
and still remembers its source reason. -/
def noDelivery : Interface where
  View := Unit
  State _ := Unit
  Command _ := Unit
  Response _ := Bool
  next _ := ()
  Terminal := Nat
  row _ _ o := match o with
    | .inr z => z = (7 : Nat)
    | .inl _ => False
  total _ _ := ⟨.inr (7 : Nat), rfl⟩

def noDeliveryPrice : Pricing noDelivery where
  priced s a o k := noDelivery.row s a o ∧ k = 2
  project _ _ _ := ⟨fun h => ⟨2, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

theorem empty_derivative_retains_overflow :
    let F : Residual noDelivery () := root (point () 0)
    let D := step noDeliveryPrice 1 F () false
    ¬ Live D.history ∧ ¬ Good 1 D ∧ D.seen (7 : Nat) ∧
      ∃ bits : noDelivery.State () → Bool, (normalize 1 D).2 = .inl bits ∧ bits () = false := by
  dsimp only
  let F : Residual noDelivery () := root (point () 0)
  let D := step noDeliveryPrice 1 F () false
  have empty : ¬ Live D.history := by
    rintro ⟨_, _, _, _, _, _, ⟨row, _⟩, _⟩
    exact row
  have failed : ¬ Good 1 D := fun good =>
    (by decide : ¬ 0 + 2 ≤ 1) ((withinAfter_iff_rows ..).1 ((good_step ..).1 good) |>.2 () 0 ⟨rfl, rfl⟩ (.inr (7 : Nat)) 2 ⟨rfl, rfl⟩)
  refine ⟨empty, failed, Or.inr ⟨(), 0, ⟨rfl, rfl⟩, rfl⟩, ?_⟩
  classical
  change ∃ bits, (normalize 1 D).2 = Sum.inl bits ∧ bits () = false
  simp only [normalize, if_neg failed, Sum.inl.injEq, exists_eq_left']
  exact decide_eq_false (fun ⟨k, h⟩ => empty ⟨(), k, h⟩)

def noDeliveryTable : PairedRowBudget.Table noDeliveryPrice where
  views := [()]
  states _ := [()]
  commands _ := [()]
  responses _ := [false, true]
  allViews v := by cases v; simp
  allStates s := by cases s; simp
  allCommands a := by cases a; simp
  allResponses r := by cases r <;> simp
  rows _ _ := [(.inr (7 : Nat), 2)]
  exactRow s a o k := by
    cases o with
    | inl x =>
      change ((Sum.inl x, k) ∈ [(Sum.inr (7 : Nat), 2)]) ↔ False ∧ k = 2
      simp
    | inr z =>
      change (((Sum.inr (show Nat from z) : (Σ _ : Bool, Unit) ⊕ Nat), k) ∈ [(.inr 7, 2)]) ↔
        (show Nat from z) = 7 ∧ k = 2
      simp

/-- One actual reason suffices even when the terminal type is all naturals,
and the two initial reason masks can be arbitrary predicates on that type. -/
theorem infinite_reason_carrier (b : Nat) (s : StatePair noDelivery b) :
    FixedCapTableCutoff.reasons noDeliveryTable = [(7 : Nat)] ∧ Finite (Reachable noDeliveryPrice s) :=
  ⟨rfl, FixedCapTableCutoff.table_finite_reachable noDeliveryTable s⟩

end Minerva.Transition.FixedCapNormalExamples

/-- info: 'Minerva.Transition.FixedCapNormalExamples.terminal_pair_count_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormalExamples.terminal_pair_count_one

/-- info: 'Minerva.Transition.FixedCapNormalExamples.final_action_attains_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormalExamples.final_action_attains_bound

/-- info: 'Minerva.Transition.FixedCapNormalExamples.assignment_marginals' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormalExamples.assignment_marginals

/-- info: 'Minerva.Transition.FixedCapNormalExamples.assignment_breaks_unpaired_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormalExamples.assignment_breaks_unpaired_order

/-- info: 'Minerva.Transition.FixedCapNormalExamples.empty_derivative_retains_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormalExamples.empty_derivative_retains_overflow

/-- info: 'Minerva.Transition.FixedCapNormalExamples.infinite_reason_carrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapNormalExamples.infinite_reason_carrier

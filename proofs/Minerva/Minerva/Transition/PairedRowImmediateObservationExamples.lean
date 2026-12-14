import Minerva.Transition.PairedRowImmediateObservation

set_option autoImplicit false

namespace Minerva.Transition.PairedRowImmediateObservationExamples

open TypedExitTesting (Interface Client Ending)
open PairedRowSpend
open PairedRowImmediateObservation

private def boundary : Interface where
  View := Bool
  State _ := Bool
  Command v := if v then Empty else Unit
  Response _ := Unit
  next _ := true
  Terminal := Unit
  row _ _
    | .inl out => out.2 = false
    | .inr _ => True
  total _ _ := ⟨.inl ⟨(), false⟩, rfl⟩

private def terminalFee (high : Nat) (s : Bool) : Nat := if s then high else 0

private def prices (high : Nat) : Pricing boundary where
  priced s _
    | .inl out => fun k => out.2 = false ∧ k = 10
    | .inr _ => fun k => k = terminalFee high s
  project s a o := by
    cases o with
    | inl out => exact ⟨fun hit => ⟨10, hit, rfl⟩, fun ⟨_, hit, _⟩ => hit⟩
    | inr _ => exact ⟨fun _ => ⟨terminalFee high s, rfl⟩, fun _ => trivial⟩

private theorem clipped (high : Nat) (bounded : high ≤ 10) :
    Match (prices high) (fun {_} _ _ => (() : Unit) = ()) := by
  apply match_of_classMaxima (fun _ => Unit) (fun _ _ => ()) (fun _ _ _ _ => some 10)
    (immediatePeak := fun _ _ => 10)
  · intro _ a r s
    constructor
    · intro target k attained
      have same : 10 = k := Option.some.inj attained
      subst k
      exact ⟨false, rfl, rfl, rfl⟩
    · rintro target k ⟨_, _, _, rfl⟩
      exact ⟨10, rfl, Nat.le_refl _⟩
  · intro _ s t a _ reason
    exact ⟨fun _ => ⟨terminalFee high t, rfl⟩, fun _ => ⟨terminalFee high s, rfl⟩⟩
  · intro _ s a
    constructor
    · intro _ k attained
      have same : 10 = k := Option.some.inj attained
      subst k
      exact ⟨.inl ⟨(), false⟩, rfl, rfl⟩
    · rintro _ k ⟨outcome, row⟩
      refine ⟨10, rfl, ?_⟩
      cases outcome with
      | inl out => exact Nat.le_of_eq row.2
      | inr reason =>
        change k = terminalFee high s at row
        subst k
        cases s <;> simp [terminalFee, bounded]

/-- A terminal charge can vary under an actual continuing fee of ten. -/
theorem terminal_fee_masked :
    (∀ (depth : Nat) (c : Client boundary depth false),
      (∀ e, c.Ends false e ↔ c.Ends true e) ∧
      (∀ b, Safe (prices 1) c (initial (· = false)) b ↔
        Safe (prices 1) c (initial (· = true)) b)) ∧
    ∀ {R : PairedRowObservation.StateRelation boundary}, R (v := false) true false →
      ¬ PairedRowObservation.Match (prices 1) R := by
  refine ⟨fun _ c => (clipped 1 (by decide)).observations (fun _ => rfl) c rfl, ?_⟩
  intro R related strict
  obtain ⟨reason, l, paid, le⟩ :=
    strict.terminalSpend (v := false) (a := ()) (reason := ()) (k := 1) related rfl
  change l = 0 at paid
  rw [paid] at le
  exact Nat.not_succ_le_zero _ le

private def probe : Client boundary 1 false := .act () (fun _ => .halt false)

/-- Crossing the continuing fee changes the observed one-command cap. -/
theorem terminal_fee_above_headroom :
    Safe (prices 11) probe (initial (· = false)) 10 ∧
      ¬ Safe (prices 11) probe (initial (· = true)) 10 := by
  rw [safe_initial_iff, safe_initial_iff]
  constructor
  · rintro _ rfl e k (⟨reason, fee, ending⟩ | ⟨r, t, inc, tail, fee, ending, rfl⟩)
    · change k = 0 at fee
      simp [fee]
    · obtain ⟨_, rfl⟩ := fee
      obtain ⟨_, rfl⟩ := ending
      decide
  · intro safe
    have impossible := safe true rfl (.source ()) 11 (Or.inl ⟨(), rfl, rfl⟩)
    exact Nat.not_succ_le_self 10 impossible

end Minerva.Transition.PairedRowImmediateObservationExamples

/-- info: 'Minerva.Transition.PairedRowImmediateObservationExamples.terminal_fee_masked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowImmediateObservationExamples.terminal_fee_masked

/-- info: 'Minerva.Transition.PairedRowImmediateObservationExamples.terminal_fee_above_headroom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowImmediateObservationExamples.terminal_fee_above_headroom

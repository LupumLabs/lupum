import Minerva.Transition.PairedRowSpend

set_option autoImplicit false

/-!
# Correlated prices behind one public response

Two stages each retire a distinct offered slot. Its row can spend the slot or
discard it for free. Every first-stage continuation delivers unit and enters
the second stage; the next command ends the source. The hidden Boolean selects
the second-stage charge. This finite table models these effects directly.

The classwise examples reuse the row support with supplied prefix spends and
vary the fees to check which classes preserve the attained maximum.
-/

namespace Minerva.Transition.PairedRowSpendExamples

open Minerva.Transition.TypedExitTesting
open Minerva.Transition.PairedRowSpend

private abbrev Outcome := (Σ _ : Unit, Bool) ⊕ Bool

private def row : Bool → Bool → Outcome → Prop
  | false, s, .inl ⟨_, t⟩ => s = true → t = true
  | true, s, .inr reason => reason = s
  | _, _, _ => False

private def model : Interface where
  View := Bool
  State _ := Bool
  Command _ := Unit
  Response _ := Unit
  next _ := true
  Terminal := Bool
  row {v} s _ o := row v s o
  total := by
    intro v s a
    cases v with
    | false => exact ⟨.inl ⟨(), s⟩, fun h => h⟩
    | true => exact ⟨.inr s, rfl⟩

private def firstPrice (swap s t : Bool) : Nat :=
  if s then 0 else if t = swap then 1 else 0

private def lastPrice (t : Bool) : Nat := if t then 1 else 0

private def price (swap : Bool) : Bool → Bool → Outcome → Nat
  | false, s, .inl ⟨_, t⟩ => firstPrice swap s t
  | true, s, .inr _ => lastPrice s
  | _, _, _ => 0

private def prices (swap : Bool) : Pricing model where
  priced {v} s a o k := model.row s a o ∧ k = price swap v s o
  project _ _ _ := ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

private def finishClient : Client model 1 true := .act () (fun _ => .halt true)
private def policy : Client model 2 false := .act () (fun _ => finishClient)
private def start : History model false := initial (· = false)
private def posterior (swap : Bool) : History model true := advance (prices swap) start () ()

private theorem posterior_iff (swap t : Bool) (k : Nat) :
    posterior swap t k ↔ k = firstPrice swap false t := by
  constructor
  · rintro ⟨s, past, inc, ⟨rfl, rfl⟩, ⟨_, rfl⟩, rfl⟩
    exact Nat.zero_add _
  · rintro rfl
    exact ⟨false, 0, _, ⟨rfl, rfl⟩, ⟨fun h => Bool.noConfusion h, rfl⟩, (Nat.zero_add _).symm⟩

private theorem finish_iff (swap t : Bool) (e : Ending Bool) (k : Nat) :
    Runs (prices swap) finishClient t e k ↔ e = .source t ∧ k = lastPrice t := by
  constructor
  · rintro (⟨reason, ⟨row, eq⟩, rfl⟩ | ⟨_, _, _, _, ⟨row, _⟩, _, _⟩)
    · exact ⟨congrArg Ending.source row, eq⟩
    · exact row.elim
  · rintro ⟨rfl, rfl⟩
    exact Or.inl ⟨t, ⟨rfl, rfl⟩, rfl⟩

private theorem policy_iff (swap s : Bool) (e : Ending Bool) (k : Nat) :
    Runs (prices swap) policy s e k ↔
      ∃ t, (s = true → t = true) ∧ e = .source t ∧ k = firstPrice swap s t + lastPrice t := by
  constructor
  · rintro (⟨_, ⟨no, _⟩, _⟩ | ⟨r, t, inc, rest, ⟨allowed, rfl⟩, run, rfl⟩)
    · exact no.elim
    · obtain ⟨rfl, rfl⟩ := (finish_iff swap t e rest).1 run
      exact ⟨t, allowed, rfl, rfl⟩
  · rintro ⟨t, allowed, rfl, rfl⟩
    exact Or.inr ⟨(), t, _, _, ⟨allowed, rfl⟩, (finish_iff ..).2 ⟨rfl, rfl⟩, rfl⟩

/-- The posterior has the same two concrete states and the same set of spent
amounts in both tables, at the one delivered case and the same child. -/
theorem swapped_posteriors_same_marginals :
    (∀ t, (∃ k, posterior false t k) ↔ ∃ k, posterior true t k) ∧
    (∀ k, (∃ t, posterior false t k) ↔ ∃ t, posterior true t k) := by
  constructor
  · intro t
    exact ⟨fun _ => ⟨_, (posterior_iff ..).2 rfl⟩, fun _ => ⟨_, (posterior_iff ..).2 rfl⟩⟩
  · intro k
    constructor
    · rintro ⟨t, h⟩
      refine ⟨!t, (posterior_iff ..).2 ?_⟩
      have h' := (posterior_iff ..).1 h
      cases t <;> exact h'
    · rintro ⟨t, h⟩
      refine ⟨!t, (posterior_iff ..).2 ?_⟩
      have h' := (posterior_iff ..).1 h
      cases t <;> exact h'

/-- A unit of past spend on the expensive successor changes worst spend from
one to two. The very same policy uses the same continuation for both states. -/
theorem swapped_prices_change_budget :
    Safe (prices false) policy start 1 ∧ ¬ Safe (prices false) policy start 0 ∧
    ¬ Safe (prices true) policy start 1 ∧
    Safe (prices true) policy start 2 := by
  constructor
  · rintro s k ⟨rfl, rfl⟩ e rest run
    obtain ⟨t, _, rfl, rfl⟩ := (policy_iff ..).1 run
    cases t <;> decide
  constructor
  · intro safe
    have run : Runs (prices false) policy false (.source true) 1 :=
      (policy_iff ..).2 ⟨true, fun _ => rfl, rfl, rfl⟩
    have le := safe false 0 ⟨rfl, rfl⟩ _ _ run
    omega
  constructor
  · intro safe
    have run : Runs (prices true) policy false (.source true) 2 :=
      (policy_iff ..).2 ⟨true, fun _ => rfl, rfl, rfl⟩
    have le := safe false 0 ⟨rfl, rfl⟩ _ _ run
    omega
  · rintro s k ⟨rfl, rfl⟩ e rest run
    obtain ⟨t, _, rfl, rfl⟩ := (policy_iff ..).1 run
    cases t <;> decide

/-- Source false admits a zero-spend rejection and a two-spend acceptance.
All runs from source true pass and cost one. A cheap signed witness therefore
coexists with a violated budget on the negative's actual alternative. -/
theorem cheap_rejection_and_expensive_alternative :
    AffineProbeBudget.Signed id policy (· = true) (· = false) ∧
    (∀ e k, Runs (prices true) policy true e k → k = 1) ∧
    Runs (prices true) policy false (.source false) 0 ∧
    Runs (prices true) policy false (.source true) 2 ∧
    ¬ Safe (prices true) policy (initial (fun _ => True)) 1 := by
  have cheap : Runs (prices true) policy false (.source false) 0 :=
    (policy_iff ..).2 ⟨false, by decide, rfl, rfl⟩
  have expensive : Runs (prices true) policy false (.source true) 2 :=
    (policy_iff ..).2 ⟨true, fun _ => rfl, rfl, rfl⟩
  refine ⟨(signed_iff_priced (prices true) ..).2 ⟨?_, ?_⟩, ?_, cheap, expensive, ?_⟩
  · rintro _ rfl e k run
    obtain ⟨t, forced, rfl, _⟩ := (policy_iff ..).1 run
    exact forced rfl
  · rintro _ rfl
    exact ⟨_, 0, cheap, by change false ≠ true; decide⟩
  · intro e k run
    obtain ⟨t, forced, rfl, rfl⟩ := (policy_iff ..).1 run
    rw [forced rfl]
    rfl
  · intro safe
    have le := safe false 0 ⟨trivial, rfl⟩ _ _ expensive
    omega

private def oneClass (_ : Bool) : Unit := ()

private def classHistory : History model false :=
  fun s k => (s = false ∧ k = 1) ∨ (s = true ∧ k = 5)

private theorem classHistory_maxima :
    FiberMaxima (projectFiber oneClass classHistory) (fun _ => some 5) := by
  constructor
  · intro _ k present
    cases present
    exact ⟨true, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · rintro _ k ⟨s, _, reached⟩
    rcases reached with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨5, rfl, by decide⟩

private def classPrice (s t : Bool) : Nat := if s = t then 2 else 0

private def classPrices : Pricing model where
  priced s a o k := model.row s a o ∧ k = match o with
    | .inl ⟨_, t⟩ => classPrice s t
    | .inr _ => 0
  project _ _ _ := ⟨fun row => ⟨_, row, rfl⟩, fun ⟨_, row, _⟩ => row⟩

private theorem classFees_maxima :
    ClassFeeMaxima classPrices (v := false) () () oneClass oneClass (fun _ _ => some 2) := by
  intro s
  constructor
  · intro _ fee present
    cases present
    refine ⟨s, rfl, fun h => h, ?_⟩
    change 2 = classPrice s s
    simp [classPrice]
  · rintro _ fee ⟨t, _, _, paid⟩
    change fee = classPrice s t at paid
    subst fee
    refine ⟨2, rfl, ?_⟩
    unfold classPrice
    split <;> decide

private theorem no_seven_at_false : ¬ advance classPrices classHistory () () false 7 := by
  rintro ⟨s, past, inc, reached, ⟨allowed, paid⟩, sum⟩
  rcases reached with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases paid
    cases sum
  · exact Bool.noConfusion (allowed rfl)

/-- Both sources can pay two at different successors. The source with past
five supplies a row reaching spend seven at its own successor. -/
theorem class_peak_uses_its_source_row :
    classPrices.priced (v := false) false () (.inl ⟨(), false⟩) 2 ∧
    advanceClassMaxima (fun (_ : Unit) => some 5) (fun _ (_ : Unit) => some 2) () = some 7 ∧
    advance classPrices classHistory () () true 7 ∧
    ¬ advance classPrices classHistory () () false 7 := by
  have peak : advanceClassMaxima (fun (_ : Unit) => some 5) (fun _ (_ : Unit) => some 2) () =
      some 7 := by decide
  have folded := classMaxima_advance classPrices (v := false) () () oneClass oneClass
    classHistory_maxima classFees_maxima
  refine ⟨⟨fun h => h, rfl⟩, peak, ?_, no_seven_at_false⟩
  obtain ⟨t, _, reached⟩ := folded.1 () 7 peak
  cases t
  · exact (no_seven_at_false reached).elim
  · exact reached

/-- Pooling fees from both source representatives predicts an unattainable
total when the one that attained the largest past always pays zero. -/
theorem pooled_fee_can_overstate_spend :
    (¬ ∃ fees, ClassFeeMaxima (prices false) (v := false) () () oneClass oneClass fees) ∧
    advanceClassMaxima (fun (_ : Unit) => some 5) (fun _ (_ : Unit) => some 1) () = some 6 ∧
    ¬ projectFiber oneClass (advance (prices false) classHistory () ()) () 6 := by
  refine ⟨?_, by decide, ?_⟩
  · rintro ⟨fees, actual⟩
    obtain ⟨fee, present, le⟩ := (actual false).2 () 1 ⟨false, rfl, fun h => h, rfl⟩
    obtain ⟨t, _, _, paid⟩ := (actual true).1 () fee present
    change fee = firstPrice false true t at paid
    simp [firstPrice] at paid
    omega
  · rintro ⟨t, _, s, past, inc, reached, ⟨_, paid⟩, sum⟩
    rcases reached with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases t <;> cases paid <;> cases sum

/-- Equal global fee maxima coexist with different supports for a single
target class. Copying the global fee to that class predicts a spurious total. -/
theorem class_fee_support_is_per_target :
    ClassFeeMaxima classPrices (v := false) () () oneClass oneClass (fun _ _ => some 2) ∧
    (¬ ∃ fees, ClassFeeMaxima classPrices (v := false) () () oneClass id fees) ∧
    advanceClassMaxima (fun (_ : Unit) => some 5) (fun _ (_ : Bool) => some 2) false = some 7 ∧
    ¬ projectFiber id (advance classPrices classHistory () ()) false 7 := by
  refine ⟨classFees_maxima, ?_, by decide, ?_⟩
  · rintro ⟨fees, actual⟩
    obtain ⟨fee, present, _⟩ := (actual false).2 false 2 ⟨false, rfl, fun h => h, rfl⟩
    obtain ⟨t, ht, allowed, _⟩ := (actual true).1 false fee present
    change t = false at ht
    subst t
    exact Bool.noConfusion (allowed rfl)
  · rintro ⟨t, ht, reached⟩
    change t = false at ht
    subst t
    exact no_seven_at_false reached

private def zeroStart : History model false := initial (· = true)

private def zeroPeak (s : Bool) : Option Nat := if s then some 0 else none

private theorem zeroStart_maxima : FiberMaxima (projectFiber id zeroStart) zeroPeak := by
  constructor
  · intro s k present
    cases s <;> cases present
    exact ⟨true, rfl, rfl, rfl⟩
  · rintro s k ⟨t, ht, rfl, rfl⟩
    change true = s at ht
    subst s
    exact ⟨0, rfl, Nat.le_refl _⟩

private def zeroFees : Bool → Bool → Option Nat
  | true, false => none
  | s, t => some (firstPrice false s t)

private theorem zeroFees_maxima :
    ClassFeeMaxima (prices false) (v := false) () () id id zeroFees := by
  intro s
  constructor
  · intro t k present
    cases s <;> cases t <;> cases present
    · exact ⟨false, rfl, fun h => h, rfl⟩
    · exact ⟨true, rfl, fun _ => rfl, rfl⟩
    · exact ⟨true, rfl, fun _ => rfl, rfl⟩
  · rintro t k ⟨u, hu, allowed, paid⟩
    change u = t at hu
    subst u
    cases s <;> cases t <;>
      first | exact Bool.noConfusion (allowed rfl)
            | exact ⟨k, by cases paid; rfl, Nat.le_refl _⟩

/-- The reached free continuation has a present zero peak. The missing
continuation has no peak or attained spend. -/
theorem class_advance_preserves_reachable_zero :
    advanceClassMaxima zeroPeak zeroFees true = some 0 ∧
    advanceClassMaxima zeroPeak zeroFees false = none ∧
    projectFiber id (advance (prices false) zeroStart () ()) true 0 ∧
    ∀ k, ¬ projectFiber id (advance (prices false) zeroStart () ()) false k := by
  have present : advanceClassMaxima zeroPeak zeroFees true = some 0 := by decide
  have absent : advanceClassMaxima zeroPeak zeroFees false = none := by decide
  have folded := classMaxima_advance (C := Bool) (D := Bool) (prices false) (v := false) () ()
    id id zeroStart_maxima zeroFees_maxima
  refine ⟨present, absent, folded.1 true 0 present, ?_⟩
  intro k reached
  obtain ⟨_, hit, _⟩ := folded.2 false k reached
  rw [absent] at hit
  cases hit

end Minerva.Transition.PairedRowSpendExamples

/-- info: 'Minerva.Transition.PairedRowSpendExamples.swapped_posteriors_same_marginals' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpendExamples.swapped_posteriors_same_marginals

/-- info: 'Minerva.Transition.PairedRowSpendExamples.swapped_prices_change_budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpendExamples.swapped_prices_change_budget

/-- info: 'Minerva.Transition.PairedRowSpendExamples.cheap_rejection_and_expensive_alternative' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpendExamples.cheap_rejection_and_expensive_alternative

/-- info: 'Minerva.Transition.PairedRowSpendExamples.class_peak_uses_its_source_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpendExamples.class_peak_uses_its_source_row

/-- info: 'Minerva.Transition.PairedRowSpendExamples.pooled_fee_can_overstate_spend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpendExamples.pooled_fee_can_overstate_spend

/-- info: 'Minerva.Transition.PairedRowSpendExamples.class_fee_support_is_per_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpendExamples.class_fee_support_is_per_target

/-- info: 'Minerva.Transition.PairedRowSpendExamples.class_advance_preserves_reachable_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpendExamples.class_advance_preserves_reachable_zero

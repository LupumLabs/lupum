import Minerva.Transition.PairedRowBudgetRules
import Mathlib.Algebra.Order.Monoid.WithTop

set_option autoImplicit false

/-! # Remaining credit for a shared typed callback

One callback is checked against every admitted entry. Its signed requirements
combine by union. Its remaining credit at a state combines by minimum.
Infinity records absence of a budget obligation at that state.
-/

namespace Minerva.Transition.SharedCallbackCredit

open TypedExitTesting (Interface Client)
open PairedRowBudget (Peaks Table Outcome preparePeaks affordable)
open PairedRowSpend (Pricing Runs)

universe i
variable {I : Interface.{i}} {p : Pricing I} {v : I.View} {b d : Nat}

abbrev Credit := WithTop Nat

/-- All fields concern one exact view and its complete continuation states. -/
structure Goal (I : Interface.{i}) (v : I.View) where
  positive : Finset (I.State v)
  negative : Finset (I.State v)
  credit : I.State v → Credit

def Goal.Fits (p : Pricing I) (conv : I.Terminal → Bool) (g : Goal I v)
    (c : Client I d v) : Prop :=
  AffineProbeBudget.Signed conv c (· ∈ g.positive) (· ∈ g.negative) ∧
    ∀ s e k, Runs p c s e k → (k : Credit) ≤ g.credit s

def ofPeaks (peaks : Peaks I b v) (s : I.State v) : Credit :=
  match peaks s with
  | none => ⊤
  | some past => (b - past.val : Nat)

theorem le_ofPeaks_iff (peaks : Peaks I b v) (s : I.State v) (cost : Nat) :
    (cost : Credit) ≤ ofPeaks peaks s ↔
      ∀ past, peaks.history s past → past + cost ≤ b := by
  cases present : peaks s with
  | none => simp [ofPeaks, Peaks.history, present]
  | some past =>
    have credit : ofPeaks peaks s = ((b - past.val : Nat) : Credit) := by
      simp [ofPeaks, present]
    have amounts : ((cost : Credit) ≤ ((b - past.val : Nat) : Credit)) ↔
        cost ≤ b - past.val := WithTop.coe_le_coe
    rw [credit, amounts]
    simp only [Peaks.history, present, Option.map_some, Option.some.injEq]
    have legal : past.val ≤ b := Nat.le_of_lt_succ past.isLt
    constructor
    · rintro limit _ rfl
      omega
    · intro within
      have bound := within past.val rfl
      omega

/-- Rebase a legal absolute goal to the remaining credit of each present state. -/
def ofBounded (g : PairedRowBudget.Goal I b v) : Goal I v :=
  ⟨g.positive, g.negative, ofPeaks g.peaks⟩

theorem ofBounded_fits_iff (p : Pricing I) (conv : I.Terminal → Bool)
    (g : PairedRowBudget.Goal I b v) (c : Client I d v) :
    (ofBounded g).Fits p conv c ↔ g.Fits p conv c := by
  constructor
  · rintro ⟨signs, budget⟩
    exact ⟨signs, fun s past hs e k run =>
      (le_ofPeaks_iff g.peaks s k).1 (budget s e k run) past hs⟩
  · rintro ⟨signs, budget⟩
    exact ⟨signs, fun s e k run => (le_ofPeaks_iff g.peaks s k).2
      (fun past hs => budget s past hs e k run)⟩

private theorem signed_union_iff [DecidableEq (I.State v)] (conv : I.Terminal → Bool)
    (c : Client I d v) (P N Q M : Finset (I.State v)) :
    AffineProbeBudget.Signed conv c (· ∈ P ∪ Q) (· ∈ N ∪ M) ↔
      AffineProbeBudget.Signed conv c (· ∈ P) (· ∈ N) ∧
      AffineProbeBudget.Signed conv c (· ∈ Q) (· ∈ M) := by
  simp only [AffineProbeBudget.Signed, Finset.mem_union, or_imp, forall_and]
  tauto

/-- Combine the obligations on one common callback. -/
def Goal.merge [DecidableEq (I.State v)] (left right : Goal I v) : Goal I v :=
  ⟨left.positive ∪ right.positive, left.negative ∪ right.negative,
    fun s => min (left.credit s) (right.credit s)⟩

theorem Goal.merge_fits_iff [DecidableEq (I.State v)] (p : Pricing I)
    (conv : I.Terminal → Bool) (left right : Goal I v) (c : Client I d v) :
    (left.merge right).Fits p conv c ↔ left.Fits p conv c ∧ right.Fits p conv c := by
  simp only [Goal.Fits, merge, signed_union_iff, le_min_iff, imp_and, forall_and]
  tauto

theorem merge_bounded_fits_iff [DecidableEq (I.State v)] (p : Pricing I)
    (conv : I.Terminal → Bool) {other : Nat} (left : PairedRowBudget.Goal I b v)
    (right : PairedRowBudget.Goal I other v) (c : Client I d v) :
    ((ofBounded left).merge (ofBounded right)).Fits p conv c ↔
      left.Fits p conv c ∧ right.Fits p conv c := by
  rw [Goal.merge_fits_iff, ofBounded_fits_iff, ofBounded_fits_iff]

theorem Goal.conflict (p : Pricing I) (conv : I.Terminal → Bool) {g : Goal I v}
    {s : I.State v} (positive : s ∈ g.positive) (negative : s ∈ g.negative)
    (c : Client I d v) : ¬ g.Fits p conv c := by
  rintro ⟨⟨passes, rejects⟩, _⟩
  obtain ⟨e, ends, rejected⟩ := rejects s negative
  exact rejected (passes s positive e ends)

theorem affordable_iff_credit (T : Table p) (peaks : Peaks I b v) (a : I.Command v) :
    affordable T peaks a = true ↔
      ∀ s (o : Outcome a) k, p.priced s a o k → (k : Credit) ≤ ofPeaks peaks s := by
  rw [PairedRowBudget.affordable_iff]
  constructor
  · intro within s o k row
    exact (le_ofPeaks_iff peaks s k).2 fun past hs => within s past hs o k row
  · intro within s past hs o k row
    exact (le_ofPeaks_iff peaks s k).1 (within s o k row) past hs

section Reply

variable {a : I.Command v} [∀ w, DecidableEq (I.State w)] [∀ w, Hashable (I.State w)]
  [DecidableEq (I.Response a)] [Hashable (I.Response a)]

/-- A child credit accepts a tail cost exactly when every actual arrival can pay it.
An absent parent credit imposes no condition. -/
theorem le_child_iff (T : Table p) (peaks : Peaks I b v)
    (ok : affordable T peaks a = true) (r : I.Response a) (t : I.State (I.next r)) (cost : Nat) :
    (cost : Credit) ≤ ofPeaks (preparePeaks T peaks a ok r) t ↔
      ∀ s k, p.priced s a (.inl ⟨r, t⟩) k → ((k + cost : Nat) : Credit) ≤ ofPeaks peaks s := by
  rw [le_ofPeaks_iff]
  have maxima := PairedRowBudget.preparePeaks_maxima T peaks a ok r
  constructor
  · intro within s fee row
    apply (le_ofPeaks_iff peaks s (fee + cost)).2
    intro past hp
    obtain ⟨peak, hit, le⟩ := maxima.2 t (past + fee) ⟨s, past, fee, hp, row, rfl⟩
    have bound := within peak hit
    omega
  · intro within peak hit
    obtain ⟨s, past, fee, hp, row, rfl⟩ := maxima.1 t peak hit
    have bound := (le_ofPeaks_iff peaks s (fee + cost)).1 (within s fee row) past hp
    omega

/-- Advance two admitted histories independently or intersect their credit
constraints before checking every actual arrival. -/
theorem le_min_child_iff (T : Table p) (left : Peaks I b v) {other : Nat}
    (right : Peaks I other v) (leftOk : affordable T left a = true)
    (rightOk : affordable T right a = true) (r : I.Response a)
    (t : I.State (I.next r)) (cost : Nat) :
    (cost : Credit) ≤ min (ofPeaks (preparePeaks T left a leftOk r) t)
        (ofPeaks (preparePeaks T right a rightOk r) t) ↔
      ∀ s k, p.priced s a (.inl ⟨r, t⟩) k →
        ((k + cost : Nat) : Credit) ≤ min (ofPeaks left s) (ofPeaks right s) := by
  simp only [le_min_iff, le_child_iff, imp_and, forall_and]

end Reply

end Minerva.Transition.SharedCallbackCredit

/-- info: 'Minerva.Transition.SharedCallbackCredit.le_ofPeaks_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SharedCallbackCredit.le_ofPeaks_iff

/-- info: 'Minerva.Transition.SharedCallbackCredit.ofBounded_fits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SharedCallbackCredit.ofBounded_fits_iff

/-- info: 'Minerva.Transition.SharedCallbackCredit.Goal.merge_fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SharedCallbackCredit.Goal.merge_fits_iff

/-- info: 'Minerva.Transition.SharedCallbackCredit.merge_bounded_fits_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SharedCallbackCredit.merge_bounded_fits_iff

/-- info: 'Minerva.Transition.SharedCallbackCredit.Goal.conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SharedCallbackCredit.Goal.conflict

/-- info: 'Minerva.Transition.SharedCallbackCredit.affordable_iff_credit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SharedCallbackCredit.affordable_iff_credit

/-- info: 'Minerva.Transition.SharedCallbackCredit.le_child_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SharedCallbackCredit.le_child_iff

/-- info: 'Minerva.Transition.SharedCallbackCredit.le_min_child_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SharedCallbackCredit.le_min_child_iff

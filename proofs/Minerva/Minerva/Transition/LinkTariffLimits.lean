import Minerva.Transition.LinkTariffEnvelope

set_option autoImplicit false
namespace Minerva.Transition.LinkTariffLimits

open Minerva.Transition.LinkTariffEnvelope
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Lower-closed tests only need isolation on actually differing coefficients.
Dominating the requested fee suffices. No largest fee need be attained. -/
theorem hereditary_frontier (x y : Profile R) (P : Vector R → Prop) (l : Vector R)
    (floor : ∀ p, P p → ∀ r, Active x y r → l r ≤ p r)
    (low : Realizes x y P l)
    (isolate : ∀ p, P p → ∀ r, x.reply r ≠ y.reply r →
      ∃ k, p r ≤ k ∧ Realizes x y P (probe l r k)) :
    Preserves x y P ↔ height x l = height y l ∧ ∀ p, P p → Room x y l p := by
  constructor
  · intro safe
    have hb := preserves_realized safe low
    refine ⟨hb, fun p hp r hr => ?_⟩
    have act : Active x y r := by
      by_cases h : x.reply r = none
      · exact Or.inr (fun hh => hr (h.trans hh.symm))
      · exact Or.inl h
    obtain ⟨k, hk, hit⟩ := isolate p hp r hr
    obtain ⟨a, b⟩ := (probe_eq_iff x y l r ((floor p hp r act).trans hk) hb).1
      (preserves_realized safe hit) hr
    exact ⟨(term_mono _ hk).trans a, (term_mono _ hk).trans b⟩
  · rintro ⟨hb, room⟩ p hp
    let q : Vector R := fun r => max (l r) (p r)
    have eq : ∀ r, Active x y r → q r = p r := fun r hr => max_eq_right (floor p hp r hr)
    rw [envelope_eq_iff, ← height_agrees x q p (fun r hr => eq r (Or.inl hr)),
      ← height_agrees y q p (fun r hr => eq r (Or.inr hr))]
    apply height_eq_of_headroom x y l q (fun _ => le_max_left ..) hb
    intro r hr
    have act : Active x y r := by
      by_cases h : x.reply r = none
      · exact Or.inr (fun hh => hr (h.trans hh.symm))
      · exact Or.inl h
    rw [eq r act]
    exact room p hp r hr

def zero (R : Type*) : Vector R := fun _ => 0

/-- A coordinate with equal coefficients admits every natural surcharge. -/
inductive Ceiling where
  | finite (lastSafe : Nat)
  | unlimited
deriving DecidableEq, Repr

def Ceiling.allows : Ceiling → Nat → Prop
  | .finite b, k => k ≤ b
  | .unlimited, _ => True

/-- The two zero-surcharge coefficients fit the common baseline. -/
def ceiling (a b : Option Nat) (B : Nat)
    (_leftFits : term a 0 ≤ B + 1) (_rightFits : term b 0 ≤ B + 1) : Ceiling :=
  if a = b then .unlimited else .finite (B - max (a.getD 0) (b.getD 0))

theorem room_at_iff (a b : Option Nat) (B k : Nat)
    (ha : term a 0 ≤ B + 1) (hb : term b 0 ≤ B + 1) :
    (a ≠ b → term a k ≤ B + 1 ∧ term b k ≤ B + 1) ↔ (ceiling a b B ha hb).allows k := by
  unfold ceiling
  by_cases h : a = b
  · simp [h, Ceiling.allows]
  · cases a <;> cases b <;> simp_all [Ceiling.allows, term] <;> omega

omit [DecidableEq R] in
theorem baseline_height (x : Profile R) (B : Nat) (h : envelope x (zero R) = some B) :
    height x (zero R) = B+1 := by
  change height x (zero R) = rank (some B)
  simpa only [envelope, rank_unrank] using congrArg rank h

omit [DecidableEq R] in
private theorem baseline_reply_le (x : Profile R) (B : Nat) (h : envelope x (zero R) = some B) (r : R) :
    term (x.reply r) 0 ≤ B + 1 :=
  (term_le x (zero R) r).trans (baseline_height x B h).le

def replyCeiling (x y : Profile R) (B : Nat)
    (hx : envelope x (zero R) = some B) (hy : envelope y (zero R) = some B) (r : R) : Ceiling :=
  ceiling (x.reply r) (y.reply r) B (baseline_reply_le x B hx r) (baseline_reply_le y B hy r)

/-- The sharp box of nonnegative tariffs above the old boundary. Support equality
is unnecessary for *spend*. Equality of ending observations is separate. -/
theorem greatest_ceiling (x y : Profile R) (B : Nat)
    (hx : envelope x (zero R) = some B) (hy : envelope y (zero R) = some B) (u : Vector R) :
    Preserves x y (Product (zero R) u) ↔ ∀ r, (replyCeiling x y B hx hy r).allows (u r) := by
  have bx := baseline_height x B hx
  have by' := baseline_height y B hy
  rw [product_frontier x y (zero R) u (fun _ => Nat.zero_le _)]
  have hr : ∀ r, (x.reply r ≠ y.reply r →
      term (x.reply r) (u r) ≤ height x (zero R) ∧ term (y.reply r) (u r) ≤ height x (zero R)) ↔
      (replyCeiling x y B hx hy r).allows (u r) := by
    intro r
    rw [bx]
    exact room_at_iff (x.reply r) (y.reply r) B (u r)
      (baseline_reply_le x B hx r) (baseline_reply_le y B hy r)
  exact ⟨fun h r => (hr r).1 (h.2 r), fun h => ⟨bx.trans by'.symm, fun r => (hr r).2 (h r)⟩⟩

def clip : Ceiling → Nat → Nat
  | .unlimited, ambient => ambient
  | .finite b, ambient => min b ambient

theorem clip_spec (c : Ceiling) (a k : Nat) :
    k ≤ clip c a ↔ k ≤ a ∧ c.allows k := by cases c <;> simp [clip, Ceiling.allows, and_comm]

/-- Intersecting with any finite advertised box produces its greatest safe sub-box. -/
theorem greatest_bounded_product (x y : Profile R) (B : Nat)
    (hx : envelope x (zero R) = some B) (hy : envelope y (zero R) = some B)
    (ambient u : Vector R) :
    (∀ r, u r ≤ clip (replyCeiling x y B hx hy r) (ambient r)) ↔
      (∀ r, u r ≤ ambient r) ∧ Preserves x y (Product (zero R) u) := by
  rw [greatest_ceiling x y B hx hy]
  exact ⟨fun h => ⟨fun r => ((clip_spec ..).1 (h r)).1, fun r => ((clip_spec ..).1 (h r)).2⟩,
    fun h r => (clip_spec ..).2 ⟨h.1 r, h.2 r⟩⟩

def GreatestNaturalBox (x y : Profile R) (u : Vector R) : Prop :=
  Preserves x y (Product (zero R) u) ∧
  ∀ w, Preserves x y (Product (zero R) w) → ∀ r, w r ≤ u r

/-- Without an ambient cap, a greatest natural-valued box exists exactly when
every coordinate has a genuine coefficient disagreement. Empty domains are allowed. -/
theorem greatest_natural_exists (x y : Profile R) (B : Nat)
    (hx : envelope x (zero R) = some B) (hy : envelope y (zero R) = some B) :
    (∃ u, GreatestNaturalBox x y u) ↔ ∀ r, x.reply r ≠ y.reply r := by
  constructor
  · rintro ⟨u, safe, greatest⟩ r eq
    let w := probe u r (u r + 1)
    have hw : Preserves x y (Product (zero R) w) := by
      rw [greatest_ceiling x y B hx hy]
      intro t
      by_cases h : t = r
      · subst t; simp [replyCeiling, ceiling, eq, Ceiling.allows]
      · simpa [w, probe, h] using (greatest_ceiling x y B hx hy u).1 safe t
    have impossible := greatest w hw r
    simp [w, probe] at impossible
    omega
  · intro all
    let u : Vector R := fun r => B - max ((x.reply r).getD 0) ((y.reply r).getD 0)
    refine ⟨u, (greatest_ceiling x y B hx hy u).2 ?_, ?_⟩
    · intro r; simp [replyCeiling, ceiling, all r, Ceiling.allows, u]
    · intro w safe r
      simpa [replyCeiling, ceiling, all r, Ceiling.allows, u] using (greatest_ceiling x y B hx hy w).1 safe r

end Minerva.Transition.LinkTariffLimits

/-- info: 'Minerva.Transition.LinkTariffLimits.hereditary_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffLimits.hereditary_frontier

/-- info: 'Minerva.Transition.LinkTariffLimits.room_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffLimits.room_at_iff

/-- info: 'Minerva.Transition.LinkTariffLimits.baseline_height' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffLimits.baseline_height

/-- info: 'Minerva.Transition.LinkTariffLimits.greatest_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffLimits.greatest_ceiling

/-- info: 'Minerva.Transition.LinkTariffLimits.clip_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffLimits.clip_spec

/-- info: 'Minerva.Transition.LinkTariffLimits.greatest_bounded_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffLimits.greatest_bounded_product

/-- info: 'Minerva.Transition.LinkTariffLimits.greatest_natural_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffLimits.greatest_natural_exists

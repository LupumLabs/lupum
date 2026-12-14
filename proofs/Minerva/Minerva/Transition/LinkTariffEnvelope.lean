import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

/-! An optional maximum has a lossless natural-number rank. The rank of a present
zero is one. All comparisons, including the terminal comparison, are global. -/
namespace Minerva.Transition.LinkTariffEnvelope
structure Profile (R : Type*) where
  terminal : Option Nat
  reply : R → Option Nat

def rank : Option Nat → Nat
  | none => 0
  | some n => n + 1

def unrank : Nat → Option Nat
  | 0 => none
  | n + 1 => some n

@[simp] theorem rank_unrank (n : Nat) : rank (unrank n) = n := by cases n <;> rfl
@[simp] theorem unrank_rank (x : Option Nat) : unrank (rank x) = x := by cases x <;> rfl

def term : Option Nat → Nat → Nat
  | none, _ => 0
  | some n, p => n + p + 1

theorem term_mono (a : Option Nat) {k l : Nat} (h : k ≤ l) : term a k ≤ term a l := by
  cases a <;> simp [term, h]

theorem term_inj (a b : Option Nat) (k : Nat) : term a k = term b k ↔ a = b := by
  cases a <;> cases b <;> simp [term]

variable {R : Type*} [Fintype R]
abbrev Vector (R : Type*) := R → Nat

def height (x : Profile R) (p : Vector R) : Nat :=
  max (rank x.terminal) (Finset.univ.sup (fun r => term (x.reply r) (p r)))

def envelope (x : Profile R) (p : Vector R) : Option Nat := unrank (height x p)

theorem envelope_eq_iff (x y : Profile R) (p : Vector R) :
    envelope x p = envelope y p ↔ height x p = height y p := by
  exact ⟨fun h => by simpa only [envelope, rank_unrank] using congrArg rank h,
    congrArg unrank⟩

theorem height_le_iff (x : Profile R) (p : Vector R) (b : Nat) :
    height x p ≤ b ↔ rank x.terminal ≤ b ∧ ∀ r, term (x.reply r) (p r) ≤ b := by
  simp [height, Finset.sup_le_iff]

theorem base_le (x : Profile R) (p : Vector R) : rank x.terminal ≤ height x p :=
  ((height_le_iff x p _).mp le_rfl).1

theorem term_le (x : Profile R) (p : Vector R) (r : R) : term (x.reply r) (p r) ≤ height x p :=
  ((height_le_iff x p _).mp le_rfl).2 r

theorem height_mono (x : Profile R) {p q : Vector R} (h : ∀ r, p r ≤ q r) :
    height x p ≤ height x q :=
  (height_le_iff ..).2 ⟨base_le .., fun r => (term_mono _ (h r)).trans (term_le ..)⟩

variable [DecidableEq R]

def probe (l : Vector R) (r : R) (k : Nat) : Vector R := fun t => if t = r then k else l t

theorem height_probe (x : Profile R) (l : Vector R) (r : R) {k : Nat} (hk : l r ≤ k) :
    height x (probe l r k) = max (height x l) (term (x.reply r) k) := by
  apply le_antisymm
  · apply (height_le_iff ..).2
    refine ⟨(base_le ..).trans (le_max_left ..), fun t => ?_⟩
    by_cases eq : t = r
    · subst t; simp [probe]
    · simpa [probe, eq] using (term_le x l t).trans (le_max_left (height x l) (term (x.reply r) k))
  · apply max_le
    · apply height_mono
      intro t
      by_cases eq : t = r
      · subst t; simpa [probe] using hk
      · simp [probe, eq]
    · simpa [probe] using term_le x (probe l r k) r

/-- With equal minima, unequal optional coefficients must both fit below the
global minimum-vector maximum if their isolated coordinate is to remain safe. -/
theorem probe_eq_iff (x y : Profile R) (l : Vector R) (r : R) {k : Nat}
    (hk : l r ≤ k) (hb : height x l = height y l) :
    height x (probe l r k) = height y (probe l r k) ↔
      (x.reply r ≠ y.reply r →
        term (x.reply r) k ≤ height x l ∧ term (y.reply r) k ≤ height x l) := by
  rw [height_probe x l r hk, height_probe y l r hk, ← hb]
  by_cases h : x.reply r = y.reply r
  · simp [h]
  · have hn := mt (term_inj (x.reply r) (y.reply r) k).1 h
    constructor
    · intro same _; omega
    · intro room
      obtain ⟨_, _⟩ := room h
      omega

omit [DecidableEq R] in
/-- Sufficient pointwise inequality, regardless of correlations in the language. -/
theorem height_eq_of_headroom (x y : Profile R) (l p : Vector R)
    (hl : ∀ r, l r ≤ p r) (hb : height x l = height y l)
    (room : ∀ r, x.reply r ≠ y.reply r →
      term (x.reply r) (p r) ≤ height x l ∧ term (y.reply r) (p r) ≤ height x l) :
    height x p = height y p := by
  have left := height_mono x hl
  have right := height_mono y hl
  apply le_antisymm
  · apply (height_le_iff ..).2
    refine ⟨(base_le x l).trans (hb ▸ right), fun r => ?_⟩
    by_cases h : x.reply r = y.reply r
    · rw [h]; exact term_le ..
    · exact ((room r h).1).trans (hb ▸ right)
  · apply (height_le_iff ..).2
    refine ⟨(base_le y l).trans (hb ▸ left), fun r => ?_⟩
    by_cases h : x.reply r = y.reply r
    · rw [← h]; exact term_le ..
    · exact ((room r h).2).trans left

/-- Agreement on replies attainable at either root suffices. Unreachable
coordinates can be assigned any price, even when their catalogue is correlated. -/
def Active (x y : Profile R) (r : R) : Prop := x.reply r ≠ none ∨ y.reply r ≠ none

def Realizes (x y : Profile R) (P : Vector R → Prop) (q : Vector R) : Prop :=
  ∃ p, P p ∧ ∀ r, Active x y r → p r = q r

def Preserves (x y : Profile R) (P : Vector R → Prop) : Prop :=
  ∀ p, P p → envelope x p = envelope y p

omit [DecidableEq R] in
theorem height_agrees (x : Profile R) (p q : Vector R)
    (h : ∀ r, x.reply r ≠ none → p r = q r) : height x p = height x q := by
  unfold height
  congr 2
  funext r
  by_cases ha : x.reply r = none
  · simp [ha, term]
  · rw [h r ha]

omit [DecidableEq R] in
theorem preserves_realized {x y : Profile R} {P : Vector R → Prop}
    (safe : Preserves x y P) {q : Vector R} (h : Realizes x y P q) :
    height x q = height y q := by
  obtain ⟨p, hp, eq⟩ := h
  rw [← height_agrees x p q (fun r hr => eq r (Or.inl hr)),
      ← height_agrees y p q (fun r hr => eq r (Or.inr hr))]
  exact (envelope_eq_iff ..).1 (safe p hp)

def Room (x y : Profile R) (l u : Vector R) : Prop :=
  ∀ r, x.reply r ≠ y.reply r →
    term (x.reply r) (u r) ≤ height x l ∧ term (y.reply r) (u r) ≤ height x l

/-- There is no product or downward closure assumption. Only an admitted vector
agreeing with the minimum on reachable replies, and one such vector for each
unequal coefficient at its upper price, are needed. The lower and upper bounds
likewise matter only on reachable replies. -/
theorem catalogue_frontier (x y : Profile R) (P : Vector R → Prop) (l u : Vector R)
    (bounds : ∀ p, P p → ∀ r, Active x y r → l r ≤ p r ∧ p r ≤ u r)
    (low : Realizes x y P l)
    (extreme : ∀ r, x.reply r ≠ y.reply r → Realizes x y P (probe l r (u r))) :
    Preserves x y P ↔ height x l = height y l ∧ Room x y l u := by
  have active : ∀ r, x.reply r ≠ y.reply r → Active x y r := by
    intro r h
    by_cases hx : x.reply r = none
    · exact Or.inr (fun hy => h (hx.trans hy.symm))
    · exact Or.inl hx
  constructor
  · intro safe
    have hb := preserves_realized safe low
    refine ⟨hb, fun r hr => ?_⟩
    obtain ⟨p, hp, agree⟩ := low
    have hlu := (bounds p hp r (active r hr)).2
    rw [agree r (active r hr)] at hlu
    exact (probe_eq_iff x y l r hlu hb).1 (preserves_realized safe (extreme r hr)) hr
  · rintro ⟨hb, room⟩ p hp
    let q : Vector R := fun r => max (l r) (p r)
    have eq : ∀ r, Active x y r → q r = p r := fun r hr => max_eq_right (bounds p hp r hr).1
    rw [envelope_eq_iff, ← height_agrees x q p (fun r hr => eq r (Or.inl hr)),
      ← height_agrees y q p (fun r hr => eq r (Or.inr hr))]
    apply height_eq_of_headroom x y l q (fun _ => le_max_left ..) hb
    intro r hr
    rw [eq r (active r hr)]
    have hu := (bounds p hp r (active r hr)).2
    exact ⟨(term_mono _ hu).trans (room r hr).1, (term_mono _ hu).trans (room r hr).2⟩

def Product (l u : Vector R) (p : Vector R) : Prop := ∀ r, l r ≤ p r ∧ p r ≤ u r

theorem product_frontier (x y : Profile R) (l u : Vector R) (hlu : ∀ r, l r ≤ u r) :
    Preserves x y (Product l u) ↔ height x l = height y l ∧ Room x y l u := by
  apply catalogue_frontier
  · exact fun p hp r _ => hp r
  · exact ⟨l, fun r => ⟨le_rfl, hlu r⟩, fun _ _ => rfl⟩
  · intro r _
    refine ⟨_, ?_, fun _ _ => rfl⟩
    intro t
    by_cases h : t = r
    · subst t; simp [probe, hlu]
    · simp [probe, h, hlu]

theorem product_extremes (x y : Profile R) (l u : Vector R) (hlu : ∀ r, l r ≤ u r) :
    Preserves x y (Product l u) ↔
      envelope x l = envelope y l ∧
      ∀ r, envelope x (probe l r (u r)) = envelope y (probe l r (u r)) := by
  rw [product_frontier x y l u hlu, envelope_eq_iff]
  constructor
  · rintro ⟨hb, room⟩
    exact ⟨hb, fun r => (envelope_eq_iff ..).2 ((probe_eq_iff x y l r (hlu r) hb).2 (room r))⟩
  · rintro ⟨hb, he⟩
    exact ⟨hb, fun r => (probe_eq_iff x y l r (hlu r) hb).1 ((envelope_eq_iff ..).1 (he r))⟩
/-- The executable minimum-plus-spikes test needs at most one
additional comparison per unequal reply, even for a correlated catalogue. -/
theorem catalogue_extremes (x y : Profile R) (P : Vector R → Prop) (l u : Vector R)
    (bounds : ∀ p, P p → ∀ r, Active x y r → l r ≤ p r ∧ p r ≤ u r)
    (low : Realizes x y P l)
    (extreme : ∀ r, x.reply r ≠ y.reply r → Realizes x y P (probe l r (u r))) :
    Preserves x y P ↔ envelope x l = envelope y l ∧
      ∀ r, x.reply r ≠ y.reply r →
        envelope x (probe l r (u r)) = envelope y (probe l r (u r)) := by
  constructor
  · intro safe
    exact ⟨(envelope_eq_iff ..).2 (preserves_realized safe low),
      fun r hr => (envelope_eq_iff ..).2 (preserves_realized safe (extreme r hr))⟩
  · rintro ⟨base, probes⟩
    have hb := (envelope_eq_iff ..).1 base
    refine (catalogue_frontier x y P l u bounds low extreme).2 ⟨hb, fun r hr => ?_⟩
    obtain ⟨p, hp, agree⟩ := low
    have act : Active x y r := by
      by_cases h : x.reply r = none
      · exact Or.inr (fun hh => hr (h.trans hh.symm))
      · exact Or.inl h
    have hlu := (bounds p hp r act).2
    rw [agree r act] at hlu
    exact (probe_eq_iff x y l r hlu hb).1 ((envelope_eq_iff ..).1 (probes r hr)) hr

/-- Each public reply can offer any set of choices, including gaps.
Only membership of the two extrema and the interval bounds are needed. -/
theorem independent_choices (x y : Profile R) (choices : R → Nat → Prop) (l u : Vector R)
    (low : ∀ r, choices r (l r)) (high : ∀ r, choices r (u r))
    (bounds : ∀ r k, choices r k → l r ≤ k ∧ k ≤ u r) :
    Preserves x y (fun p => ∀ r, choices r (p r)) ↔ envelope x l = envelope y l ∧
      ∀ r, x.reply r ≠ y.reply r →
        envelope x (probe l r (u r)) = envelope y (probe l r (u r)) := by
  apply catalogue_extremes
  · exact fun p hp r _ => bounds r (p r) (hp r)
  · exact ⟨l, low, fun _ _ => rfl⟩
  · intro r _
    refine ⟨_, ?_, fun _ _ => rfl⟩
    intro t
    by_cases ht : t = r
    · subst t; simpa [probe] using high r
    · simpa [probe, ht] using low t

omit [DecidableEq R] in
/-- Exact domain equality is only required after projecting to reachable replies.
Admitting every catalogue vector amounts to a witness in the actual client image. -/
theorem client_image_iff {C : Type*} (x y : Profile R) (admit : C → Prop)
    (tariff : C → Vector R) (P : Vector R → Prop)
    (sound : ∀ c, admit c → Realizes x y P (tariff c))
    (complete : ∀ p, P p → ∃ c, admit c ∧ ∀ r, Active x y r → tariff c r = p r) :
    (∀ c, admit c → envelope x (tariff c) = envelope y (tariff c)) ↔ Preserves x y P := by
  constructor
  · intro checked p hp
    obtain ⟨c, hc, agree⟩ := complete p hp
    apply (envelope_eq_iff ..).2
    rw [← height_agrees x _ _ (fun r hr => agree r (Or.inl hr)),
        ← height_agrees y _ _ (fun r hr => agree r (Or.inr hr))]
    exact (envelope_eq_iff ..).1 (checked c hc)
  · exact fun safe c hc => (envelope_eq_iff ..).2 (preserves_realized safe (sound c hc))

/-- Compare the two baselines and check headroom once per unequal coefficient. -/
def extremeCheck (x y : Profile R) (l u : Vector R) : Bool :=
  let baseline := height x l
  baseline == height y l && decide (∀ r, x.reply r ≠ y.reply r →
    term (x.reply r) (u r) ≤ baseline ∧ term (y.reply r) (u r) ≤ baseline)

theorem extremeCheck_iff (x y : Profile R) (P : Vector R → Prop) (l u : Vector R)
    (bounds : ∀ p, P p → ∀ r, Active x y r → l r ≤ p r ∧ p r ≤ u r)
    (low : Realizes x y P l)
    (extreme : ∀ r, x.reply r ≠ y.reply r → Realizes x y P (probe l r (u r))) :
    extremeCheck x y l u = true ↔ Preserves x y P := by
  simpa only [extremeCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Room]
    using (catalogue_frontier x y P l u bounds low extreme).symm


end Minerva.Transition.LinkTariffEnvelope

/-- info: 'Minerva.Transition.LinkTariffEnvelope.rank_unrank' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.rank_unrank

/-- info: 'Minerva.Transition.LinkTariffEnvelope.unrank_rank' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.unrank_rank

/-- info: 'Minerva.Transition.LinkTariffEnvelope.term_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.term_mono

/-- info: 'Minerva.Transition.LinkTariffEnvelope.term_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.term_inj

/-- info: 'Minerva.Transition.LinkTariffEnvelope.envelope_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.envelope_eq_iff

/-- info: 'Minerva.Transition.LinkTariffEnvelope.height_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.height_le_iff

/-- info: 'Minerva.Transition.LinkTariffEnvelope.base_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.base_le

/-- info: 'Minerva.Transition.LinkTariffEnvelope.term_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.term_le

/-- info: 'Minerva.Transition.LinkTariffEnvelope.height_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.height_mono

/-- info: 'Minerva.Transition.LinkTariffEnvelope.height_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.height_probe

/-- info: 'Minerva.Transition.LinkTariffEnvelope.probe_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.probe_eq_iff

/-- info: 'Minerva.Transition.LinkTariffEnvelope.height_eq_of_headroom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.height_eq_of_headroom

/-- info: 'Minerva.Transition.LinkTariffEnvelope.height_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.height_agrees

/-- info: 'Minerva.Transition.LinkTariffEnvelope.preserves_realized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.preserves_realized

/-- info: 'Minerva.Transition.LinkTariffEnvelope.catalogue_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.catalogue_frontier

/-- info: 'Minerva.Transition.LinkTariffEnvelope.product_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.product_frontier

/-- info: 'Minerva.Transition.LinkTariffEnvelope.product_extremes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.product_extremes

/-- info: 'Minerva.Transition.LinkTariffEnvelope.catalogue_extremes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.catalogue_extremes

/-- info: 'Minerva.Transition.LinkTariffEnvelope.independent_choices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.independent_choices

/-- info: 'Minerva.Transition.LinkTariffEnvelope.client_image_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.client_image_iff

/-- info: 'Minerva.Transition.LinkTariffEnvelope.extremeCheck_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffEnvelope.extremeCheck_iff

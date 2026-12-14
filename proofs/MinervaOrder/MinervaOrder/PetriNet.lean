import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Weighted P/T firing

Enabling is ordinary token availability. Bounds constrain reachable markings;
they do not reject enabled firings. Transition identities are the alphabet.
-/

namespace MinervaOrder.PetriNet

universe u v

/-- Arc weights and the fixed initial marking. -/
structure Net (P : Type u) (A : Type v) where
  pre : P → A → ℕ
  post : P → A → ℕ
  initial : P → ℕ

variable {P : Type u} {A : Type v}

def Enabled (N : Net P A) (m : P → ℕ) (a : A) : Prop :=
  ∀ p, N.pre p a ≤ m p

/-- The proof prevents truncated subtraction from defining a disabled firing. -/
def fire (N : Net P A) (m : P → ℕ) (a : A) (_h : Enabled N m a) : P → ℕ :=
  fun p => m p - N.pre p a + N.post p a

inductive Runs (N : Net P A) : (P → ℕ) → List A → (P → ℕ) → Prop
  | nil (m) : Runs N m [] m
  | cons {m w m'} (a) (h : Enabled N m a)
      (tail : Runs N (fire N m a h) w m') : Runs N m (a :: w) m'

def Legal (N : Net P A) (w : List A) : Prop :=
  ∃ m, Runs N N.initial w m

def Reachable (N : Net P A) (m : P → ℕ) : Prop :=
  ∃ w, Runs N N.initial w m

def Bounded (N : Net P A) (b : ℕ) : Prop :=
  ∀ m, Reachable N m → ∀ p, m p ≤ b

def Safe (N : Net P A) : Prop := Bounded N 1

def Ordinary (N : Net P A) : Prop :=
  ∀ p a, N.pre p a ≤ 1 ∧ N.post p a ≤ 1

def effect (N : Net P A) (p : P) (a : A) : ℤ :=
  (N.post p a : ℤ) - N.pre p a

theorem fire_eq_add_effect (N : Net P A) (m : P → ℕ) (a : A)
    (h : Enabled N m a) (p : P) :
    (fire N m a h p : ℤ) = (m p : ℤ) + effect N p a := by
  have hp := h p
  simp only [fire, effect]
  omega

/-- Every legal execution has the affine marking dictated by its transition counts. -/
theorem Runs.marking {N : Net P A} {m m' : P → ℕ} {w : List A}
    (h : Runs N m w m') (p : P) :
    (m' p : ℤ) = (m p : ℤ) + (w.map (effect N p)).sum := by
  induction h with
  | nil => simp
  | cons a enabled tail ih =>
    rw [ih, fire_eq_add_effect]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem legal_singleton_iff (N : Net P A) (a : A) :
    Legal N [a] ↔ Enabled N N.initial a := by
  constructor
  · rintro ⟨m, h⟩
    cases h with
    | cons _ ha _ => exact ha
  · intro h
    exact ⟨_, .cons a h (.nil _)⟩

theorem Runs.append {N : Net P A} {m m' m'' : P → ℕ} {u v : List A}
    (h : Runs N m u m') (h' : Runs N m' v m'') : Runs N m (u ++ v) m'' := by
  induction h with
  | nil => exact h'
  | cons a ha tail ih => exact .cons a ha (ih h')

/-- info: 'MinervaOrder.PetriNet.fire_eq_add_effect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.fire_eq_add_effect
/-- info: 'MinervaOrder.PetriNet.Runs.marking' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Runs.marking
/-- info: 'MinervaOrder.PetriNet.legal_singleton_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.legal_singleton_iff
/-- info: 'MinervaOrder.PetriNet.Runs.append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Runs.append

end MinervaOrder.PetriNet

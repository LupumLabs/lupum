import Mathlib.Data.Nat.Find
import Mathlib.Order.Basic

/-!
# Bounded checkpoint refusal

Paths count strict advances. A refusal quantifies over every recutting up to
the budget. Only the endpoints of the shortened block control inheritance.
-/

namespace Lupum.Order.Checkpoint

variable {α : Type} [LinearOrder α]

inductive Path (G : α → α → Prop) : α → α → ℕ → Prop where
  | nil (x : α) : Path G x x 0
  | cons {x y z : α} {k : ℕ} (lt : x < y) (edge : G x y) (tail : Path G y z k) :
      Path G x z (k + 1)

variable {G H : α → α → Prop} {x y z s t i j u v : α} {k l b : ℕ}

theorem Path.le (p : Path G x y k) : x ≤ y := by
  induction p with
  | nil => exact le_rfl
  | cons lt _ _ ih => exact lt.le.trans ih

theorem Path.append (p : Path G x y k) (q : Path G y z l) : Path G x z (k + l) := by
  induction p with
  | nil => simpa using q
  | cons lt edge _ ih =>
    rw [Nat.succ_add]
    exact .cons lt edge (ih q)

theorem Path.mono (p : Path G x y k) (sub : ∀ i j, i < j → G i j → H i j) :
    Path H x y k := by
  induction p with
  | nil => exact .nil _
  | cons lt edge _ ih => exact .cons lt (sub _ _ lt edge) ih

def Refuses (G : α → α → Prop) (x y : α) (b : ℕ) : Prop :=
  ∀ k, k ≤ b → ¬ Path G x y k

/-- A rejection at (s,t) vetoes (i,j). Unchanged endpoints may be exceptional. -/
def Covers (ordinary : α → Prop) (s t i j : α) : Prop :=
  (i = s ∨ i < s ∧ ordinary s) ∧ (j = t ∨ t < j ∧ ordinary t)

def Legal (ordinary : α → Prop) (G : α → α → Prop) : Prop :=
  ∀ ⦃s t i j⦄, s < t → Covers ordinary s t i j → G i j → G s t

variable {ordinary : α → Prop}

theorem Covers.refl (ordinary : α → Prop) (s t : α) : Covers ordinary s t s t :=
  ⟨.inl rfl, .inl rfl⟩

theorem Covers.trans (a : Covers ordinary s t i j) (b : Covers ordinary i j u v) :
    Covers ordinary s t u v := by
  constructor
  · rcases a.1 with rfl | ⟨lt,ord⟩
    · exact b.1
    exact .inr ⟨(b.1.elim le_of_eq fun h => h.1.le).trans_lt lt, ord⟩
  · rcases a.2 with rfl | ⟨lt,ord⟩
    · exact b.2
    exact .inr ⟨lt.trans_le (b.2.elim ge_of_eq fun h => h.1.le), ord⟩

/-- A local check on the accepted edges, without any monotonicity in checkpoint order. -/
def Compatible (G : α → α → Prop) (d : α → ℕ) : Prop :=
  ∀ ⦃i j⦄, i < j → G i j → d j ≤ d i + 1

theorem Path.bound {d : α → ℕ} (p : Path G x y k) (h : Compatible G d) :
    d y ≤ d x + k := by
  induction p with
  | nil => exact le_rfl
  | cons lt edge _ ih =>
    have := h lt edge
    omega

open scoped Classical in
/-- Unreachable vertices and distances beyond the budget share the sentinel. -/
noncomputable def distance (G : α → α → Prop) (x : α) (b : ℕ) (y : α) : ℕ :=
  Nat.find (show ∃ k, k = b + 1 ∨ Path G x y k from ⟨_, .inl rfl⟩)

theorem distance_spec (G : α → α → Prop) (x : α) (b : ℕ) (y : α) :
    distance G x b y = b + 1 ∨ Path G x y (distance G x b y) := by
  classical
  exact Nat.find_spec (p := fun k => k = b + 1 ∨ Path G x y k) ⟨_, .inl rfl⟩

theorem distance_le (h : k = b + 1 ∨ Path G x y k) : distance G x b y ≤ k := by
  classical
  exact Nat.find_min' (p := fun k => k = b + 1 ∨ Path G x y k) ⟨_, .inl rfl⟩ h

theorem distance_compatible (G : α → α → Prop) (x : α) (b : ℕ) :
    Compatible G (distance G x b) := by
  intro i j lt edge
  rcases distance_spec G x b i with eq | p
  · rw [eq]
    exact Nat.le_succ_of_le (distance_le (.inl rfl))
  · exact distance_le (.inr (p.append (.cons lt edge (.nil _))))

theorem refuses_iff_distance : Refuses G x y b ↔ distance G x b y = b + 1 := by
  constructor
  · intro h
    rcases distance_spec G x b y with eq | p
    · exact eq
    have cap : distance G x b y ≤ b + 1 := distance_le (.inl rfl)
    have outside : ¬ distance G x b y ≤ b := fun le => h _ le p
    omega
  · intro eq k le p
    have := distance_le (b := b) (.inr p)
    omega

theorem refuses_iff_potential :
    Refuses G x y b ↔ ∃ d, d x = 0 ∧ d y = b + 1 ∧ Compatible G d := by
  constructor
  · exact fun h => ⟨distance G x b, Nat.eq_zero_of_le_zero (distance_le (.inr (.nil x))),
      refuses_iff_distance.mp h, distance_compatible ..⟩
  · rintro ⟨d,start,finish,h⟩ k le p
    have := p.bound h
    omega

/-- Largest legal graph respecting the supplied potential. A low-gain edge
can still be forbidden by a shortening across exceptional checkpoints. -/
def saturation (ordinary : α → Prop) (d : α → ℕ) (i j : α) : Prop :=
  ∀ ⦃s t⦄, s < t → Covers ordinary s t i j → d t ≤ d s + 1

theorem saturation_legal (ordinary : α → Prop) (d : α → ℕ) :
    Legal ordinary (saturation ordinary d) := by
  intro s t i j _ outer allowed u v lt inner
  exact allowed lt (inner.trans outer)

theorem saturation_compatible (ordinary : α → Prop) (d : α → ℕ) :
    Compatible (saturation ordinary d) d :=
  fun _ _ lt allowed => allowed lt (.refl ..)

theorem saturation_greatest {d : α → ℕ} (legal : Legal ordinary G) (h : Compatible G d)
    (edge : G i j) : saturation ordinary d i j :=
  fun _ _ lt cover => h lt (legal lt cover edge)

/-- Completing a legal graph preserves every capped prefix distance. -/
theorem distance_saturation (legal : Legal ordinary G) (x : α) (b : ℕ) :
    distance (saturation ordinary (distance G x b)) x b = distance G x b := by
  let d := distance G x b
  let H := saturation ordinary d
  have start : d x = 0 := Nat.eq_zero_of_le_zero (distance_le (.inr (.nil x)))
  funext y
  change distance H x b y = d y
  apply le_antisymm
  · rcases distance_spec G x b y with eq | p
    · exact distance_le (.inl eq)
    · exact distance_le (.inr (p.mono fun _ _ _ => saturation_greatest legal
        (distance_compatible G x b)))
  · rcases distance_spec H x b y with eq | p
    · exact distance_le (.inl eq)
    · simpa only [start, Nat.zero_add] using p.bound (saturation_compatible ordinary d)

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.Path' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Path

/-- info: 'Lupum.Order.Checkpoint.Path.le' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Path.le

/-- info: 'Lupum.Order.Checkpoint.Path.append' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Path.append

/-- info: 'Lupum.Order.Checkpoint.Path.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Path.mono

/-- info: 'Lupum.Order.Checkpoint.Refuses' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Refuses

/-- info: 'Lupum.Order.Checkpoint.Covers' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Covers

/-- info: 'Lupum.Order.Checkpoint.Legal' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Legal

/-- info: 'Lupum.Order.Checkpoint.Covers.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Covers.refl

/-- info: 'Lupum.Order.Checkpoint.Covers.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Covers.trans

/-- info: 'Lupum.Order.Checkpoint.Compatible' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Compatible

/-- info: 'Lupum.Order.Checkpoint.Path.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Path.bound

/-- info: 'Lupum.Order.Checkpoint.distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.distance

/-- info: 'Lupum.Order.Checkpoint.distance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.distance_spec

/-- info: 'Lupum.Order.Checkpoint.distance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.distance_le

/-- info: 'Lupum.Order.Checkpoint.distance_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.distance_compatible

/-- info: 'Lupum.Order.Checkpoint.refuses_iff_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.refuses_iff_distance

/-- info: 'Lupum.Order.Checkpoint.refuses_iff_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.refuses_iff_potential

/-- info: 'Lupum.Order.Checkpoint.saturation' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.saturation

/-- info: 'Lupum.Order.Checkpoint.saturation_legal' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.saturation_legal

/-- info: 'Lupum.Order.Checkpoint.saturation_compatible' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.saturation_compatible

/-- info: 'Lupum.Order.Checkpoint.saturation_greatest' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.saturation_greatest

/-- info: 'Lupum.Order.Checkpoint.distance_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.distance_saturation

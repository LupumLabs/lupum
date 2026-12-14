import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false

/-! A single layout contains *all* recoverable positions. Its occupied-position
graph is a partial bijection exactly when the finite equality codes agree. -/

namespace Minerva.Transition.BoundedNameTransport

universe u v
variable {A : Type u} {B : Type v} {n m : Nat}

abbrev Layout (n : Nat) (A : Type u) := Fin n → Option A

/-- Two Boolean tables record vacancy and equality, including across holders. -/
abbrev Code (n : Nat) := (Fin n → Bool) × (Fin n → Fin n → Bool)

def code [DecidableEq A] (x : Layout n A) : Code n :=
  (fun i => decide (x i = none), fun i j => decide (x i = x j))

theorem code_finite (n : Nat) : Finite (Code n) := inferInstance

def Retained (x : Layout n A) (a : A) : Prop := ∃ i, x i = some a

/-- One more available name than retained positions suffices for one binder. -/
theorem exists_fresh_of_width_lt_card [Fintype A] (x : Layout n A)
    (enough : n < Fintype.card A) : ∃ a, ¬ Retained x a := by
  classical
  by_contra exhausted
  have holds (a : A) : Retained x a :=
    Classical.byContradiction (fun fresh => exhausted ⟨a, fresh⟩)
  let position (a : A) : Fin n := (holds a).choose
  have atSlot (a : A) : x (position a) = some a := (holds a).choose_spec
  have injective : Function.Injective position :=
    fun _ _ same => Option.some.inj ((atSlot _).symm.trans ((congrArg x same).trans (atSlot _)))
  exact (Nat.not_le_of_lt enough) (by simpa using Fintype.card_le_of_injective position injective)

/-- The graph pairs only atoms occurring together at an actual position. -/
def Graph (x : Layout n A) (y : Layout n B) (a : A) (b : B) : Prop :=
  ∃ i, x i = some a ∧ y i = some b

/-- Both projections of the graph are single valued. Vacancy is matched at
every position, making the domain and range exactly the respective supports. -/
structure Transport (x : Layout n A) (y : Layout n B) : Prop where
  vacant : ∀ i, x i = none ↔ y i = none
  functional : ∀ {a b c}, Graph x y a b → Graph x y a c → b = c
  injective : ∀ {a b c}, Graph x y a c → Graph x y b c → a = b

variable {x : Layout n A} {y : Layout n B}

theorem Transport.domain (h : Transport x y) (a : A) :
    (∃ b, Graph x y a b) ↔ Retained x a := by
  constructor
  · rintro ⟨_, i, hx, _⟩
    exact ⟨i, hx⟩
  · rintro ⟨i, hx⟩
    cases hy : y i with
    | none => exact absurd ((h.vacant i).2 hy) (by simp [hx])
    | some b => exact ⟨b, i, hx, hy⟩

theorem Transport.symm (h : Transport x y) : Transport y x where
  vacant i := (h.vacant i).symm
  functional := fun ⟨i, hi, hj⟩ ⟨k, hk, hl⟩ => h.injective ⟨i, hj, hi⟩ ⟨k, hl, hk⟩
  injective := fun ⟨i, hi, hj⟩ ⟨k, hk, hl⟩ => h.functional ⟨i, hj, hi⟩ ⟨k, hl, hk⟩

theorem Transport.range (h : Transport x y) (b : B) :
    (∃ a, Graph x y a b) ↔ Retained y b := by
  rw [← h.symm.domain]
  constructor <;> rintro ⟨a, i, h₁, h₂⟩ <;> exact ⟨a, i, h₂, h₁⟩

/-- The functional graph fixes the image of the name at every occurrence. -/
theorem Transport.at_slot (h : Transport x y) {a : A} {b : B} (pair : Graph x y a b)
    (i : Fin n) (ha : x i = some a) : y i = some b := by
  cases hb : y i with
  | none => exact absurd ((h.vacant i).2 hb) (by simp [ha])
  | some c => exact congrArg some (h.functional ⟨i, ha, hb⟩ pair)

abbrev Support (x : Layout n A) := {a // Retained x a}

private noncomputable def imageName (h : Transport x y) (a : Support x) : Support y :=
  let pair := (h.domain a).2 a.property
  ⟨pair.choose, (h.range _).1 ⟨a, pair.choose_spec⟩⟩

private theorem image_pair (h : Transport x y) (a : Support x) :
    Graph x y a.val (imageName h a).val := ((h.domain a).2 a.property).choose_spec

private theorem flip_pair {a : A} {b : B} : Graph y x b a → Graph x y a b :=
  fun ⟨i, hy, hx⟩ => ⟨i, hx, hy⟩

/-- This equivalence has no action on names outside the two retained supports. -/
noncomputable def Transport.equiv (h : Transport x y) : Support x ≃ Support y where
  toFun := imageName h
  invFun := imageName h.symm
  left_inv a := Subtype.ext (h.injective (flip_pair (image_pair h.symm _)) (image_pair h a))
  right_inv b := Subtype.ext (h.functional (image_pair h _) (flip_pair (image_pair h.symm b)))

theorem Transport.equiv_graph (h : Transport x y) (a : Support x) (b : Support y) :
    h.equiv a = b ↔ Graph x y a.val b.val := by
  have pair : Graph x y a.val (h.equiv a).val := ((h.domain a).2 a.property).choose_spec
  exact ⟨fun eq => eq ▸ pair, fun other => Subtype.ext (h.functional pair other)⟩

private theorem equal_slots (h : Transport x y) (i j : Fin n) (hx : x i = x j) :
    y i = y j := by
  cases hi : x i with
  | none => exact ((h.vacant i).1 hi).trans ((h.vacant j).1 (hx ▸ hi)).symm
  | some a =>
    have hj : x j = some a := hx ▸ hi
    cases h₁ : y i with
    | none => exact absurd ((h.vacant i).2 h₁) (by simp [hi])
    | some b =>
      cases h₂ : y j with
      | none => exact absurd ((h.vacant j).2 h₂) (by simp [hj])
      | some c => exact congrArg some (h.functional ⟨i, hi, h₁⟩ ⟨j, hj, h₂⟩)

theorem code_eq_iff_transport [DecidableEq A] [DecidableEq B] :
    code x = code y ↔ Transport x y := by
  constructor
  · intro eq
    have vacant (i : Fin n) : x i = none ↔ y i = none := by
      simpa [code] using congrArg (fun z : Code n => z.1 i) eq
    have same (i j : Fin n) : x i = x j ↔ y i = y j := by
      simpa [code] using congrArg (fun z : Code n => z.2 i j) eq
    refine ⟨vacant, ?_, ?_⟩
    · rintro a b c ⟨i, hi, bi⟩ ⟨j, hj, cj⟩
      exact Option.some.inj (bi.symm.trans (((same i j).1 (hi.trans hj.symm)).trans cj))
    · rintro a b c ⟨i, ai, hi⟩ ⟨j, bj, hj⟩
      exact Option.some.inj (ai.symm.trans (((same i j).2 (hi.trans hj.symm)).trans bj))
  · intro h
    exact Prod.ext (funext fun i => decide_eq_decide.mpr (h.vacant i))
      (funext fun i => funext fun j => decide_eq_decide.mpr ⟨equal_slots h i j, equal_slots h.symm i j⟩)

/-- Add a binder before its writeback, even if writeback will discard it. -/
def bind (a : A) (x : Layout n A) : Layout (n+1) A := Fin.cons (some a) x

theorem graph_bind {a c : A} {b d : B} :
    Graph (bind a x) (bind b y) c d ↔ (c = a ∧ d = b) ∨ Graph x y c d := by
  constructor
  · rintro ⟨i, hx, hy⟩
    cases i using Fin.cases with
    | zero => exact Or.inl ⟨(Option.some.inj hx).symm, (Option.some.inj hy).symm⟩
    | succ j => exact Or.inr ⟨j, hx, hy⟩
  · rintro (⟨rfl, rfl⟩ | ⟨j, hx, hy⟩)
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨j.succ, hx, hy⟩

theorem Transport.bind (h : Transport x y) {a : A} {b : B}
    (ha : ¬ Retained x a) (hb : ¬ Retained y b) :
    Transport (bind a x) (bind b y) where
  vacant := Fin.cases (by simp [BoundedNameTransport.bind]) h.vacant
  functional := by
    intro p q r hq hr
    rcases graph_bind.1 hq with ⟨rfl, rfl⟩ | old
    · rcases graph_bind.1 hr with ⟨_, rfl⟩ | old'
      · rfl
      · exact absurd ((h.domain _).1 ⟨_, old'⟩) ha
    · rcases graph_bind.1 hr with ⟨rfl, rfl⟩ | old'
      · exact absurd ((h.domain _).1 ⟨_, old⟩) ha
      · exact h.functional old old'
  injective := by
    intro p q r hp hq
    rcases graph_bind.1 hp with ⟨rfl, rfl⟩ | old
    · rcases graph_bind.1 hq with ⟨rfl, _⟩ | old'
      · rfl
      · exact absurd ((h.range _).1 ⟨_, old'⟩) hb
    · rcases graph_bind.1 hq with ⟨rfl, rfl⟩ | old'
      · exact absurd ((h.range _).1 ⟨_, old⟩) hb
      · exact h.injective old old'

/-- Each target slot is cleared or copied from a source slot. This permits
simultaneous overwrite, aliasing, release and changes of width. -/
def write (slots : Fin m → Option (Fin n)) (x : Layout n A) : Layout m A :=
  fun j => (slots j).bind x

theorem graph_write {slots : Fin m → Option (Fin n)} {a : A} {b : B} :
    Graph (write slots x) (write slots y) a b ↔
    ∃ j i, slots j = some i ∧ x i = some a ∧ y i = some b := by
  constructor
  · rintro ⟨j, hx, hy⟩
    cases hs : slots j with
    | none => simp [write, hs] at hx
    | some i => exact ⟨j, i, hs, by simpa [write, hs] using hx, by simpa [write, hs] using hy⟩
  · rintro ⟨j, i, hs, hx, hy⟩
    exact ⟨j, by simpa [write, hs] using hx, by simpa [write, hs] using hy⟩

private theorem old_graph {slots : Fin m → Option (Fin n)} {a : A} {b : B}
    (h : Graph (write slots x) (write slots y) a b) : Graph x y a b := by
  obtain ⟨_, i, _, hx, hy⟩ := graph_write.1 h
  exact ⟨i, hx, hy⟩

theorem Transport.write (h : Transport x y) (slots : Fin m → Option (Fin n)) :
    Transport (write slots x) (write slots y) where
  vacant j := by cases hs : slots j <;> simp [BoundedNameTransport.write, hs, h.vacant]
  functional := fun h₁ h₂ => h.functional (old_graph h₁) (old_graph h₂)
  injective := fun h₁ h₂ => h.injective (old_graph h₁) (old_graph h₂)

/-- The post-write graph is literally the old graph restricted to names still
recoverable after writeback. No independent recanonicalization is involved. -/
theorem Transport.graph_write_iff (h : Transport x y) (slots : Fin m → Option (Fin n))
    {a : A} {b : B} : Graph (BoundedNameTransport.write slots x) (BoundedNameTransport.write slots y) a b ↔
      Graph x y a b ∧ Retained (BoundedNameTransport.write slots x) a := by
  constructor
  · intro pair
    exact ⟨old_graph pair, ((h.write slots).domain _).1 ⟨_, pair⟩⟩
  · rintro ⟨pair, j, hj⟩
    cases hs : slots j with
    | none => simp [BoundedNameTransport.write, hs] at hj
    | some i =>
      have hi : x i = some a := by simpa [BoundedNameTransport.write, hs] using hj
      exact graph_write.2 ⟨j, i, hs, hi, h.at_slot pair i hi⟩

/-- Both singleton banks have identical codes when considered separately. Their
joint layouts distinguish aliasing from two different names. -/
theorem independent_banks_fail :
    let x : Layout 2 Nat := fun _ => some 0
    let y : Layout 2 Nat := fun i => some i.val
    (∀ i, code (n := 1) (fun _ => x i) = code (fun _ => y i)) ∧ code x ≠ code y := by
  dsimp only
  constructor
  · intro i
    apply Prod.ext
    · funext j
      simp [code]
    · funext j k
      simp [code]
  · intro eq
    have clash := congrArg (fun z : Code 2 => z.2 0 1) eq
    contradiction

/-- Index zero is the live right, index one a provider receipt. Reusing its
stale identity at the binder makes the post-issuance equality test disagree. -/
theorem live_only_fresh_fails :
    (0 : Nat) ≠ 1 ∧
    ¬ Transport (bind 1 ((fun i => some i.val) : Layout 2 Nat))
                (bind 2 ((fun i => some i.val) : Layout 2 Nat)) := by
  refine ⟨by decide, fun h => ?_⟩
  have clash := h.functional (a := 1) (b := 2) (c := 1) ⟨0, rfl, rfl⟩ ⟨2, rfl, rfl⟩
  contradiction

end Minerva.Transition.BoundedNameTransport

/-- info: 'Minerva.Transition.BoundedNameTransport.code_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.code_finite

/-- info: 'Minerva.Transition.BoundedNameTransport.exists_fresh_of_width_lt_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.exists_fresh_of_width_lt_card

/-- info: 'Minerva.Transition.BoundedNameTransport.Transport.domain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.Transport.domain

/-- info: 'Minerva.Transition.BoundedNameTransport.Transport.symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.Transport.symm

/-- info: 'Minerva.Transition.BoundedNameTransport.Transport.range' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.Transport.range

/-- info: 'Minerva.Transition.BoundedNameTransport.Transport.at_slot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.Transport.at_slot

/-- info: 'Minerva.Transition.BoundedNameTransport.Transport.equiv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.Transport.equiv

/-- info: 'Minerva.Transition.BoundedNameTransport.Transport.equiv_graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.Transport.equiv_graph

/-- info: 'Minerva.Transition.BoundedNameTransport.code_eq_iff_transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.code_eq_iff_transport

/-- info: 'Minerva.Transition.BoundedNameTransport.graph_bind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.graph_bind

/-- info: 'Minerva.Transition.BoundedNameTransport.Transport.bind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.Transport.bind

/-- info: 'Minerva.Transition.BoundedNameTransport.graph_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.graph_write

/-- info: 'Minerva.Transition.BoundedNameTransport.Transport.write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.Transport.write

/-- info: 'Minerva.Transition.BoundedNameTransport.Transport.graph_write_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.Transport.graph_write_iff

/-- info: 'Minerva.Transition.BoundedNameTransport.independent_banks_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.independent_banks_fail

/-- info: 'Minerva.Transition.BoundedNameTransport.live_only_fresh_fails' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.BoundedNameTransport.live_only_fresh_fails

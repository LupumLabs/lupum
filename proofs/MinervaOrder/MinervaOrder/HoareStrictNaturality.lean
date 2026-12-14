import MinervaOrder.HoareExtension

namespace MinervaOrder.Hoare

/-- Strict output naturality is stronger than the local union's lax law. -/
def StrictNatural {A : Type u} [Preorder A] (B : Family.{u, v} A)
    [∀ S, DecidableEq (B.fiber S)] (s : ∀ S, Finset (B.fiber S)) : Prop :=
  ∀ S T (h : le S T), (s S).image (B.transport h) = s T

theorem strict_empty {A : Type u} [Preorder A] (B : Family.{u, v} A)
    [∀ S, DecidableEq (B.fiber S)] (s : ∀ S, Finset (B.fiber S))
    (natural : StrictNatural B s) (empty : s ∅ = ∅) (S : Finset A) : s S = ∅ := by
  have initial : le ∅ S := by intro a ha; simp at ha
  have h := natural ∅ S initial
  simpa [empty] using h.symm

theorem not_strict_of_singleton {A : Type u} [Preorder A] (B : Family.{u, v} A)
    [∀ S, DecidableEq (B.fiber S)] (s : ∀ S, Finset (B.fiber S))
    (empty : s ∅ = ∅) (a : A) (inhabited : (s {a}).Nonempty) : ¬StrictNatural B s := by
  intro natural
  have h := strict_empty B s natural empty {a}
  rw [h] at inhabited
  exact Finset.not_nonempty_empty inhabited

theorem dke_not_strict {A : Type u} [Preorder A] (B : Family.{u, v} A)
    [∀ S, DecidableEq (B.fiber S)] (f : ∀ a, Finset (B.fiber {a}))
    (a : A) (inhabited : (f a).Nonempty) : ¬StrictNatural B (dke B f) := by
  apply not_strict_of_singleton B (dke B f) (by simp [dke]) a
  simpa [dke_singleton] using inhabited

/-- Strict naturality leaves only the everywhere-empty transported union. -/
theorem dke_strict_iff_empty {A : Type u} [Preorder A] (B : Family.{u, v} A)
    [∀ S, DecidableEq (B.fiber S)] (f : ∀ a, Finset (B.fiber {a})) :
    StrictNatural B (dke B f) ↔ ∀ a, f a = ∅ := by
  constructor
  · intro natural a
    have empty := strict_empty B (dke B f) natural (by simp [dke]) {a}
    simpa only [dke_singleton] using empty
  · intro empty S T h
    have zero (U : Finset A) : dke B f U = ∅ := by
      ext x
      simp [mem_dke, empty]
    rw [zero S, zero T]
    simp only [Finset.image_empty]

end MinervaOrder.Hoare


/-- info: 'MinervaOrder.Hoare.strict_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Hoare.strict_empty

/-- info: 'MinervaOrder.Hoare.not_strict_of_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Hoare.not_strict_of_singleton

/-- info: 'MinervaOrder.Hoare.dke_not_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Hoare.dke_not_strict

/-- info: 'MinervaOrder.Hoare.dke_strict_iff_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Hoare.dke_strict_iff_empty

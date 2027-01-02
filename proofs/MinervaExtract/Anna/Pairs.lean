import Anna.Overlap
import Anna.Search

/-! A summary describes actual pairs of byte strings. Each maximum
    must be attained, including a common whole of length zero. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.common Anna.Paths Anna.Search Anna.Overlap Anna.Routes

namespace Anna.Pairs

abbrev Outputs := Bytes → Bytes → Prop

def both (x y : Language) : Outputs := fun a b => x a ∧ y b

structure Exact (r : Outputs) (x : Best) : Prop where
  upper : ∀ {a b z}, r a b → z <+: a → z <+: b → z.length ≤ x.shared
  attained : ∃ a b z, r a b ∧ z <+: a ∧ z <+: b ∧ z.length = x.shared
  whole : ∀ {a}, r a a → ∃ n, x.whole = some n ∧ a.length ≤ n
  common : ∀ {n}, x.whole = some n → ∃ a, r a a ∧ a.length = n

def Implements (r : Outputs) (c : Common) : Prop := ∃ x, Stores c x ∧ Exact r x

variable {r s : Outputs} {x y : Best}

theorem Exact.symm (h : Exact r x) : Exact (fun a b => r b a) x := by
  obtain ⟨a, b, z, ab, left, right, length⟩ := h.attained
  exact ⟨fun pair l r => h.upper pair r l, ⟨b, a, z, ab, right, left, length⟩,
    h.whole, h.common⟩

/-- info: 'Anna.Pairs.Exact.symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Exact.symm

theorem Exact.same (n : Nat) (bounded : ∀ {a b z}, r a b → z <+: a → z <+: b → z.length ≤ n)
    (witness : ∃ a, r a a ∧ a.length = n) : Exact r (.same n) := by
  obtain ⟨a, pair, len⟩ := witness
  refine ⟨bounded, ⟨a, a, a, pair, List.prefix_refl _, List.prefix_refl _, len⟩, ?_, ?_⟩
  · exact fun h => ⟨n, rfl, bounded h (List.prefix_refl _) (List.prefix_refl _)⟩
  · intro k eq
    exact ⟨a, pair, len.trans (Option.some.inj eq)⟩

/-- info: 'Anna.Pairs.Exact.same' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Exact.same

theorem Exact.different (n : Nat)
    (bounded : ∀ {a b z}, r a b → z <+: a → z <+: b → z.length ≤ n)
    (witness : ∃ a b z, r a b ∧ z <+: a ∧ z <+: b ∧ z.length = n)
    (disjoint : ∀ a, ¬ r a a) : Exact r (.different n) :=
  ⟨bounded, witness, fun {a} h => (disjoint a h).elim, fun eq => by cases eq⟩

/-- info: 'Anna.Pairs.Exact.different' does not depend on any axioms -/
#guard_msgs in
#print axioms Exact.different

theorem Exact.congr {u : Outputs} (h : Exact r x) (same : ∀ a b, u a b ↔ r a b) :
    Exact u x := by
  have eq : u = r := funext fun a => funext fun b => propext (same a b)
  exact eq ▸ h

/-- info: 'Anna.Pairs.Exact.congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Exact.congr

theorem Exact.choice (one : Exact r x) (two : Exact s y) :
    Exact (fun a b => r a b ∨ s a b) (x.union y) := by
  constructor
  · rintro a b z (h | h) left right
    · exact (one.upper h left right).trans (le_max_left _ _)
    · exact (two.upper h left right).trans (le_max_right _ _)
  · rcases le_total x.shared y.shared with le | le
    · obtain ⟨a, b, z, pair, l, r, len⟩ := two.attained
      exact ⟨_, _, _, .inr pair, l, r, len.trans (max_eq_right le).symm⟩
    · obtain ⟨a, b, z, pair, l, r, len⟩ := one.attained
      exact ⟨_, _, _, .inl pair, l, r, len.trans (max_eq_left le).symm⟩
  · rintro a (h | h)
    · obtain ⟨k, eq, le⟩ := one.whole h
      simp only [Best.union, eq]
      cases y.whole with
      | none => exact ⟨k, rfl, le⟩
      | some m => exact ⟨max k m, rfl, le.trans (le_max_left _ _)⟩
    · obtain ⟨k, eq, le⟩ := two.whole h
      simp only [Best.union, eq]
      cases x.whole with
      | none => exact ⟨k, rfl, le⟩
      | some m => exact ⟨max m k, rfl, le.trans (le_max_right _ _)⟩
  · intro n eq
    have take (h : x.whole = some n) : ∃ a, (r a a ∨ s a a) ∧ a.length = n := by
      obtain ⟨a, pair, len⟩ := one.common h
      exact ⟨a, .inl pair, len⟩
    have other (h : y.whole = some n) : ∃ a, (r a a ∨ s a a) ∧ a.length = n := by
      obtain ⟨a, pair, len⟩ := two.common h
      exact ⟨a, .inr pair, len⟩
    cases l : x.whole <;> cases k : y.whole <;> simp only [Best.union, l, k] at eq
    · cases eq
    · exact other (k.trans eq)
    · exact take (l.trans eq)
    · rename_i i j
      change some (max i j) = some n at eq
      rcases le_total i j with le | le
      · rw [max_eq_right le] at eq; exact other (k.trans eq)
      · rw [max_eq_left le] at eq; exact take (l.trans eq)

/-- info: 'Anna.Pairs.Exact.choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Exact.choice

/-- The slice ceiling limits the observable prefix. The values it
    prefixes may be longer than any single machine slice. -/
theorem tight {c : Common} (h : Implements r c) :
    ∃ k, c.capped = ok k ∧ k.val ≤ sliceMax.val ∧
      (∀ a b z, r a b → z <+: a → z <+: b → z.length ≤ sliceMax.val → z.length ≤ k.val) ∧
      ∃ a b z, r a b ∧ z <+: a ∧ z <+: b ∧ z.length = k.val := by
  obtain ⟨x, stores, exact_⟩ := h
  obtain ⟨k, run, size⟩ := capped_exact stores
  refine ⟨k, run, by omega, ?_, ?_⟩
  · intro a b z pair left right fits
    have := exact_.upper pair left right
    omega
  · obtain ⟨a, b, z, pair, l, r, len⟩ := exact_.attained
    have pre := List.take_prefix k.val z
    exact ⟨a, b, _, pair, pre.trans l, pre.trans r, by rw [List.length_take]; omega⟩

/-- info: 'Anna.Pairs.tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tight

end Anna.Pairs

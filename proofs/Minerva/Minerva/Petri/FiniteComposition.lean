import Minerva.Petri.Synchronization

/-!
# Finite composition of aligned event contributions

The list records contributing components, including multiplicity. Initial
markings are agreed separately. Permuting admitted contributions preserves the
mathematical net, not the first error reported by a checked Rust traversal.
-/

namespace Minerva.Petri

open MinervaOrder.PetriNet

variable {P A : Type*}

def synchronizeAll (initial : P → ℕ) : List (Net P A) → Net P A
  | [] => ⟨fun _ _ => 0, fun _ _ => 0, initial⟩
  | part :: rest => synchronize initial part (synchronizeAll initial rest)

theorem synchronizeAll_pre (initial : P → ℕ) (parts : List (Net P A)) (p : P) (a : A) :
    (synchronizeAll initial parts).pre p a = (parts.map (fun part => part.pre p a)).sum := by
  induction parts with
  | nil => rfl
  | cons part rest ih => simp [synchronizeAll, synchronize, ih]

theorem synchronizeAll_post (initial : P → ℕ) (parts : List (Net P A)) (p : P) (a : A) :
    (synchronizeAll initial parts).post p a = (parts.map (fun part => part.post p a)).sum := by
  induction parts with
  | nil => rfl
  | cons part rest ih => simp [synchronizeAll, synchronize, ih]

theorem synchronizeAll_initial (initial : P → ℕ) (parts : List (Net P A)) :
    (synchronizeAll initial parts).initial = initial := by
  cases parts <;> rfl

theorem synchronizeAll_append (initial : P → ℕ) (left right : List (Net P A)) :
    synchronizeAll initial (left ++ right) =
      synchronize initial (synchronizeAll initial left) (synchronizeAll initial right) := by
  induction left with
  | nil =>
    cases right <;> simp [synchronizeAll, synchronize]
  | cons part rest ih =>
    simp only [List.cons_append, synchronizeAll, ih, synchronize_assoc]

theorem synchronizeAll_perm (initial : P → ℕ) {left right : List (Net P A)}
    (permuted : left.Perm right) : synchronizeAll initial left = synchronizeAll initial right := by
  cases l : synchronizeAll initial left with
  | mk pre post marking =>
    cases r : synchronizeAll initial right with
    | mk pre' post' marking' =>
      have hp : pre = pre' := by
        funext p a
        have h := (permuted.map (fun part => part.pre p a)).sum_eq
        simpa only [← synchronizeAll_pre initial, l, r] using h
      have hq : post = post' := by
        funext p a
        have h := (permuted.map (fun part => part.post p a)).sum_eq
        simpa only [← synchronizeAll_post initial, l, r] using h
      have hi : marking = marking' := by
        have hl := synchronizeAll_initial initial left
        have hr := synchronizeAll_initial initial right
        simp only [l, r] at hl hr
        exact hl.trans hr.symm
      simp only [hp, hq, hi]

theorem synchronizeAll_enabled_member {initial m : P → ℕ} {parts : List (Net P A)} {a : A}
    (enabled : Enabled (synchronizeAll initial parts) m a)
    {part : Net P A} (member : part ∈ parts) : Enabled part m a := by
  induction parts with
  | nil => simp at member
  | cons first rest ih =>
    have pair := enabled_components enabled
    rcases List.mem_cons.mp member with equal | later
    · subst part; exact pair.1
    · exact ih pair.2 later

/-- Every component has its own reservation, and all reservations fit together. -/
theorem synchronizeAll_reservations (initial m : P → ℕ) (parts : List (Net P A)) (a : A) :
    Enabled (synchronizeAll initial parts) m a ↔
      ∃ reservations : List (P → ℕ),
        List.Forall₂ (fun part reserve => Enabled part reserve a) parts reservations ∧
        ∀ p, (reservations.map (fun reserve => reserve p)).sum ≤ m p := by
  constructor
  · intro enabled
    refine ⟨parts.map (fun part p => part.pre p a), ?_, ?_⟩
    · induction parts with
      | nil => exact .nil
      | cons part rest ih => exact .cons (fun _ => Nat.le_refl _) (ih (enabled_components enabled).2)
    · intro p
      simpa only [List.map_map, Function.comp_def, ← synchronizeAll_pre initial] using enabled p
  · rintro ⟨reservations, paired, fits⟩ p
    have bound : (parts.map (fun part => part.pre p a)).sum ≤
        (reservations.map (fun reserve => reserve p)).sum := by
      clear fits
      induction paired with
      | nil => exact Nat.le_refl _
      | cons valid tail ih => exact Nat.add_le_add (valid p) ih
    rw [synchronizeAll_pre]
    exact Nat.le_trans bound (fits p)

/-- A coordinate untouched by every contributor is unchanged by the whole event. -/
theorem synchronizeAll_fire_untouched (initial m : P → ℕ) (parts : List (Net P A)) (a : A)
    (enabled : Enabled (synchronizeAll initial parts) m a) (p : P)
    (untouched : ∀ part ∈ parts, part.pre p a = 0 ∧ part.post p a = 0) :
    fire (synchronizeAll initial parts) m a enabled p = m p := by
  have pre : (parts.map (fun part => part.pre p a)).sum = 0 := by
    apply List.sum_eq_zero
    intro x member
    obtain ⟨part, partMem, rfl⟩ := List.mem_map.mp member
    exact (untouched part partMem).1
  have post : (parts.map (fun part => part.post p a)).sum = 0 := by
    apply List.sum_eq_zero
    intro x member
    obtain ⟨part, partMem, rfl⟩ := List.mem_map.mp member
    exact (untouched part partMem).2
  simp only [fire, synchronizeAll_pre, synchronizeAll_post, pre, post, Nat.sub_zero, Nat.add_zero]

end Minerva.Petri

/-- info: 'Minerva.Petri.synchronizeAll_pre' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Petri.synchronizeAll_pre

/-- info: 'Minerva.Petri.synchronizeAll_post' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Petri.synchronizeAll_post

/-- info: 'Minerva.Petri.synchronizeAll_initial' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Petri.synchronizeAll_initial

/-- info: 'Minerva.Petri.synchronizeAll_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.synchronizeAll_append

/-- info: 'Minerva.Petri.synchronizeAll_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.synchronizeAll_perm

/-- info: 'Minerva.Petri.synchronizeAll_enabled_member' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.synchronizeAll_enabled_member

/-- info: 'Minerva.Petri.synchronizeAll_reservations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.synchronizeAll_reservations

/-- info: 'Minerva.Petri.synchronizeAll_fire_untouched' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.synchronizeAll_fire_untouched

import MinervaOrder.PetriEnabling

/-!
# Full pending correspondence does not preserve larger resource steps

Three loops with private controls are enabling-preserving equivalent to three
loops sharing two tokens. Both certificates close after every firing, and
every word executes, but only the private controls reserve all three at once.
-/

namespace MinervaOrder.PetriNet.EnablingSeparators

open Spine Spine.OccurrenceSystem

def independent : Net (Fin 3) (Fin 3) where
  pre p k := if p = k then 1 else 0
  post p k := if p = k then 1 else 0
  initial _ := 1

def shared : Net Unit (Fin 3) where
  pre _ _ := 1
  post _ _ := 1
  initial _ := 2

private theorem independent_enabled (k : Fin 3) : Enabled independent independent.initial k := by
  intro p
  simp only [independent]
  split <;> omega

private theorem independent_loop (e : Firing independent independent.initial) :
    (occurrences independent).target e = independent.initial := by
  funext p
  change 1 - (if p = e.1 then 1 else 0) + (if p = e.1 then 1 else 0) = 1
  split <;> rfl

private theorem independent_joint {a b : Fin 3} (different : a ≠ b) :
    JointlyEnabled independent independent.initial a b := by
  intro p
  change (if p = a then 1 else 0) + (if p = b then 1 else 0) ≤ 1
  by_cases ha : p = a
  · subst p; simp [different]
  · simp only [ha, ↓reduceIte, Nat.zero_add]
    split <;> omega

def certificate : Enabling (occurrences independent) (occurrences shared)
    (successors independent) (successors shared) where
  Node m n := PLift (m = independent.initial ∧ n = shared.initial)
  relate _ e f := e.1 = f.1
  left_total := by
    rintro m n ⟨rfl, rfl⟩ e
    exact ⟨⟨e.1, by intro p; exact Nat.le_succ 1⟩, rfl⟩
  right_total := by
    rintro m n ⟨rfl, rfl⟩ f
    exact ⟨⟨f.1, independent_enabled f.1⟩, rfl⟩
  labels := by intro m n c e f h; exact h
  next := by
    rintro m n ⟨rfl, rfl⟩ e f h
    exact ⟨independent_loop e, rfl⟩
  forward := by
    rintro m n ⟨rfl, rfl⟩ e f he p k hp r hr
    have different : k.1 ≠ f.1 := by rw [← hp, ← he]; exact hr.1
    refine ⟨⟨k.1, by intro p; exact Nat.le_succ 1⟩, ?_, ?_⟩
    · exact ⟨different, fun _ => Nat.le_refl 2, rfl⟩
    · exact hr.2.2.trans hp
  backward := by
    rintro m n ⟨rfl, rfl⟩ e f he p k hp h hh
    have different : p.1 ≠ e.1 := by rw [hp, he]; exact hh.1
    have joint := independent_joint (Ne.symm different)
    refine ⟨⟨p.1, joint.after_left e.2⟩, ⟨different, joint, rfl⟩, ?_⟩
    exact hp.trans hh.2.2.symm

def initial : certificate.Node independent.initial shared.initial := ⟨rfl, rfl⟩

theorem functional_provenance : certificate.FunctionalSource := by
  intro m n c e p f he hp
  exact Subtype.ext (he.trans hp.symm)

theorem independent_triple : StepEnabled independent independent.initial [0, 1, 2] := by
  change ∀ p, independent.pre p 0 + (independent.pre p 1 +
    (independent.pre p 2 + 0)) ≤ independent.initial p
  decide

theorem shared_no_triple : ¬StepEnabled shared shared.initial [0, 1, 2] := by
  intro h
  have := h ()
  change 3 ≤ 2 at this
  omega

theorem every_shared_word (w : List (Fin 3)) : Runs shared shared.initial w shared.initial := by
  induction w with
  | nil => exact .nil _
  | cons k w ih => exact .cons k (fun _ => Nat.le_succ 1) ih

end MinervaOrder.PetriNet.EnablingSeparators

/-- info: 'MinervaOrder.PetriNet.EnablingSeparators.certificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EnablingSeparators.certificate

/-- info: 'MinervaOrder.PetriNet.EnablingSeparators.functional_provenance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EnablingSeparators.functional_provenance

/-- info: 'MinervaOrder.PetriNet.EnablingSeparators.independent_triple' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EnablingSeparators.independent_triple

/-- info: 'MinervaOrder.PetriNet.EnablingSeparators.shared_no_triple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EnablingSeparators.shared_no_triple

/-- info: 'MinervaOrder.PetriNet.EnablingSeparators.every_shared_word' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EnablingSeparators.every_shared_word

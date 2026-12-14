import MinervaOrder.FutureEvidence
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Finite seed representations of native future evidence

Ordered lists represent selected native behaviours; they do not replace the
native carrier. The birth lemma compares all future components by checking
the actual births. No bounded world enumeration or finite fibre is assumed.
The world category here is a preorder, as on a reachable finite-world cone.
-/

namespace MinervaOrder.FutureEvidence.Seeds

open CategoryTheory

universe u

variable {W : Type u} [Preorder W] (B : W ⥤ Type u)

abbrev move {v w : W} (h : v ≤ w) (b : B.obj v) : B.obj w :=
  B.map (homOfLE h) b

@[simp]
theorem move_refl {v : W} (b : B.obj v) : move B (le_refl v) b = b := by
  exact B.map_id_apply v b

@[simp]
theorem move_move {v w z : W} (h : v ≤ w) (k : w ≤ z) (b : B.obj v) :
    move B k (move B h b) = move B (h.trans k) b := by
  exact (B.map_comp_apply (homOfLE h) (homOfLE k) b).symm

/-- A seed retains its actual birth and the value in that birth's fibre. -/
structure Seed (root : W) where
  birth : W
  after : root ≤ birth
  value : B.obj birth

variable {B} {root : W}

def Seed.Reaches (s : Seed B root) (w : W) (b : B.obj w) : Prop :=
  ∃ h : s.birth ≤ w, move B h s.value = b

noncomputable def Seed.trajectory (s : Seed B root) : Behavior B root := by
  classical
  refine ⟨fun {w} _ => if h : s.birth ≤ w then {move B h s.value} else ∅, ?_⟩
  intro w z f g b member
  dsimp at member ⊢
  split_ifs at member with h
  · have same := Finset.mem_singleton.mp member
    subst b
    rw [dif_pos (h.trans (leOfHom g))]
    exact Finset.mem_singleton.mpr (move_move B h (leOfHom g) s.value)
  · exact False.elim (Finset.notMem_empty _ member)

@[simp]
theorem Seed.mem_trajectory (s : Seed B root) {w : W} (f : root ⟶ w) (b : B.obj w) :
    b ∈ s.trajectory.app f ↔ s.Reaches w b := by
  classical
  change (b ∈ if h : s.birth ≤ w then {move B h s.value} else ∅) ↔ _
  by_cases h : s.birth ≤ w
  · simp [h, Seed.Reaches, eq_comm]
  · simp [h, Seed.Reaches]

noncomputable def denote : List (Seed B root) → Behavior B root
  | [] => Behavior.empty
  | s :: p => s.trajectory.union (denote p)

@[simp]
theorem mem_denote (p : List (Seed B root)) {w : W} (f : root ⟶ w) (b : B.obj w) :
    b ∈ (denote p).app f ↔ ∃ s ∈ p, s.Reaches w b := by
  classical
  induction p with
  | nil => simp [denote, Behavior.empty]
  | cons s p ih =>
    simp only [denote, Behavior.union, Finset.mem_union, Seed.mem_trajectory, ih]
    simp

theorem seed_at_birth (s : Seed B root) : s.Reaches s.birth s.value :=
  ⟨le_refl _, move_refl B s.value⟩

theorem Seed.Reaches.transport {s : Seed B root} {w z : W} {b : B.obj w}
    (reaches : s.Reaches w b) (h : w ≤ z) : s.Reaches z (move B h b) := by
  obtain ⟨k, rfl⟩ := reaches
  exact ⟨k.trans h, (move_move B k h s.value).symm⟩

/-- Finite birth tests establish containment of every native future component. -/
theorem birth_lemma (p q : List (Seed B root)) :
    (∀ (w : W) (f : root ⟶ w), (denote p).app f ⊆ (denote q).app f) ↔
      ∀ s ∈ p, ∃ t ∈ q, t.Reaches s.birth s.value := by
  constructor
  · intro included s hs
    apply (mem_denote q (homOfLE s.after) s.value).mp
    apply included s.birth (homOfLE s.after)
    exact (mem_denote p _ _).mpr ⟨s, hs, seed_at_birth s⟩
  · intro covered w f b hb
    obtain ⟨s, hs, h, rfl⟩ := (mem_denote p f b).mp hb
    obtain ⟨t, ht, reaches⟩ := covered s hs
    exact (mem_denote q f _).mpr ⟨t, ht, reaches.transport h⟩

/-- Equality of represented values means equality of native behaviours. -/
theorem denote_eq_iff (p q : List (Seed B root)) :
    denote p = denote q ↔
      (∀ s ∈ p, ∃ t ∈ q, t.Reaches s.birth s.value) ∧
      (∀ t ∈ q, ∃ s ∈ p, s.Reaches t.birth t.value) := by
  constructor
  · intro same
    constructor
    · apply (birth_lemma p q).mp
      intro w f
      rw [same]
    · apply (birth_lemma q p).mp
      intro w f
      rw [same]
  · rintro ⟨pq, qp⟩
    apply Behavior.ext
    intro w f
    exact Finset.Subset.antisymm ((birth_lemma p q).mpr pq w f)
      ((birth_lemma q p).mpr qp w f)

theorem denote_append (p q : List (Seed B root)) :
    denote (p ++ q) = (denote p).union (denote q) := by
  classical
  apply Behavior.ext
  intro w f
  ext b
  simp [mem_denote, Behavior.union]
  aesop

end MinervaOrder.FutureEvidence.Seeds

/-- info: 'MinervaOrder.FutureEvidence.Seeds.move_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.move_refl

/-- info: 'MinervaOrder.FutureEvidence.Seeds.move_move' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.move_move

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Seed.mem_trajectory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Seed.mem_trajectory

/-- info: 'MinervaOrder.FutureEvidence.Seeds.mem_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.mem_denote

/-- info: 'MinervaOrder.FutureEvidence.Seeds.seed_at_birth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.seed_at_birth

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Seed.Reaches.transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Seed.Reaches.transport

/-- info: 'MinervaOrder.FutureEvidence.Seeds.birth_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.birth_lemma

/-- info: 'MinervaOrder.FutureEvidence.Seeds.denote_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.denote_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Seeds.denote_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.denote_append

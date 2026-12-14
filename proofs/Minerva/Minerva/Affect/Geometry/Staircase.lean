import Minerva.Affect.Geometry.CubeNerve
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm

/-!
The three-cube nerve is covered by six staircase tetrahedra. These are
combinatorial chains, including their degeneracies and exact shared vertex
faces; Euclidean realization and transport of effectful certificates are separate.
Finite classification uses kernel reduction, not native_decide.
-/

namespace Minerva.Affect.Geometry.Cube

/-- Each coordinate changes exactly once, in the order selected by the permutation. -/
def staircase {n : ℕ} (π : Equiv.Perm (Fin n)) : Simplex n n where
  toFun t axis := decide ((π.symm axis).val < t.val)
  monotone' := by
    intro i j below axis
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    exact fun h => lt_of_lt_of_le h below

theorem staircase_strictMono {n : ℕ} (π : Equiv.Perm (Fin n)) : StrictMono (staircase π) := by
  intro i j below
  refine lt_of_le_not_ge ((staircase π).monotone (le_of_lt below)) ?_
  intro reverse
  let a : Fin n := ⟨i.val, by omega⟩
  have impossible := reverse (π a)
  simp [staircase, a, below] at impossible
  exact (by decide : ¬ (true : Bool) ≤ false) impossible

theorem staircase_injective {n : ℕ} : Function.Injective (@staircase n) := by
  intro π τ same
  have inverse : π.symm = τ.symm := by
    ext axis
    apply le_antisymm
    · have eq := congrArg (fun s : Simplex n n =>
        s ⟨(τ.symm axis).val + 1, by omega⟩ axis) same
      have h : (π.symm axis).val < (τ.symm axis).val + 1 := by
        simpa [staircase] using eq
      omega
    · have eq := congrArg (fun s : Simplex n n =>
        s ⟨(π.symm axis).val + 1, by omega⟩ axis) same.symm
      have h : (τ.symm axis).val < (π.symm axis).val + 1 := by
        simpa [staircase] using eq
      omega
  simpa using congrArg (fun e : Equiv.Perm (Fin n) => e.symm) inverse

theorem three_orders : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  simp [Fintype.card_perm, Nat.factorial]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem maximal_three (s : Simplex 3 3) (strict : StrictMono s) :
    ∃! π : Equiv.Perm (Fin 3), s = staircase π := by
  have classify : ∀ s : Fin 4 → Vertex 3, StrictMono s →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, s i = staircase π i := by
    simp only [StrictMono, lt_iff_le_not_ge, Pi.le_def]
    decide +kernel
  obtain ⟨π, same⟩ := classify s strict
  have equal : s = staircase π := OrderHom.ext _ _ (funext same)
  exact ⟨π, equal, fun τ h => staircase_injective (h.symm.trans equal)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem chain_support_cover : ∀ p : Vertex 3 → Bool,
    (∀ a b, p a = true → p b = true → a ≤ b ∨ b ≤ a) →
    ∃ π : Equiv.Perm (Fin 3), ∀ a, p a = true → ∃ i, staircase π i = a := by
  simp only [Pi.le_def]
  decide +kernel

/-- Coverage includes repeated vertices and simplices of arbitrary degree. -/
theorem three_cover {k : ℕ} (s : Simplex 3 k) :
    ∃ π : Equiv.Perm (Fin 3), ∃ α : Fin (k + 1) →o Fin 4,
      s = (staircase π).reindex α := by
  let support : Vertex 3 → Bool := fun v => decide (∃ i, s i = v)
  have comparable : ∀ a b, support a = true → support b = true → a ≤ b ∨ b ≤ a := by
    intro a b ha hb
    obtain ⟨i, rfl⟩ := of_decide_eq_true ha
    obtain ⟨j, rfl⟩ := of_decide_eq_true hb
    exact (le_total i j).imp (fun h => s.monotone h) (fun h => s.monotone h)
  obtain ⟨π, cover⟩ := chain_support_cover support comparable
  refine ⟨π, (Simplex.factors_iff_vertices s (staircase π) (staircase_strictMono π)).mpr ?_⟩
  exact fun i => cover (s i) (by simp [support])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem shared_first_face : ∀ π : Equiv.Perm (Fin 3),
    (staircase π).face 1 = (staircase ((Equiv.swap 0 1).trans π)).face 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem shared_last_face : ∀ π : Equiv.Perm (Fin 3),
    (staircase π).face 2 = (staircase ((Equiv.swap 1 2).trans π)).face 2 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem first_face_intersection : ∀ (π : Equiv.Perm (Fin 3)) (v : Vertex 3),
    (∃ i, staircase π i = v) ∧ (∃ j, staircase ((Equiv.swap 0 1).trans π) j = v) ↔
      ∃ k, (staircase π).face 1 k = v := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem last_face_intersection : ∀ (π : Equiv.Perm (Fin 3)) (v : Vertex 3),
    (∃ i, staircase π i = v) ∧ (∃ j, staircase ((Equiv.swap 1 2).trans π) j = v) ↔
      ∃ k, (staircase π).face 2 k = v := by
  decide +kernel

/-- The common edge of all staircase tetrahedra. -/
def bodyDiagonal (n : ℕ) : Simplex n 1 where
  toFun t _ := decide (0 < t.val)
  monotone' := by
    intro i j below axis
    simp only [Bool.le_iff_imp, decide_eq_true_eq]
    exact fun h => lt_of_lt_of_le h below

theorem bodyDiagonal_strictMono {n : ℕ} (positive : 0 < n) : StrictMono (bodyDiagonal n) := by
  intro i j below
  refine lt_of_le_not_ge ((bodyDiagonal n).monotone (le_of_lt below)) ?_
  intro reverse
  have impossible := reverse ⟨0, positive⟩
  have hi : i.val = 0 := by omega
  have hj : j.val = 1 := by omega
  change decide (0 < j.val) ≤ decide (0 < i.val) at impossible
  rw [hi, hj] at impossible
  exact (by decide : ¬ (true : Bool) ≤ false) impossible

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem nonadjacent_intersection : ∀ (π τ : Equiv.Perm (Fin 3)),
    τ ≠ π → τ ≠ (Equiv.swap 0 1).trans π → τ ≠ (Equiv.swap 1 2).trans π →
    ∀ v : Vertex 3,
      (∃ i, staircase π i = v) ∧ (∃ j, staircase τ j = v) ↔
        ∃ k, bodyDiagonal 3 k = v := by
  decide +kernel

theorem first_face_overlap {k : ℕ} (π : Equiv.Perm (Fin 3)) (s : Simplex 3 k) :
    s.Factors (staircase π) ∧ s.Factors (staircase ((Equiv.swap 0 1).trans π)) ↔
      s.Factors ((staircase π).face 1) := by
  rw [Simplex.factors_iff_vertices _ _ (staircase_strictMono π),
    Simplex.factors_iff_vertices _ _ (staircase_strictMono _),
    Simplex.factors_iff_vertices _ _ (Simplex.face_strictMono _ (staircase_strictMono π) 1)]
  constructor
  · intro both i
    exact (first_face_intersection π (s i)).mp ⟨both.1 i, both.2 i⟩
  · intro shared
    exact ⟨fun i => ((first_face_intersection π (s i)).mpr (shared i)).1,
      fun i => ((first_face_intersection π (s i)).mpr (shared i)).2⟩

theorem last_face_overlap {k : ℕ} (π : Equiv.Perm (Fin 3)) (s : Simplex 3 k) :
    s.Factors (staircase π) ∧ s.Factors (staircase ((Equiv.swap 1 2).trans π)) ↔
      s.Factors ((staircase π).face 2) := by
  rw [Simplex.factors_iff_vertices _ _ (staircase_strictMono π),
    Simplex.factors_iff_vertices _ _ (staircase_strictMono _),
    Simplex.factors_iff_vertices _ _ (Simplex.face_strictMono _ (staircase_strictMono π) 2)]
  constructor
  · intro both i
    exact (last_face_intersection π (s i)).mp ⟨both.1 i, both.2 i⟩
  · intro shared
    exact ⟨fun i => ((last_face_intersection π (s i)).mpr (shared i)).1,
      fun i => ((last_face_intersection π (s i)).mpr (shared i)).2⟩

theorem nonadjacent_overlap {k : ℕ} (π τ : Equiv.Perm (Fin 3))
    (distinct : τ ≠ π) (first : τ ≠ (Equiv.swap 0 1).trans π)
    (last : τ ≠ (Equiv.swap 1 2).trans π) (s : Simplex 3 k) :
    s.Factors (staircase π) ∧ s.Factors (staircase τ) ↔ s.Factors (bodyDiagonal 3) := by
  rw [Simplex.factors_iff_vertices _ _ (staircase_strictMono π),
    Simplex.factors_iff_vertices _ _ (staircase_strictMono τ),
    Simplex.factors_iff_vertices _ _ (bodyDiagonal_strictMono (by decide : 0 < 3))]
  constructor
  · intro both i
    exact (nonadjacent_intersection π τ distinct first last (s i)).mp ⟨both.1 i, both.2 i⟩
  · intro shared
    exact ⟨fun i => ((nonadjacent_intersection π τ distinct first last (s i)).mpr (shared i)).1,
      fun i => ((nonadjacent_intersection π τ distinct first last (s i)).mpr (shared i)).2⟩

end Minerva.Affect.Geometry.Cube

/-- info: 'Minerva.Affect.Geometry.Cube.staircase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.staircase

/-- info: 'Minerva.Affect.Geometry.Cube.staircase_strictMono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.staircase_strictMono

/-- info: 'Minerva.Affect.Geometry.Cube.staircase_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.staircase_injective

/-- info: 'Minerva.Affect.Geometry.Cube.three_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.three_orders

/-- info: 'Minerva.Affect.Geometry.Cube.maximal_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.maximal_three

/-- info: 'Minerva.Affect.Geometry.Cube.three_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.three_cover

/-- info: 'Minerva.Affect.Geometry.Cube.shared_first_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.shared_first_face

/-- info: 'Minerva.Affect.Geometry.Cube.shared_last_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.shared_last_face

/-- info: 'Minerva.Affect.Geometry.Cube.first_face_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.first_face_intersection

/-- info: 'Minerva.Affect.Geometry.Cube.last_face_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.last_face_intersection

/-- info: 'Minerva.Affect.Geometry.Cube.bodyDiagonal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.bodyDiagonal

/-- info: 'Minerva.Affect.Geometry.Cube.bodyDiagonal_strictMono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.bodyDiagonal_strictMono

/-- info: 'Minerva.Affect.Geometry.Cube.nonadjacent_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.nonadjacent_intersection

/-- info: 'Minerva.Affect.Geometry.Cube.first_face_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.first_face_overlap

/-- info: 'Minerva.Affect.Geometry.Cube.last_face_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.last_face_overlap

/-- info: 'Minerva.Affect.Geometry.Cube.nonadjacent_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.nonadjacent_overlap

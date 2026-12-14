import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionRelaxation
import Mathlib.Data.Nat.Find

/-!
# Symmetry of the deletion relaxation

Swapping equally weighted names preserves the deletion constraints. If the
swap also fixes the selected target and all committed deletions, a compatible
completion can be relabelled by it. Minimizing the sum of the name indices in
a hit gives a representative among the branches the checker needs to replay.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion

open scoped BigOperators

variable {names targetSize : Nat}

private def relabel (permutation : Equiv.Perm (Fin names))
    (deletion : Finset (Fin names) → Prop) (D : Finset (Fin names)) : Prop :=
  deletion (D.map permutation.toEmbedding)

private theorem map_inverse (permutation : Equiv.Perm (Fin names)) (D : Finset (Fin names)) :
    (D.map permutation.symm.toEmbedding).map permutation.toEmbedding = D := by
  ext i
  simp

private theorem relabel_valid {weight : Fin names → ZMod 6} {deletion : Finset (Fin names) → Prop}
    (valid : Relaxation targetSize weight deletion) (permutation : Equiv.Perm (Fin names))
    (preserves : ∀ i, weight (permutation i) = weight i) :
    Relaxation targetSize weight (relabel permutation deletion) := by
  constructor
  · simpa [relabel] using valid.empty
  · intro D E inD inE
    change deletion ((D ∪ E).map permutation.toEmbedding)
    rw [Finset.map_union]
    exact valid.union inD inE
  · intro D member nonempty
    have allowed := valid.allowed (show deletion (D.map permutation.toEmbedding) from member)
      (Finset.map_nonempty.mpr nonempty)
    simpa [Finset.sum_map, preserves] using allowed
  · intro target card
    obtain ⟨D, subset, nonempty, member⟩ :=
      valid.hits (target.map permutation.toEmbedding) (by simpa using card)
    exact ⟨D.map permutation.symm.toEmbedding, Finset.map_symm_subset.mpr subset,
      Finset.map_nonempty.mpr nonempty, by simpa only [relabel, map_inverse] using member⟩

private theorem map_swap_fixed {i j : Fin names} (D : Finset (Fin names))
    (same : i ∈ D ↔ j ∈ D) : D.map (Equiv.swap i j).toEmbedding = D := by
  ext k
  by_cases left : k = i
  · subst k
    simpa using same.symm
  by_cases right : k = j
  · subst k
    simpa using same
  · simp [Equiv.swap_apply_of_ne_of_ne left right]

private theorem map_swap_replace {i j : Fin names} (D : Finset (Fin names))
    (missing : i ∉ D) (present : j ∈ D) :
    D.map (Equiv.swap i j).toEmbedding = insert i (D.erase j) := by
  ext k
  by_cases left : k = i
  · subst k
    simp [present]
  by_cases right : k = j
  · subst k
    simp [left, missing]
  · simp [left, right, Equiv.swap_apply_of_ne_of_ne left right]

/-- Some compatible relaxation has a hit that is left packed among swappable names. -/
theorem exists_canonical_hit {weight : Fin names → ZMod 6} {deletion : Finset (Fin names) → Prop}
    (valid : Relaxation targetSize weight deletion) (picked : List (Finset (Fin names)))
    (known : ∀ D ∈ picked, deletion D) (target : Finset (Fin names)) (card : target.card = targetSize) :
    ∃ completion, Relaxation targetSize weight completion ∧ (∀ D ∈ picked, completion D) ∧
      ∃ D ⊆ target, D.Nonempty ∧ completion D ∧
        (∀ i j : Fin names, i < j → weight i = weight j → i ∈ target → j ∈ target →
          (∀ E ∈ picked, i ∈ E ↔ j ∈ E) → j ∈ D → i ∈ D) := by
  classical
  let cost (D : Finset (Fin names)) := ∑ i ∈ D, i.val
  let possible (size : Nat) :=
    ∃ completion, Relaxation targetSize weight completion ∧ (∀ D ∈ picked, completion D) ∧
      ∃ D ⊆ target, D.Nonempty ∧ completion D ∧ cost D = size
  have existsPossible : ∃ size, possible size := by
    obtain ⟨D, subset, nonempty, member⟩ := valid.hits target card
    exact ⟨cost D, deletion, valid, known, D, subset, nonempty, member, rfl⟩
  obtain ⟨completion, compatible, committed, D, subset, nonempty, member, least⟩ :=
    Nat.find_spec existsPossible
  refine ⟨completion, compatible, committed, D, subset, nonempty, member, ?_⟩
  intro i j order sameWeight inTargetI inTargetJ sameMembership inD
  by_contra missing
  let permutation := Equiv.swap i j
  let nextDeletion := D.map permutation.symm.toEmbedding
  let nextFamily := relabel permutation completion
  have preserves (k : Fin names) : weight (permutation k) = weight k := by
    by_cases left : k = i
    · subst k
      simp [permutation, sameWeight]
    by_cases right : k = j
    · subst k
      simp [permutation, sameWeight]
    · simp [permutation, Equiv.swap_apply_of_ne_of_ne left right]
  have nextValid : Relaxation targetSize weight nextFamily := relabel_valid compatible permutation preserves
  have nextKnown (E : Finset (Fin names)) (hE : E ∈ picked) : nextFamily E := by
    change completion (E.map permutation.toEmbedding)
    rw [map_swap_fixed E (sameMembership E hE)]
    exact committed E hE
  have targetFixed : target.map permutation.toEmbedding = target :=
    map_swap_fixed target ⟨fun _ => inTargetJ, fun _ => inTargetI⟩
  have nextSubset : nextDeletion ⊆ target :=
    Finset.map_symm_subset.mpr (by simpa only [targetFixed] using subset)
  have nextMember : nextFamily nextDeletion := by
    simpa only [nextFamily, nextDeletion, relabel, map_inverse] using member
  have nextPossible : possible (cost nextDeletion) :=
    ⟨nextFamily, nextValid, nextKnown, nextDeletion, nextSubset,
      Finset.map_nonempty.mpr nonempty, nextMember, rfl⟩
  have smaller : cost nextDeletion < cost D := by
    have notErased : i ∉ D.erase j := fun h => missing (Finset.mem_of_mem_erase h)
    have recombine := Finset.sum_erase_add D (fun k : Fin names => k.val) inD
    change i.val < j.val at order
    simp only [cost, nextDeletion, permutation, Equiv.symm_swap, map_swap_replace D missing inD,
      Finset.sum_insert notErased]
    omega
  exact (not_le_of_gt (smaller.trans_eq least)) (Nat.find_min' existsPossible nextPossible)

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion

import Minerva.Verification.VersionVectorCheckpoint

/-!
# Private plans do not prove minimum price

Site two is exceptional. Owners zero and one block complementary
scenarios. Owner two blocks both for one more than either alone.
-/

namespace Minerva.Verification.VersionVectorCheckpointExamples

open Lupum.Order.Checkpoint Minerva.Verification.VersionVectorCheckpoint

private def roots (a : Fin 3) : Finset (Fin 5 × Fin 5) :=
  if a = 0 then {(1,3)} else if a = 1 then {(0,2)} else {(0,1)}

private def F := replay (fun v => v ≠ 2) ∘ roots

private def price (k : ℕ) (a : Fin 3) := if a = 2 then k + 1 else k

private theorem via_two : Path (joint F {0}) 0 4 2 := by
  refine .cons (y := 2) (by decide) ?_ (.cons (by decide) ?_ (.nil _)) <;>
    simp [joint, F, replay, clear_markers, roots, Covers]

private theorem direct : Path (joint F {1}) 0 4 1 := by
  refine .cons (by decide) ?_ (.nil _)
  simp [joint, F, replay, clear_markers, roots, Covers]

private theorem pair_refuses : Refuses (joint F {0,1}) 0 4 2 := by
  refine refuses_iff_potential.mpr ⟨fun i => min i.val 3, rfl, rfl, ?_⟩
  intro i j lt ok
  simp [joint, F, replay, clear_markers, roots, Covers] at ok
  dsimp only
  omega

private theorem shared_refuses : Refuses (joint F {2}) 0 4 2 := by
  refine refuses_iff_potential.mpr ⟨fun i => if i = 0 then 0 else 3, rfl, rfl, ?_⟩
  intro i j lt ok
  simp [joint, F, replay, clear_markers, roots, Covers] at ok
  dsimp only
  split_ifs <;> omega

/-- Buying both private owners pays at least the target. Omitting either
while skipping the shared owner leaves a concrete surviving plan. -/
private theorem lower (k : ℕ) (hk : 1 ≤ k) :
    PriceBound F (price k) 0 4 2 {2,0,1} ∅ (k + 1) := by
  refine .split (by decide) (.split (by decide) ?_ (.split (a := 1) (A := ∅) (by decide) ?_ ?_)) ?_
  · exact .survives (by decide : 1 ≤ 2) (by simpa using direct)
  · exact .survives (by decide : 2 ≤ 2) (by simpa using via_two)
  · rw [show k + 1 - price k 0 - price k 1 = 0 by simp [price]; omega]
    exact .paid
  · simp only [price, ↓reduceIte, Nat.sub_self]
    exact .paid

theorem private_pair_overpays (k : ℕ) (hk : 2 ≤ k) :
    Refuses (joint F {0,1}) 0 4 2 ∧
    Path (joint F {0}) 0 4 2 ∧ Path (joint F {1}) 0 4 1 ∧
    Cheapest F (price k) 0 4 2 {2,0,1} {2} ∧
    (∑ a ∈ ({2} : Finset (Fin 3)), price k a) < ∑ a ∈ ({0,1} : Finset (Fin 3)), price k a := by
  refine ⟨pair_refuses, via_two, direct, cheapest_iff.mpr
    ⟨by decide, refuses_iff_potential.mp shared_refuses, ?_⟩, ?_⟩
  · rw [Finset.sum_singleton]
    exact lower k (by omega)
  · simp [price]
    omega

end Minerva.Verification.VersionVectorCheckpointExamples

/-- info: 'Minerva.Verification.VersionVectorCheckpointExamples.private_pair_overpays' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpointExamples.private_pair_overpays

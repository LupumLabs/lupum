import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionReplay

/-! The three-name producer fixture selects targets 2 and 1 in preorder. -/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion

private def target (i : Nat) : Option Nat := [3, 5, 6][i]?

private def weight (i : Fin 3) : ZMod 6 := if i = 0 then 0 else 3

private theorem targetValid {index mask : Nat} (found : target index = some mask) :
    (decodeMask (names := 3) mask).card = 2 := by
  have member : mask ∈ [3, 5, 6] := List.mem_of_getElem? found
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> decide +kernel

-- The chunk has low digits 2 and 1 and a leading sentinel of 1.
private theorem threeNameReplayAccepted : check target 3 weight [14] = true := by
  checked_deletion_replay

private theorem noThreeNameRelaxation {deletion : Finset (Fin 3) → Prop}
    (valid : Relaxation 2 weight deletion) : False := by
  have axes : UpperHalvesSpec 3 := by decide +kernel
  exact check_sound axes (fun {_ _} found => targetValid found) threeNameReplayAccepted valid

/--
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (substring := true) in
#print axioms noThreeNameRelaxation

example : check target 256 weight [14] = false := by decide +kernel

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion

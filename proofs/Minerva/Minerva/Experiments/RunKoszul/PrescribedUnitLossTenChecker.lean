import Minerva.Experiments.RunKoszul.PrescribedUnitLossTenTargets
import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionChecker

/-!
# Certificate replay for the ten-name deletion relaxation

The six-name targets are numbered in increasing mask order. Each chunk
holds at most 256 one-byte target indices.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion

/-- Pack the empty mask and all masks whose weight sum is one, two, three or four. -/
abbrev allowedBoard := Deletion.allowedBoard (names := 10)

/-- A bit in the fast table agrees with the deletion-weight test. -/
theorem allowedBoard_spec (weight : Fin 10 → ZMod 6) {mask : Nat} (bound : mask < 2 ^ 10) :
    (allowedBoard weight).testBit mask = allowed weight mask := Deletion.allowedBoard_spec weight bound

/-- A bitboard over all nonempty submasks of `target` on ten names. -/
abbrev nonemptySubmaskBoard := Deletion.nonemptySubmaskBoard 10

/-- Every nonempty submask of a target survives in its bitboard. -/
theorem nonemptySubmaskBoard_mem {target mask : Nat} (positive : mask ≠ 0)
    (bound : mask < 2 ^ 10) (included : mask &&& target = mask) :
    (nonemptySubmaskBoard target).testBit mask = true :=
  Deletion.nonemptySubmaskBoard_mem positive bound included

/-- Some compatible relaxation has a hit that is left packed among swappable names. -/
theorem exists_canonical_hit {weight : Fin 10 → ZMod 6} {deletion : Finset (Fin 10) → Prop}
    (valid : Relaxation weight deletion) (picked : List (Finset (Fin 10)))
    (known : ∀ D ∈ picked, deletion D) (target : Finset (Fin 10)) (card : target.card = 6) :
    ∃ completion, Relaxation weight completion ∧ (∀ D ∈ picked, completion D) ∧
      ∃ D ⊆ target, D.Nonempty ∧ completion D ∧
        (∀ i j : Fin 10, i < j → weight i = weight j → i ∈ target → j ∈ target →
          (∀ E ∈ picked, i ∈ E ↔ j ∈ E) → j ∈ D → i ∈ D) :=
  Deletion.exists_canonical_hit valid picked known target card

/-- The trace uses one-byte target indices and a high byte of one. -/
abbrev Trace := Deletion.Trace

/-- The previously chosen deletions and the viable bitboard of a pending branch. -/
abbrev ReplayState := Deletion.ReplayState

namespace ReplayState

export Deletion.ReplayState (mk picked board)

end ReplayState

/-- Replay one nonempty chunk. -/
abbrev replayChunk := Deletion.replayChunk (names := 10) targetAt 256

/-- The initial stack contains the unconstrained root branch. -/
abbrev replayStart := Deletion.replayStart (names := 10)

/-- Accept a complete refutation of the relaxation for the given weights. -/
abbrev check := Deletion.check (names := 10) targetAt 256

/-- Equality proofs of replay chunks establish acceptance. -/
theorem check_of_finished_replay {weight : Fin 10 → ZMod 6} {trace : Trace}
    (accepted : trace.foldlM (replayChunk weight) (replayStart weight) = some []) :
    check weight trace = true :=
  Deletion.check_of_finished_replay accepted

private theorem axisBitboardsCorrect : Deletion.UpperHalvesSpec 10 := by decide +kernel

/-- A certificate accepted by `check` excludes every family satisfying the relaxation. -/
theorem check_sound {weight : Fin 10 → ZMod 6} {trace : Trace}
    (accepted : check weight trace = true) {deletion : Finset (Fin 10) → Prop}
    (valid : Relaxation weight deletion) : False :=
  Deletion.check_sound axisBitboardsCorrect (fun {_ _} found => targetAt_valid found) accepted valid

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.allowedBoard_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.allowedBoard_spec

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.nonemptySubmaskBoard_mem' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.nonemptySubmaskBoard_mem

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.exists_canonical_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.exists_canonical_hit

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.check_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.check_sound

import Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenTargets
import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionChecker

/-!
# Certificate replay for the eleven-name deletion relaxation

The seven-name targets are numbered in increasing mask order. Each chunk
holds at most 256 two-byte target indices.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

/-- The trace uses two-byte target indices and a leading base-65536 digit of one. -/
abbrev Trace := Deletion.Trace

/-- Accept a complete refutation of the relaxation for the given weights. -/
abbrev check := Deletion.check (names := 11) targetAt 65536

private theorem axisBitboardsCorrect : Deletion.UpperHalvesSpec 11 := by decide +kernel

/-- A certificate accepted by `check` excludes every family satisfying the relaxation. -/
theorem check_sound {weight : Fin 11 → ZMod 6} {trace : Trace}
    (accepted : check weight trace = true) {deletion : Finset (Fin 11) → Prop}
    (valid : Relaxation weight deletion) : False :=
  Deletion.check_sound axisBitboardsCorrect (fun {_ _} found => targetAt_valid found) accepted valid

-- An index beyond the one-byte range still names a valid decision.
example : check (fun _ => 0) [0x10149] = true := by decide +kernel

-- Reject out-of-range targets, missing sentinels, unused tail and pending branches.
example : check (fun _ => 0) [0x1014a] = false := by decide +kernel

example : check (fun _ => 0) [0x149] = false := by decide +kernel

example : check (fun _ => 0) [0x20000] = false := by decide +kernel

example : check (fun _ => 0) [0x10149, 0x10000] = false := by decide +kernel

example : check (fun _ => 2) [0x10149] = false := by decide +kernel

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion.check_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion.check_sound

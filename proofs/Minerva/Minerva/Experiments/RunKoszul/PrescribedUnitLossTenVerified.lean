import Minerva.Experiments.RunKoszul.PrescribedUnitLossTenCertificateData
import Minerva.Experiments.RunKoszul.PrescribedUnitLossTenChecker
import Minerva.Experiments.RunKoszul.PrescribedUnitLossTenProfiles
import Mathlib.Tactic.FinCases
import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionReplay

/-!
# Verified certificates for every ten-name weight profile

The data module supplies raw weight keys and traces. The keys must match the
canonical profile list exactly, and each trace must replay against its key.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion

private def keysMatch (entries : List (List Nat × Trace)) : Bool :=
  entries.map Prod.fst == profiles.map (List.map ZMod.val)

private def checkEntry (entry : List Nat × Trace) : Bool :=
  check (profileWeight (entry.1.map fun n : Nat => (n : ZMod 6))) entry.2

private def checkCorpus (entries : List (List Nat × Trace)) : Bool :=
  keysMatch entries && entries.all checkEntry

private theorem exclusion_of_corpus {entries : List (List Nat × Trace)}
    (checked : checkCorpus entries = true) :
    ∀ p ∈ profiles, ∀ D, ¬ Relaxation (profileWeight p) D := by
  obtain ⟨keys, traces⟩ := Bool.and_eq_true_iff.mp checked
  have matched : entries.map Prod.fst = profiles.map (List.map ZMod.val) := beq_iff_eq.mp keys
  intro p inProfiles D valid
  have keyMember : p.map ZMod.val ∈ entries.map Prod.fst :=
    matched ▸ List.mem_map_of_mem inProfiles
  obtain ⟨entry, inEntries, entryKey⟩ := List.mem_map.mp keyMember
  have accepted := List.all_eq_true.mp traces entry inEntries
  have decoded : entry.1.map (fun n : Nat => (n : ZMod 6)) = p := by
    rw [entryKey, List.map_map]
    simp [Function.comp_def]
  unfold checkEntry at accepted
  rw [decoded] at accepted
  exact check_sound accepted valid

private theorem entryCount : tenNameCertificateData.length = 31 := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem entries_checked (i : Fin 31) :
    checkEntry (tenNameCertificateData[i.val]!) = true := by
  fin_cases i <;> unfold checkEntry <;>
    change Deletion.check targetAt 256 _ _ = true <;> checked_deletion_replay

private theorem corpus_checked : checkCorpus tenNameCertificateData = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro entry present
  obtain ⟨i, bound, found⟩ := List.mem_iff_getElem.mp present
  have checkAt := entries_checked ⟨i, entryCount ▸ bound⟩
  change checkEntry tenNameCertificateData[i]! = true at checkAt
  rwa [getElem!_pos tenNameCertificateData i bound, found] at checkAt

/-- Each weight profile allowed by the ten-name count bounds has no deletion family. -/
theorem profiles_excluded : ∀ p ∈ profiles, ∀ D, ¬ Relaxation (profileWeight p) D :=
  exclusion_of_corpus corpus_checked

example : keysMatch tenNameCertificateData.tail = false := by decide +kernel

example : keysMatch (tenNameCertificateData[1]! :: tenNameCertificateData.tail) = false := by
  decide +kernel

example : keysMatch (([8, 2, 2, 2, 2, 2, 3, 3, 3, 3], tenNameCertificateData[0]!.2) ::
    tenNameCertificateData.tail) = false := by decide +kernel

example : check (fun _ => 0) [0x100] = true := by decide +kernel

example : check (fun _ => 0) [0x1ff] = false := by decide +kernel

example : check (fun _ => 0) [0x10000] = false := by decide +kernel

example : check (fun _ => 2) [0x100] = false := by decide +kernel

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.profiles_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.TenDeletion.profiles_excluded

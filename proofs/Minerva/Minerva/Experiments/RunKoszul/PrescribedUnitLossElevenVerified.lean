import Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenProfiles
import Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenReplay8

/-!
# Verified certificates for every zero-free eleven-name profile

The replay modules form an import chain so Lake runs the expensive kernel
checks in sequence. The raw keys must match the canonical profile list exactly
so the verdicts cover every profile with the required counts and are bound to
the weights used in replay.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

private def keysMatch (entries : List (List Nat × Trace)) : Bool :=
  entries.map Prod.fst == profiles.map (List.map ZMod.val)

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
  have decoded : (fun i : Fin 11 => ((entry.1[i.val]?).getD 0 : ZMod 6)) =
      profileWeight p := by
    funext i
    rw [entryKey]
    simp only [profileWeight, List.getElem?_map]
    cases p[i.val]? <;> simp
  unfold checkEntry at accepted
  rw [decoded] at accepted
  exact check_sound accepted valid

private theorem entryCount : elevenNameCertificateData.length = 59 := by decide

private theorem entries_checked (i : Nat) (bound : i < 59) :
    checkEntry elevenNameCertificateData[i]! = true := by
  by_cases first : i < 8
  · exact checked_entries_1 ⟨i, first⟩
  by_cases second : i < 15
  · simpa only [show 8 + (i - 8) = i by omega] using checked_entries_2 ⟨i - 8, by omega⟩
  by_cases third : i < 22
  · simpa only [show 15 + (i - 15) = i by omega] using checked_entries_3 ⟨i - 15, by omega⟩
  by_cases fourth : i < 29
  · simpa only [show 22 + (i - 22) = i by omega] using checked_entries_4 ⟨i - 22, by omega⟩
  by_cases fifth : i < 41
  · simpa only [show 29 + (i - 29) = i by omega] using checked_entries_5 ⟨i - 29, by omega⟩
  by_cases sixth : i < 47
  · simpa only [show 41 + (i - 41) = i by omega] using checked_entries_6 ⟨i - 41, by omega⟩
  by_cases seventh : i < 53
  · simpa only [show 47 + (i - 47) = i by omega] using checked_entries_7 ⟨i - 47, by omega⟩
  · simpa only [show 53 + (i - 53) = i by omega] using checked_entries_8 ⟨i - 53, by omega⟩

private theorem corpus_checked : checkCorpus elevenNameCertificateData = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
  intro entry present
  obtain ⟨i, bound, found⟩ := List.mem_iff_getElem.mp present
  have checkAt := entries_checked i (entryCount ▸ bound)
  rwa [getElem!_pos elevenNameCertificateData i bound, found] at checkAt

/-- No zero-free eleven-name profile admitted by the count bounds has a deletion family. -/
theorem profiles_excluded : ∀ p ∈ profiles, ∀ D, ¬ Relaxation (profileWeight p) D :=
  exclusion_of_corpus corpus_checked

example : keysMatch elevenNameCertificateData.tail = false := by decide +kernel

example : keysMatch (elevenNameCertificateData[1]! :: elevenNameCertificateData.tail) = false := by
  decide +kernel

-- A raw residue changed from two to eight must fail, even though replay casts it to the same weight.
example : keysMatch ((8 :: elevenNameCertificateData[0]!.1.tail,
    elevenNameCertificateData[0]!.2) :: elevenNameCertificateData.tail) = false := by
  decide +kernel

example : checkEntry (elevenNameCertificateData[0]!.1, []) = false := by decide +kernel

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion.profiles_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ElevenDeletion.profiles_excluded

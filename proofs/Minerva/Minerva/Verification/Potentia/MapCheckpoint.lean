import Minerva.Transition.CheckpointReplay
import Minerva.Verification.Potentia.MapCutLift

/-! Inherited checkpoint reads at the source cuts of generated reindexing and
mapping returns. The checkpoint model is supplied by the caller. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result potentia nerve path_mapping
open Minerva.Transition.CheckpointReplay

/-- Replay inside the returned slice starts at the checkpoint reached at its
absolute left boundary. Local cost is measured from that boundary. -/
theorem NerveReindexWitness.replay_boundary {T State : Type}
    {V A POINTS SELECTED CAP : Std.Usize}
    {input : Nerve T V A POINTS CAP} {simplex : affectus.simplex.SimplexMap SELECTED POINTS}
    {output : Nerve T V A SELECTED CAP} (trim : NerveReindexWitness input simplex output)
    (step : State → Std.Usize → State × Nat) (entry : State)
    (cut : Nat) (bound : cut ≤ output.path.length.val) :
    let begin := (nerveSelectedCut input.cuts simplex.images 0).val
    let inherited := boundary step entry (storedPathWord input.path) begin
    let absolute := boundary step entry (storedPathWord input.path) (begin + cut)
    boundary step inherited.1 (storedPathWord output.path) cut =
      (absolute.1, absolute.2 - inherited.2) := by
  dsimp only
  rw [trim.word]
  exact boundary_trim step entry (storedPathWord input.path) (trim.length ▸ bound)

/-- The returned mapped cut is the exact image of the selected source cut.
Its source checkpoint and local cost agree with the original run at that
selection, even when several selections have the same mapped coordinate. -/
theorem map_nerve_reindexed_checkpoint {T U State : Type}
    {V A W B IMAGE POINTS SELECTED INPUT OUTPUT : Std.Usize}
    (map : PathMap T U V A W B IMAGE) (mapValid : PathMapWitness map)
    (targetValid : QuiverValid map.target) (input : Nerve T V A POINTS INPUT)
    (inputValid : StoredNerveValid input) (aligned : input.path.quiv = map.source)
    (simplex : affectus.simplex.SimplexMap SELECTED POINTS) (simplexValid : SimplexMapValid simplex)
    (selected : Nerve T V A SELECTED INPUT) (selectedRun : Nerve.reindex input simplex = ok selected)
    (mapped : Nerve U W B SELECTED OUTPUT) (guard : Bool)
    (mappedRun : PathMap.map_nerve_checked OUTPUT map selected guard = ok (.Ok mapped))
    (step : State → Std.Usize → State × Nat) (entry : State)
    (i : Nat) (bound : i < SELECTED.val) :
    let begin := (nerveSelectedCut input.cuts simplex.images 0).val
    let inherited := boundary step entry (storedPathWord input.path) begin
    let absolute := boundary step entry (storedPathWord input.path)
      (nerveSelectedCut input.cuts simplex.images i).val
    let localCut := (nerveCut selected.cuts i).val
    boundary step inherited.1 (storedPathWord selected.path) localCut =
        (absolute.1, absolute.2 - inherited.2) ∧
      ExactCutLift map.substitution selected.path mapped.path localCut (nerveCut mapped.cuts i).val := by
  have trim := nerve_reindex_success input inputValid simplex simplexValid selected selectedRun
  have mappedWitness := (map_nerve_success map mapValid targetValid selected trim.valid
    (trim.carrier.trans aligned) guard mapped mappedRun).2
  have ordered := inputValid.cuts.monotone
    (simplexImage_monotone simplex simplexValid (Nat.zero_le i) bound)
    (simplexValid.imageBound i bound)
  change (nerveSelectedCut input.cuts simplex.images 0).val ≤
    (nerveSelectedCut input.cuts simplex.images i).val at ordered
  have rebased : (nerveSelectedCut input.cuts simplex.images 0).val + (nerveCut selected.cuts i).val =
      (nerveSelectedCut input.cuts simplex.images i).val := by
    rw [trim.cuts i bound, Nat.add_sub_of_le ordered]
  have replay := trim.replay_boundary step entry _ (trim.valid.cuts.bounded i bound)
  dsimp only at replay ⊢
  rw [rebased] at replay
  exact ⟨replay, mappedWitness.selectedCutLift mapValid trim.valid i bound⟩

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.NerveReindexWitness.replay_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveReindexWitness.replay_boundary

/-- info: 'Minerva.Verification.Potentia.map_nerve_reindexed_checkpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.map_nerve_reindexed_checkpoint

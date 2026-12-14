import Minerva.Verification.PetriAssembly
import Minerva.Petri.Alignment

/-!
# Generated row accumulation implements place alignment

The embedding comes from the actual Rust place-map check. The returned mutable
rows from `add_rows` equal their original rows plus the zero-extended local
contributions at every global coordinate. Success requires the existing shape
and overflow premises. This does not certify the complete assembly constructor.
-/

namespace Minerva.Verification.PetriAlignment

open Aeneas Aeneas.Std Result
open minerva.metis.petri.assembly
open Minerva.Petri Minerva.Verification.PetriAssembly

theorem rows_aligned (sourcePre sourcePost : Slice Std.U64) (map : Slice Std.Usize)
    (pre post currentPre currentPost : Slice Std.U64)
    (place : Fin map.val.length ↪ Fin pre.val.length)
    (coordinates : ∀ i, (place i).val = (placeAt map i.val).val)
    (written : RowPrefix sourcePre sourcePost map pre post currentPre currentPost map.val.length)
    (p : Fin pre.val.length) :
    (cell currentPre 0#u64 p.val).val = (cell pre 0#u64 p.val).val +
      extendRow place (fun q => (cell sourcePre 0#u64 q.val).val) p ∧
    (cell currentPost 0#u64 p.val).val = (cell post 0#u64 p.val).val +
      extendRow place (fun q => (cell sourcePost 0#u64 q.val).val) p := by
  by_cases inside : ∃ q, place q = p
  · obtain ⟨q, rfl⟩ := inside
    simpa only [extendRow_at, coordinates, rowSum] using written.placed q.val q.isLt
  · have outside : ∀ q, place q ≠ p := by simpa using inside
    have untouched : ∀ i, i < map.val.length → (placeAt map i).val ≠ p.val := by
      intro i hi equal
      apply outside ⟨i, hi⟩
      apply Fin.ext
      exact (coordinates ⟨i, hi⟩).trans equal
    obtain ⟨preEq, postEq⟩ := written.untouched p.val untouched
    simp only [extendRow_outside place _ p outside, Nat.add_zero, preEq, postEq, and_self]

/-- The generated successful calls supply both the map and the complete row equation. -/
theorem add_rows_aligned (sourcePre sourcePost : Slice Std.U64) (map : Slice Std.Usize)
    (pre post : Slice Std.U64) (component event : Std.Usize)
    (accepted : check_place_map component (Slice.len sourcePre) map (Slice.len pre) = ok (.Ok ()))
    (sourceWidth : sourcePost.val.length = sourcePre.val.length)
    (postWidth : post.val.length = pre.val.length)
    (fits : RowsFit sourcePre sourcePost map pre post) :
    ∃ (place : Fin map.val.length ↪ Fin pre.val.length) (currentPre currentPost : Slice Std.U64),
      (∀ i, (place i).val = (placeAt map i.val).val) ∧
      add_rows map sourcePre sourcePost pre post event = ok (.Ok (), currentPre, currentPost) ∧
      currentPre.val.length = pre.val.length ∧ currentPost.val.length = post.val.length ∧
      ∀ p : Fin pre.val.length,
        (cell currentPre 0#u64 p.val).val = (cell pre 0#u64 p.val).val +
          extendRow place (fun q => (cell sourcePre 0#u64 q.val).val) p ∧
        (cell currentPost 0#u64 p.val).val = (cell post 0#u64 p.val).val +
          extendRow place (fun q => (cell sourcePost 0#u64 q.val).val) p := by
  obtain ⟨place, coordinates⟩ := place_map_embedding component (Slice.len sourcePre) map
    (Slice.len pre) accepted
  have valid := (place_map_success_iff component (Slice.len sourcePre) map (Slice.len pre)).mp accepted
  obtain ⟨currentPre, currentPost, equation, written⟩ :=
    add_rows_success sourcePre sourcePost map pre post event valid sourceWidth postWidth fits
  exact ⟨place, currentPre, currentPost, coordinates, equation, written.preWidth, written.postWidth,
    rows_aligned sourcePre sourcePost map pre post currentPre currentPost place coordinates written⟩

end Minerva.Verification.PetriAlignment

/-- info: 'Minerva.Verification.PetriAlignment.rows_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAlignment.rows_aligned
/-- info: 'Minerva.Verification.PetriAlignment.add_rows_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAlignment.add_rows_aligned

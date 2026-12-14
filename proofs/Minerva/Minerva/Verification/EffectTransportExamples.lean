import Minerva.Verification.EffectTransport
import Minerva.Verification.DotFunCausalMergeExamples

open Aeneas Aeneas.Std Result

noncomputable section

namespace Minerva.Verification.EffectTransport.Controls

open DotFunCausalMerge DotFunCausalMergeExamples PeerRelativeDelivery

local instance : LinearOrder Dot := dotOrder

private def genesis : Frame Std.U8 := (empty, noContext)
private def deleted : Frame Std.U8 := (empty, removed)
private def live : Frame Std.U8 := (first, removed)

private theorem seen_valid : Station.WholeCanonical removed := by
  simp [Station.WholeCanonical, Station.RowsOrdered, Station.Canonical, Station.Ordered, removed]
  exact ⟨1, (Station.counter_mem_denote 1#u64 _ (by decide)).mpr (Or.inl (by decide))⟩

private theorem genesis_valid : Valid genesis :=
  ⟨empty_canonical, by simp [genesis, Station.WholeCanonical, Station.RowsOrdered, noContext],
    fun _ h => by contradiction⟩

private theorem deleted_valid : Valid deleted :=
  ⟨empty_canonical, seen_valid, fun _ h => by contradiction⟩

private theorem live_valid : Valid live := by
  refine ⟨first_canonical, seen_valid, fun d found => ?_⟩
  by_cases same : d = one
  · subst d; exact removed_one
  · simp [live, first, DotFunCausalMergeEntries.read, same] at found

private def visible (s : Frame Std.U8) := (stateOf s.1 s.2 one).visible

private theorem stale_then_cover {s : Frame Std.U8} (valid : Valid s) :
    ∃ frames, trace core.clone.CloneU8 s [live, deleted] = ok frames ∧
      frames.map visible = [((stateOf s.1 s.2 one).merge .offer).visible, false] := by
  obtain ⟨next, step, hv, offer⟩ := delivery core.clone.CloneU8 clone_u8_normal valid live_valid
  obtain ⟨last, finish, _, cover⟩ := delivery core.clone.CloneU8 clone_u8_normal hv deleted_valid
  refine ⟨[next, last], by simp only [trace, step, finish, bind_tc_ok], ?_⟩
  simp only [List.map_cons, List.map_nil, visible, offer, cover]
  rfl

/-- Equal initial and final displays hide a resurrection at the middle read.
Using the already joined context on the fresh path makes the opposite error. -/
theorem final_display_misses_resurrection :
    visible genesis = visible deleted ∧
    (∃ frames, trace core.clone.CloneU8 genesis [live, deleted] = ok frames ∧
      frames.map visible = [true, false]) ∧
    (∃ frames, trace core.clone.CloneU8 deleted [live, deleted] = ok frames ∧
      frames.map visible = [false, false]) :=
  ⟨rfl, stale_then_cover genesis_valid, stale_then_cover deleted_valid⟩

private def forgetTag (_ : Dot) (_ : Std.U8) : Unit := ()

private def selected (s : Frame Std.U8) : Bool :=
  decide (DotFunCausalMergeEntries.read one s.1.entries.entries = some 7#u8)

/-- Alternative immutable worlds, never a join of incompatible bindings.
The same accepted predicate is the only record available to the decoder. -/
theorem predicate_does_not_descend :
    ¬ ∃ decode : Frame Unit → Bool, ∀ s : Frame Std.U8, Valid s →
      decode (project forgetTag s) = selected s := by
  rintro ⟨decode, exact⟩
  have other : Valid (conflict, removed) := by
    refine ⟨conflict_canonical, seen_valid, fun d found => ?_⟩
    by_cases same : d = one
    · subst d; exact removed_one
    · simp [conflict, DotFunCausalMergeEntries.read, same] at found
  have same : project forgetTag live = project forgetTag (conflict, removed) := rfl
  have wrong : true = false :=
    (exact live live_valid).symm.trans ((congrArg decode same).trans (exact _ other))
  contradiction

end Minerva.Verification.EffectTransport.Controls

/-- info: 'Minerva.Verification.EffectTransport.Controls.final_display_misses_resurrection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EffectTransport.Controls.final_display_misses_resurrection

/-- info: 'Minerva.Verification.EffectTransport.Controls.predicate_does_not_descend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EffectTransport.Controls.predicate_does_not_descend

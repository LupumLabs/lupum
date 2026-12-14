import Minerva.Experiments.OfflineHandoff

namespace Minerva.Experiments.OfflineHandoff.Controls

private def removeA : Decision Unit Unit Bool := ⟨(), (), {false}⟩
private def removeB : Decision Unit Unit Bool := ⟨(), (), {true}⟩

/-- An expired removal still suppresses a delayed original. -/
theorem expired_removal :
    let a := image 0 [removeA]
    let b := image 0 [removeB]
    a.journal = b.journal ∧ a.journal.lookup 0 () = .expired ∧
    a.visible ∅ ∅ = b.visible ∅ ∅ ∧
    a.visible {false} ∅ = ∅ ∧ b.visible {false} ∅ = {false} := by decide

/-- Equal spent counts, total removals and every future display still fail
to identify the body at slot zero after the two publications trade places. -/
theorem swapped_publications :
    let a := [removeA, removeB]
    let b := [removeB, removeA]
    image 0 a = image 0 b ∧ included a 0 removeA.body = true ∧
      included b 0 removeA.body = false := by
  refine ⟨Image.ext rfl ?_, by decide⟩
  ext d
  cases d <;> decide

/-- Replacing a covered base with one of the same cardinality can lose the
only copy of a removal. The retry journal survives unchanged. -/
theorem same_size_restore :
    let full := image 0 [removeA]
    let packet := transfer {false} full
    let restored := applyPacket {true} packet
    let expected := applyFull {true} full
    restored.journal = expected.journal ∧ restored.visible {false} ∅ = {false} ∧
      expected.visible {false} ∅ = ∅ := by decide

/-- Losing a base fact disjoint from this transfer is harmless for this
particular comparison. It cannot justify a uniform recovery policy. -/
theorem incidental_loss :
    let full := image 0 [removeA]
    applyPacket ∅ (transfer {true} full) = applyFull ∅ full ∧
    ¬ (∃ decode : Packet Unit Unit ({true} : Finset Bool) → Image Unit Unit Bool,
      ∀ s, decode (transfer {true} s) = applyFull ∅ s) := by
  refine ⟨by decide, ?_⟩
  rw [decoder_iff]
  simp

end Minerva.Experiments.OfflineHandoff.Controls

/-- info: 'Minerva.Experiments.OfflineHandoff.Controls.expired_removal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineHandoff.Controls.expired_removal

/-- info: 'Minerva.Experiments.OfflineHandoff.Controls.swapped_publications' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineHandoff.Controls.swapped_publications

/-- info: 'Minerva.Experiments.OfflineHandoff.Controls.same_size_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineHandoff.Controls.same_size_restore

/-- info: 'Minerva.Experiments.OfflineHandoff.Controls.incidental_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineHandoff.Controls.incidental_loss

import Minerva.Experiments.OfflineCustody

namespace Minerva.Experiments.OfflineCustody.Controls

open OfflineRetention OfflineHandoff

private abbrev Head := State Unit Bool Bool
private abbrev Input := Event Unit Bool Bool
private abbrev Edit := Decision Unit Bool Bool

private def a : Edit := ⟨(), false, {false}⟩
private def b : Edit := ⟨(), true, {true}⟩

private def start : Head := .writing (encode 1 [])
private def live : Head := step 1 start (.accept 0 a)
private def frozen : Head := step 1 live .seal

/-- The seal spends no ordinal. Restoring the pre-seal checkpoint lets the
paused writer mint precisely the decision its successor must refuse. -/
theorem spent_does_not_fence :
    live.owner.journal.spent = frozen.owner.journal.spent ∧
    live.mark < frozen.mark ∧
    (step 1 live (.accept 1 b)).owner.journal.lookup 1 () = .replay true ∧
    (step 1 frozen (.accept 1 b)).owner.journal.lookup 1 () = .absent := by decide

/-- Alternative branches from the same parent are outside the rollback
theorem. Equal marks and equal roles do not select the winning binding. -/
theorem fork_defeats_mark :
    let rival := step 1 start (.accept 0 b)
    live.mark = rival.mark ∧ live.role = rival.role ∧
      live.owner.journal.lookup 0 () = .replay false ∧
      rival.owner.journal.lookup 0 () = .replay true := by decide

/-- A copy can be lost before persistence. Replaying the old install request
cannot promote volatile bytes. A new complete transfer survives two crashes. -/
theorem crash_cuts :
    let staged := step 1 frozen (.stage frozen.owner)
    let lost := step 1 staged .crash
    step 1 lost .install = frozen ∧
      ([.stage frozen.owner, .persist, .crash, .install, .crash] : List Input).foldl
        (step 1) lost = .installed frozen.owner := by decide

/-- Every retry and every future display agrees, yet the two manifests
disagree at the expired ordinals. A later exact copy can still take over. -/
theorem wrong_manifest_then_repair :
    let src := encode 0 [a, b]
    let other := encode 0 [b, a]
    let bad : Head := .copied src other
    src.restore = other.restore ∧ step 0 bad .install = bad ∧
      ([.install, .stage src, .persist, .install] : List Input).foldl
        (step 0) bad = .installed src := by
  refine ⟨Image.ext rfl ?_, by decide⟩
  ext d
  cases d <;> decide

/-- A body-only comparison would allow a still-eligible receipt to change.
Once the receipt expires the two archives genuinely agree. -/
theorem receipt_horizon_changes_installability :
    let other : Edit := { a with receipt := true }
    let copy (width : Nat) : Head := .copied (encode width [a]) (encode width [other])
    (copy 1).owner.bodies = (encode 1 [other]).bodies ∧
    step 1 (copy 1) .install = copy 1 ∧
    step 0 (copy 0) .install = .installed (encode 0 [a]) := by decide

end Minerva.Experiments.OfflineCustody.Controls

/-- info: 'Minerva.Experiments.OfflineCustody.Controls.spent_does_not_fence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.Controls.spent_does_not_fence

/-- info: 'Minerva.Experiments.OfflineCustody.Controls.fork_defeats_mark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.Controls.fork_defeats_mark

/-- info: 'Minerva.Experiments.OfflineCustody.Controls.crash_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.Controls.crash_cuts

/-- info: 'Minerva.Experiments.OfflineCustody.Controls.wrong_manifest_then_repair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.Controls.wrong_manifest_then_repair

/-- info: 'Minerva.Experiments.OfflineCustody.Controls.receipt_horizon_changes_installability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.Controls.receipt_horizon_changes_installability

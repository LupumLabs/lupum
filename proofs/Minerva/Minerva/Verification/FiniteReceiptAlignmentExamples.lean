import Minerva.Verification.FiniteReceiptAlignment
import Minerva.Verification.VavSequenceFamily.Model
import Vav.Indexed

/-! Finite controls using Vav's indexed input rows. The first field of each
middle identifies the issuer. The local middle selects a one- or two-slot row. -/

namespace Minerva.Verification.FiniteReceiptAlignment.Examples

private def arity (alternate : Bool) : Nat := if alternate then 2 else 1

private def Source : Fibres Bool where
  middle _ := Bool
  left _ alternate := Vav.Indexed.Env (arity alternate)
  right _ alternate := Fin (arity alternate)

private def Target : Fibres Bool where
  middle _ := Unit
  left _ _ := Vav.Indexed.Env 1
  right _ _ := Fin 1

private instance : DecidableEq Source.Middle := by
  change DecidableEq (Sigma fun _ : Bool => Bool)
  infer_instance

private instance : DecidableEq Target.Middle := by
  change DecidableEq (Sigma fun _ : Bool => Unit)
  infer_instance

private instance (m : Source.Middle) : DecidableEq (Source.Left m × Source.Right m) := by
  rcases m with ⟨_, alternate⟩
  cases alternate
  · exact inferInstanceAs (DecidableEq ((Bool × Unit) × Fin 1))
  · exact inferInstanceAs (DecidableEq ((Bool × Bool × Unit) × Fin 2))

private instance (m : Target.Middle) : DecidableEq (Target.Left m × Target.Right m) :=
  inferInstanceAs (DecidableEq ((Bool × Unit) × Fin 1))

private instance : DecidableEq Source.Triple := by
  change DecidableEq (Sigma fun m : Source.Middle => Source.Left m × Source.Right m)
  infer_instance

private instance : DecidableEq Target.Triple := by
  change DecidableEq (Sigma fun m : Target.Middle => Target.Left m × Target.Right m)
  infer_instance

private def firstSlot (alternate : Bool) : Fin (arity alternate) :=
  ⟨0, by cases alternate <;> decide⟩

private def contract : Transport Source Target where
  middle _ _ := ()
  left _ alternate inputs := (Vav.Indexed.lookup (firstSlot alternate) inputs, ())
  right _ _ _ := ⟨0, by decide⟩

private def issued (caller alternate : Bool) (bit : Bool := true) : Source.Triple :=
  match alternate with
  | false => ⟨⟨caller, false⟩, (bit, ()), firstSlot false⟩
  | true => ⟨⟨caller, true⟩, (bit, false, ()), firstSlot true⟩

private def shown (caller : Bool) (bit : Bool := true) : Target.Triple :=
  contract.mapTriple (issued caller false bit)

private def leftArm (r : Source.Triple) : Source.LeftRow := ⟨r.1, r.2.1⟩
private def rightArm (r : Source.Triple) : Source.RightRow := ⟨r.1, r.2.2⟩

private def experiment (left right : List Source.Triple)
    (sourceQualifies : Source.Triple → Bool := fun _ => true)
    (targetQualifies : Target.Triple → Bool := fun _ => true) : Experiment Source Target where
  source := ⟨left.map leftArm, right.map rightArm, sourceQualifies⟩
  transport := contract
  targetQualifies := targetQualifies

private def choose (s : Source.Triple) (t : Target.Triple) : Option Source.Triple :=
  if t = contract.mapTriple s then some s else none

private def independent : Experiment Source Target :=
  experiment [issued false true] [issued false false]

theorem independent_arm_lifts_rejected (select : Target.Triple → Option Source.Triple) :
    independent.forwardCheck = true ∧ independent.target.Eligible (shown false) ∧
      independent.check select = false := by
  have eligible := (independent.target.mem_join_iff (shown false)).mp (by decide)
  refine ⟨by decide, eligible, ?_⟩
  cases checked : independent.check select with
  | false => rfl
  | true =>
    obtain ⟨s, _, source, _⟩ := ((independent.check_iff select).mp checked).replay _ eligible
    have member := (independent.source.mem_join_iff s).mpr source
    change s ∈ ([] : List Source.Triple) at member
    cases member

private def spurious (bit : Bool) : Experiment Source Target :=
  experiment [issued false true bit, issued false false bit] [issued false false bit]

theorem common_witness_with_spurious_preimage :
    (issued false true).1 ≠ (issued false false).1 ∧
    contract.mapTriple (issued false true) = shown false ∧
    leftArm (issued false true) ∈ (spurious true).source.left ∧
    rightArm (issued false false) ∈ (spurious true).source.right ∧
    (spurious true).check (choose (issued false true)) = false ∧
    (spurious true).check (choose (issued false false)) = true :=
  ⟨by decide, rfl, .head _, .head _, by decide, by decide⟩

theorem vav_selected_replay (bit : Bool) :
    ∃ s, choose (issued false false bit) (shown false bit) = some s ∧ (spurious bit).source.Eligible s ∧
      (spurious bit).transport.mapTriple s = shown false bit ∧ s = issued false false bit ∧
      Vav.Indexed.eval (.param (firstSlot s.1.2)) s.2.1 = bit := by
  have eligible := ((spurious bit).target.mem_join_iff (shown false bit)).mp (by cases bit <;> decide)
  have aligned := ((spurious bit).check_iff (choose (issued false false bit))).mp (by cases bit <;> decide)
  have picked : choose (issued false false bit) (shown false bit) = some (issued false false bit) := by
    cases bit <;> decide
  obtain ⟨s, found, source, image⟩ := aligned.replay _ eligible
  have exactSource := Option.some.inj (found.symm.trans picked)
  exact ⟨s, found, source, image, exactSource, by rw [exactSource]; rfl⟩

open vav_core in
/-- A selected alignment input agrees with the generated selector at the supplied
slot of a checked captured row. The `Row` proof connects the concrete source. -/
theorem vav_captured_row_replay {source : owned.sequence.Captured} {readout : Bool} {bits : List Bool}
    (row : VavSequenceFamily.Row source readout bits) (slot : Fin bits.length) :
    let bit := bits[slot.val]
    let bound : slot.val < source.program.source.tails.val.length := row.length ▸ slot.isLt
    ∃ s, choose (issued false false bit) (shown false bit) = some s ∧ (spurious bit).source.Eligible s ∧
      (spurious bit).transport.mapTriple s = shown false bit ∧
      owned.continuation.TailView.select
        (VavSequenceFamily.tailView source source.program.source.tails.val[slot.val])
        () readout = .ok (Vav.Indexed.eval (.param (firstSlot s.1.2)) s.2.1) := by
  dsimp only
  obtain ⟨s, found, legal, image, _, evaluated⟩ := vav_selected_replay bits[slot.val]
  refine ⟨s, found, legal, image, ?_⟩
  rw [evaluated]
  exact row.selected _ (row.length ▸ slot.isLt)

private def bothIssuers : Experiment Source Target :=
  experiment [issued false false, issued true false] [issued false false, issued true false]

private def chooseIssuer (t : Target.Triple) : Option Source.Triple :=
  some (issued t.1.1 false)

private def chooseOtherIssuer (t : Target.Triple) : Option Source.Triple :=
  some (issued (!t.1.1) false)

theorem equal_values_crossed_issuers_rejected :
    (shown false).2 = (shown true).2 ∧ chooseOtherIssuer (shown false) = some (issued true false) ∧
      bothIssuers.source.Eligible (issued true false) ∧ bothIssuers.check chooseIssuer = true ∧
      bothIssuers.check chooseOtherIssuer = false :=
  ⟨rfl, rfl, (bothIssuers.source.mem_join_iff _).mp (by decide), by decide, by decide⟩

theorem missing_eligible_target_rejected :
    bothIssuers.target.Eligible (shown true) ∧ choose (issued false false) (shown true) = none ∧
      bothIssuers.forwardCheck = true ∧ bothIssuers.check (choose (issued false false)) = false :=
  ⟨(bothIssuers.target.mem_join_iff _).mp (by decide), by decide, by decide, by decide⟩

private def qualified : Experiment Source Target :=
  experiment [issued false false, issued false true] [issued false false, issued false true]
    (fun r => !r.1.2)

theorem unqualified_source_rejected :
    leftArm (issued false true) ∈ qualified.source.left ∧ rightArm (issued false true) ∈ qualified.source.right ∧
    qualified.source.qualifies (issued false true) = false ∧ qualified.forwardCheck = true ∧
    qualified.check (choose (issued false true)) = false ∧ qualified.check (choose (issued false false)) = true :=
  ⟨.tail _ (.head _), .tail _ (.head _), rfl, by decide, by decide, by decide⟩

private def dropped : Experiment Source Target :=
  { bothIssuers with targetQualifies := fun r => !r.1.1 }

theorem loss_detected_despite_complete_replay :
    dropped.replayCheck chooseIssuer = true ∧ dropped.forwardCheck = false ∧
      dropped.check chooseIssuer = false := by
  decide

private def twoPreimages : Experiment Source Target :=
  experiment [issued false false, issued false true] [issued false false, issued false true]

private def inherited : Experiment Target Target where
  source := twoPreimages.target
  transport := ⟨fun _ m => m, fun _ _ a => a, fun _ _ b => b⟩
  targetQualifies _ := true

theorem stored_chain_retains_selection :
    twoPreimages.check (choose (issued false true)) = true ∧
    ∃ s, (some (shown false)).bind (choose (issued false false)) = some s ∧
      twoPreimages.source.Eligible s ∧ s = issued false false ∧
      inherited.transport.mapTriple (twoPreimages.transport.mapTriple s) = shown false := by
  refine ⟨by decide, ?_⟩
  have first := (twoPreimages.check_iff (choose (issued false false))).mp (by decide)
  have second := (inherited.check_iff some).mp (by decide)
  have eligible := (inherited.target.mem_join_iff (shown false)).mp (by decide)
  obtain ⟨s, found, source, image⟩ := first.replay_comp second rfl _ eligible
  exact ⟨s, found, source, (Option.some.inj found).symm, image⟩

end Minerva.Verification.FiniteReceiptAlignment.Examples

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Examples.independent_arm_lifts_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Examples.independent_arm_lifts_rejected

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Examples.common_witness_with_spurious_preimage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Examples.common_witness_with_spurious_preimage

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Examples.vav_selected_replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Examples.vav_selected_replay

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Examples.vav_captured_row_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Examples.vav_captured_row_replay

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Examples.equal_values_crossed_issuers_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Examples.equal_values_crossed_issuers_rejected

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Examples.missing_eligible_target_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Examples.missing_eligible_target_rejected

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Examples.unqualified_source_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Examples.unqualified_source_rejected

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Examples.loss_detected_despite_complete_replay' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Examples.loss_detected_despite_complete_replay

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Examples.stored_chain_retains_selection' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Examples.stored_chain_retains_selection

import Minerva.Verification.DependentPayload.Occurrence

/-! A represented head cut survives an empty continuation. The finite table
uses actual supplied prefix snapshots, rather than extending a complete token. -/

namespace Minerva.Verification.DependentPayload.OccurrenceExamples

open Aeneas Aeneas.Std Result
open dependent_occurrence OccurrenceKernel Occurrence
open Minerva.Affect.DependentCode Nested SelectedHead
open scoped Classical

set_option backward.isDefEq.respectTransparency false

private def a : Rows := [(3, .ordinalZero .root)]
private def first : Coordinate a [] [] := .a ⟨0, by decide⟩
private def snapshot : LawfulPackets [] := .nil ⟨1, by decide⟩

private def producer : Scheduled.Formed [] .ordinal .root (SelectedHead.left a [] []) :=
  .choice (.choice
    (.joinCaptured (by
      intro child member
      have same : child = (3, Scheduled.Code.emit 0 (.ordinalZero .root)) := by simpa [captured, a] using member
      subst child
      exact .emit (.ordinalZero .root)))
    (.joinCaptured (by intro child member; simp at member)))
    (.joinCaptured (by intro child member; simp at member))

private def tailFormed : Nested.Formed [⟨.ordinal, .root⟩]
    (.call .ordinal .root .empty .done) := .call .root .empty .done

private def formed : Nested.Formed []
    (.call .ordinal .root (SelectedHead.left a [] []) (.call .ordinal .root .empty .done)) :=
  .call .root producer tailFormed

private def supplied := Supplied.canonical formed snapshot
private def chosenSite := site supplied (a := a) (b := []) (c := []) rfl first
private def head := headToken supplied chosenSite

private def source : Source Snapshot :=
  ⟨47#usize, cutSnapshot supplied 0 (zeroToken supplied),
    ⟨[⟨3#usize, cutSnapshot supplied 1 head⟩], by simp; scalar_tac⟩,
    alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

private def represented : Represents (a := a) (b := []) (c := []) supplied source id where
  shape := rfl
  lengths choice := by cases choice <;> rfl
  initial := rfl
  record coordinate := by
    cases coordinate with
    | a index =>
      have zero : index = ⟨0, by decide⟩ := Fin.eq_zero index
      subst index
      exact ⟨rfl, rfl⟩
    | b index => exact Fin.elim0 index
    | c index => exact Fin.elim0 index

theorem no_complete_token : IsEmpty supplied.Token := by
  constructor
  intro token
  change (parent : Scheduled.Site (SelectedHead.left a [] [])) ×
    ((child : Scheduled.Site .empty) × Unit) at token
  cases token.2.1

theorem early_cut_exists : Nonempty (supplied.take 1).Token := ⟨head⟩

theorem early_forward :
    ∃ output : Selected Snapshot,
      dependent_occurrence.execute source .Forward
        (headAddress 47#usize .Forward .A 0#usize) 8#usize = ok (.Ok output) ∧
      represented.decode .Backward output.address = some first ∧
      output.prefix = cutSnapshot supplied.reassociateHead 1
        (supplied.reassociateHeadTransport.cutEquiv 1 head) ∧ output.remaining.val = 0 := by
  obtain ⟨output, run, _, decoded, _, _, retained, _, _, allowance⟩ := represented.forward first 8#usize (by decide)
  refine ⟨output, run, decoded, retained, ?_⟩
  change output.remaining.val + 8 = 8 at allowance
  omega

theorem early_restriction :
    supplied.reassociateHead.restrictCut 0 1 (by decide)
        (supplied.reassociateHeadTransport.cutEquiv 1 head) =
      supplied.reassociateHeadTransport.cutEquiv 0
        (supplied.restrictCut 0 1 (by decide) head) :=
  headToken_restrict supplied chosenSite

theorem initial_without_rows :
    ∃ rest, dependent_occurrence.execute
      (Source.mk 47#usize snapshot (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _))
      .Forward (initialAddress 47#usize) 2#usize =
        ok (.Ok ⟨initialAddress 47#usize, snapshot, 0#usize, ⟨1#usize, 1#usize, 0#usize⟩, rest⟩) ∧
      rest.val + 2 = 2 := execute_initial _ .Forward 2#usize (by decide)

end Minerva.Verification.DependentPayload.OccurrenceExamples

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceExamples.no_complete_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceExamples.no_complete_token

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceExamples.early_cut_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceExamples.early_cut_exists

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceExamples.early_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceExamples.early_forward

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceExamples.early_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceExamples.early_restriction

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceExamples.initial_without_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceExamples.initial_without_rows

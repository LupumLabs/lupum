import Minerva.Verification.VavSequenceFamily.Sequence
import Desc.Prepared

/-! Actual getter/commit controls. Preparation, checked selectors, and existing
run-cut premises stay explicit; no stopped branch supplies a successful payload. -/

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Verification.Vave.Sequence

namespace Minerva.Verification.VavSequenceFamily.Receipt.Examples

/-- A real generated commit supplies the complete witness, including all fields
which a cursor projection would omit. -/
theorem actual_commit_getter (native : desc.prepared.Prepared) (origin : Desc.Claim)
    (ready : Desc.Prepared.Ready native origin (Desc.Source.request .Append false))
    (prepared : Prepared) (checked : RecordsChecked prepared.source)
    (journal : Journal) (history : List desc.prepared.Receipt) (count : Nat)
    (shape : JournalAt journal history count) (index : Usize)
    (within : index.val < prepared.source.program.source.tails.val.length)
    (occurrence : history[index.val]? = some (Desc.Prepared.retained native ready.bounds))
    (state : desc.State) (snapshot : native.outcome.resource = some state)
    (tagged : native.outcome.tag = .Ok) :
    ∃ result,
      desc.prepared.Prepared.commit native = ok (Desc.Prepared.retained native ready.bounds,
        { native with store := Desc.Prepared.committed native }) ∧
      bound_record prepared journal index = ok (some result) ∧
      Contact prepared history index result state ∧
      result.witness = Desc.Prepared.retained native ready.bounds := by
  obtain ⟨result, actual, contact⟩ := bound_record_exists prepared checked journal history count
    shape index within (Desc.Prepared.retained native ready.bounds) occurrence tagged state snapshot
  have same : Desc.Prepared.retained native ready.bounds = result.witness :=
    Option.some.inj (occurrence.symm.trans contact.occurrence)
  exact ⟨result, Desc.Prepared.commit_eq native ready.bounds, actual, contact, same.symm⟩

theorem pause_retains_producer (prepared : Prepared) (checked : RecordsChecked prepared.source)
    (entry : desc.Handle) (history : List desc.prepared.Receipt) (residual : Residual)
    (cut : AtCut prepared entry history residual) (index : Usize)
    (within : index.val < prepared.source.program.source.tails.val.length)
    (receipt : desc.prepared.Receipt) (occurrence : history[index.val]? = some receipt)
    (tagged : receipt.outcome.tag = .Ok) (state : desc.State)
    (snapshot : receipt.outcome.resource = some state) :
    ∃ result, Residual.record_for_tail residual index = ok (some result) ∧
      Contact prepared history index result state := by
  obtain ⟨result, _, contact⟩ := bound_record_exists prepared checked residual.journal history _
    cut.journal index within receipt occurrence tagged state snapshot
  exact ⟨result, (residual_record_iff _ _ _ _ cut _ _).mpr ⟨state, contact⟩, contact⟩

/-- A later refusal or fault does not erase an earlier indexed successful producer. -/
theorem stop_retains_producer (prepared : Prepared) (checked : RecordsChecked prepared.source)
    (history : List desc.prepared.Receipt) (execution : Execution)
    (ended : StoppedAt prepared history execution) (index : Usize)
    (within : index.val < prepared.source.program.source.tails.val.length)
    (receipt : desc.prepared.Receipt) (occurrence : history[index.val]? = some receipt)
    (tagged : receipt.outcome.tag = .Ok) (state : desc.State)
    (snapshot : receipt.outcome.resource = some state) :
    ∃ result, Execution.record_for_tail execution index = ok (some result) ∧
      Contact prepared history index result state := by
  obtain ⟨result, _, contact⟩ := bound_record_exists prepared checked execution.journal history _
    ended.2.1 index within receipt occurrence tagged state snapshot
  exact ⟨result, (execution_record_iff _ _ _ ended _ _).mpr ⟨state, contact⟩, contact⟩

/-- The last entered non-success receipt supplies no successful record, even if
its source has a subsequent tail and its refusal returns a resource. -/
theorem terminal_getter_none (prepared : Prepared) (history : List desc.prepared.Receipt)
    (execution : Execution) (ended : StoppedAt prepared history execution)
    (terminal : execution.stop ≠ .Completed) (index : Usize)
    (last_index : index.val + 1 = history.length) :
    Execution.record_for_tail execution index = ok none := by
  have final : ∃ prior last, history = prior ++ [last] ∧ last.outcome.tag ≠ .Ok := by
    cases tag : execution.stop with
    | Completed => exact False.elim (terminal tag)
    | Refused =>
      obtain ⟨prior, last, same, _, tagged⟩ :=
        (show ∃ prior last, history = prior ++ [last] ∧
          (∀ receipt ∈ prior, receipt.outcome.tag = .Ok) ∧ last.outcome.tag = .Refusal from by
          simpa [StoppedAt, tag] using ended.2.2)
      exact ⟨prior, last, same, by simp [tagged]⟩
    | Faulted =>
      obtain ⟨prior, last, same, _, tagged⟩ :=
        (show ∃ prior last, history = prior ++ [last] ∧
          (∀ receipt ∈ prior, receipt.outcome.tag = .Ok) ∧ last.outcome.tag = .Fault from by
          simpa [StoppedAt, tag] using ended.2.2)
      exact ⟨prior, last, same, by simp [tagged]⟩
  obtain ⟨prior, last, same, tagged⟩ := final
  have position : index.val = prior.length := by
    simp only [same, List.length_append, List.length_singleton] at last_index
    omega
  have occurrence : history[index.val]? = some last := by simp [same, position]
  simpa only [Execution.record_for_tail, ended.1] using
    non_success_none prepared execution.journal history _ ended.2.1 index last occurrence tagged

theorem wrong_occurrence_rejected (prepared : Prepared) (journal : Journal)
    (history : List desc.prepared.Receipt) (count : Nat)
    (shape : JournalAt journal history count) (index : Usize)
    (result : record.Record desc.prepared.Receipt) (other : desc.prepared.Receipt)
    (occurrence : history[index.val]? = some other) (different : other ≠ result.witness) :
    bound_record prepared journal index ≠ ok (some result) := by
  intro actual
  obtain ⟨_, contact⟩ := (bound_record_iff _ _ _ _ shape _ _).mp actual
  exact different (Option.some.inj (occurrence.symm.trans contact.occurrence))

theorem full_snapshot_unique (prepared : Prepared) (history : List desc.prepared.Receipt)
    (index : Usize) (result : record.Record desc.prepared.Receipt) (left right : desc.State)
    (first : Contact prepared history index result left)
    (second : Contact prepared history index result right) :
    left = right ∧ left.prefix.val.length = right.prefix.val.length := by
  have same : left = right := Option.some.inj (first.snapshot.symm.trans second.snapshot)
  exact ⟨same, by rw [same]⟩

/-- The constructed family, actual commit and getter, and supplied represented
value yield an actual successful normalization and same-count decoding. -/
theorem actual_commit_normalization (native : desc.prepared.Prepared) (origin : Desc.Claim)
    (ready : Desc.Prepared.Ready native origin (Desc.Source.request .Append false))
    (prepared : Prepared) (checked : RecordsChecked prepared.source)
    (journal : Journal) (history : List desc.prepared.Receipt) (count : Nat)
    (shape : JournalAt journal history count) (index : Usize)
    (within : index.val < prepared.source.program.source.tails.val.length)
    (occurrence : history[index.val]? = some (Desc.Prepared.retained native ready.bounds))
    (state : desc.State) (snapshot : native.outcome.resource = some state)
    (tagged : native.outcome.tag = .Ok)
    (even odd : finite.Code) (even_wf : VavFinite.Code.Wf even) (odd_wf : VavFinite.Code.Wf odd)
    (limit : Usize) (family : sequence_family.Family)
    (constructed : sequence_family.Family.new prepared.source even odd limit = ok (.Ok family))
    (raw : finite.Value)
    (value : Minerva.Affect.DependentCode.FiniteNormalizers.El
      (VavFinite.Code.code (selectedCode family (alloc.vec.Vec.len state.prefix))))
    (realizes : VavFinite.Realizes (selectedCode family (alloc.vec.Vec.len state.prefix)).node raw value) :
    ∃ result bound,
      desc.prepared.Prepared.commit native = ok (Desc.Prepared.retained native ready.bounds,
        { native with store := Desc.Prepared.committed native }) ∧
      bound_record prepared journal index = ok (some result) ∧
      Contact prepared history index result state ∧
      sequence_family.Family.normalize family result.witness (alloc.vec.Vec.len state.prefix) raw =
        ok (.Ok bound) ∧
      NormalizedContact family prepared history index bound state ∧
      sequence_family.BoundNormal.decode bound = ok (.Ok raw) := by
  obtain ⟨same_source, _, _, wf, _, _⟩ :=
    new_readout prepared.source checked even odd even_wf odd_wf limit family constructed
  obtain ⟨result, committed, getter, contact, _⟩ := actual_commit_getter native origin ready
    prepared checked journal history count shape index within occurrence state snapshot tagged
  obtain ⟨bound, normalized, _⟩ := normalize_realizes family wf result.witness
    (alloc.vec.Vec.len state.prefix) raw value realizes
  have retained := normalize_contact family wf prepared same_source history index result state
    contact raw bound normalized
  exact ⟨result, bound, committed, getter, contact, normalized, retained⟩

/-- Represented record length may be unrelated to the immutable resource count. -/
theorem count_is_prefix_not_record_length (family : sequence_family.Family)
    (prepared : Prepared) (history : List desc.prepared.Receipt) (index : Usize)
    (result : record.Record desc.prepared.Receipt)
    (bound : sequence_family.BoundNormal desc.prepared.Receipt) (state : desc.State)
    (contact : NormalizedContact family prepared history index bound state)
    (different : result.length.val ≠ state.prefix.val.length) :
    bound.count.val = state.prefix.val.length ∧ bound.count.val ≠ result.length.val := by
  have count : bound.count.val = state.prefix.val.length := congrArg UScalar.val contact.count_eq
  exact ⟨count, by rw [count]; exact Ne.symm different⟩

theorem wrong_count_rejected (family : sequence_family.Family) (prepared : Prepared)
    (history : List desc.prepared.Receipt) (index : Usize)
    (bound : sequence_family.BoundNormal desc.prepared.Receipt) (state : desc.State)
    (different : bound.count.val ≠ state.prefix.val.length) :
    ¬ NormalizedContact family prepared history index bound state := by
  intro contact
  exact different (congrArg UScalar.val contact.count_eq)

theorem wrong_family_source_rejected (family : sequence_family.Family) (prepared : Prepared)
    (history : List desc.prepared.Receipt) (index : Usize)
    (bound : sequence_family.BoundNormal desc.prepared.Receipt) (state : desc.State)
    (different : family.source ≠ prepared.source) :
    ¬ NormalizedContact family prepared history index bound state := by
  intro contact
  exact different (by simpa only [contact.family_eq] using contact.source_eq)

open vave.continuation.sequence.family

theorem native_outside_tail (prepared : Prepared) (journal : Journal) (index : Usize)
    (outside : prepared.source.program.source.tails.val.length ≤ index.val) :
    successful prepared journal index = ok (.Err .Tail) := by
  simp [successful, Prepared.impl.source, vav.owned.sequence.Captured.impl.program,
    vav.owned.sequence.Program.impl.source, owned.sequence.Captured.impl.program,
    owned.sequence.Program.impl.source, Nat.not_lt.mpr outside]

theorem native_missing (prepared : Prepared) (journal : Journal)
    (history : List desc.prepared.Receipt) (count : Nat) (shape : JournalAt journal history count)
    (index : Usize) (within : index.val < prepared.source.program.source.tails.val.length)
    (absent : history[index.val]? = none) :
    successful prepared journal index = ok (.Err .Missing) := by
  simp [successful, Prepared.impl.source, vav.owned.sequence.Captured.impl.program,
    vav.owned.sequence.Program.impl.source, owned.sequence.Captured.impl.program,
    owned.sequence.Program.impl.source, within, journal_receipt _ _ _ shape, absent]

theorem native_non_successful (prepared : Prepared) (journal : Journal)
    (history : List desc.prepared.Receipt) (count : Nat) (shape : JournalAt journal history count)
    (index : Usize) (within : index.val < prepared.source.program.source.tails.val.length)
    (receipt : desc.prepared.Receipt) (occurrence : history[index.val]? = some receipt)
    (stopped : receipt.outcome.tag ≠ .Ok) :
    successful prepared journal index = ok (.Err (.NonSuccessful receipt.outcome.tag)) := by
  cases tagged : receipt.outcome.tag <;>
    simp_all [successful, Prepared.impl.source, vav.owned.sequence.Captured.impl.program,
      vav.owned.sequence.Program.impl.source, owned.sequence.Captured.impl.program,
      owned.sequence.Program.impl.source, journal_receipt _ _ _ shape,
      desc.prepared.Receipt.impl.outcome, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, desc.Tag.Insts.CoreCmpPartialEqTag.eq,
      desc.Tag.read_discriminant]

/-- Raw generated records admit this forged state; the native getter deliberately
returns a typed refusal rather than claiming success or panicking. -/
theorem native_ok_missing_resource (prepared : Prepared) (journal : Journal)
    (history : List desc.prepared.Receipt) (count : Nat) (shape : JournalAt journal history count)
    (index : Usize) (within : index.val < prepared.source.program.source.tails.val.length)
    (receipt : desc.prepared.Receipt) (occurrence : history[index.val]? = some receipt)
    (tagged : receipt.outcome.tag = .Ok) (absent : receipt.outcome.resource = none) :
    successful prepared journal index = ok (.Err .MissingResource) := by
  simp [successful, Prepared.impl.source, vav.owned.sequence.Captured.impl.program,
    vav.owned.sequence.Program.impl.source, owned.sequence.Captured.impl.program,
    owned.sequence.Program.impl.source, within, journal_receipt _ _ _ shape, occurrence,
    desc.prepared.Receipt.impl.outcome, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, desc.Tag.Insts.CoreCmpPartialEqTag.eq,
    desc.Tag.read_discriminant, tagged, absent]

end Minerva.Verification.VavSequenceFamily.Receipt.Examples

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.actual_commit_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.actual_commit_getter

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.pause_retains_producer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.pause_retains_producer

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.stop_retains_producer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.stop_retains_producer

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.terminal_getter_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.terminal_getter_none

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.wrong_occurrence_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.wrong_occurrence_rejected

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.full_snapshot_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.full_snapshot_unique

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.actual_commit_normalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.actual_commit_normalization

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.count_is_prefix_not_record_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.count_is_prefix_not_record_length

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.wrong_count_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.wrong_count_rejected

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.wrong_family_source_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.wrong_family_source_rejected

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.native_outside_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.native_outside_tail

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.native_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.native_missing

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.native_non_successful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.native_non_successful

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Examples.native_ok_missing_resource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Examples.native_ok_missing_resource

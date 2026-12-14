import Desc.PreparedBank
import Desc.PreparedNativeFill

/-! The actual cumulative take and successive fills. Native fill contracts begin
after the take; realizing that transfer and its provider frame remains explicit. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.Cumulative

def successor (storage : Bank.Storage) : Bank.Storage :=
  { storage with
    buffers := { storage.buffers with cumulative := alloc.vec.Vec.new desc.Event }, stage := .Done }

theorem take (storage : Bank.Storage) (stage : storage.stage = .Cumulative) :
    desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.events storage storage.trace_length =
      ok (.Ok storage.buffers.cumulative, successor storage) := by
  simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.events,
    stage, core.mem.replace, successor]

/-- No reservation or whole-fill success premise; the actual bank stage fixes acceptance. -/
theorem fill (storage : Bank.Storage) (stage : storage.stage = .Cumulative)
    (before extra : Slice desc.Event)
    (room : storage.buffers.cumulative.val.length + before.val.length + extra.val.length ≤ Usize.max) :
    ∃ first after,
      desc.prepared.append_copy desc.Event.Insts.CoreMarkerCopy storage.buffers.cumulative before = ok first ∧
      desc.prepared.append_copy desc.Event.Insts.CoreMarkerCopy first extra = ok after ∧
      desc.prepared.fill_cumulative Bank.reserve storage storage.trace_length before extra =
        ok (.Ok after, successor storage) ∧
      first.val = storage.buffers.cumulative.val ++ before.val ∧
      after.val = storage.buffers.cumulative.val ++ before.val ++ extra.val := by
  obtain ⟨first, firstCall, firstContents⟩ := append_copy_contents desc.Event.Insts.CoreMarkerCopy
    storage.buffers.cumulative before (by omega)
  obtain ⟨after, afterCall, afterContents⟩ := append_copy_contents desc.Event.Insts.CoreMarkerCopy
    first extra (by simp only [firstContents, List.length_append]; omega)
  refine ⟨first, after, firstCall, afterCall, ?_, firstContents, ?_⟩
  · simp [desc.prepared.fill_cumulative, take storage stage, desc.prepared.reservation_result,
      core.result.Result.Insts.CoreOpsTry.branch, firstCall, afterCall]
  · simpa [firstContents] using afterContents

theorem denial {R E : Type} (reserve : desc.prepared.Reservation R E) (storage next : R)
    (length : Usize) (before extra : Slice desc.Event) (error : E)
    (denied : reserve.events storage length = ok (.Err error, next)) :
    desc.prepared.fill_cumulative reserve storage length before extra =
      ok (.Err (.Storage error), next) := by
  simp [desc.prepared.fill_cumulative, denied, desc.prepared.reservation_result,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- The second segment uses the first segment's actual result, owner relation, and retained frame. -/
theorem native_fills {H : Type} (storage : Bank.Storage) (stage : storage.stage = .Cumulative)
    (before extra : Slice desc.Event) (first second : NativeFill.Boundary desc.Event H)
    (firstLaw : NativeFill.Laws before first) (secondLaw : NativeFill.Laws extra second)
    (sameOwner : second.owns = first.owns) (sameFrame : second.frame = first.frame)
    (sameCapacity : second.capacity = first.capacity)
    (handoff : ∀ h values, first.returned h values → second.running h values 0#usize second.administration)
    (h : H) (admin : Nat) (entry : first.running h storage.buffers.cumulative 0#usize admin) :
    NativeFill.MustReturn first.step (fun middle => ∃ filled,
      first.returned middle filled ∧ first.owns middle filled ∧ first.frame middle ∧
      NativeFill.MustReturn second.step (fun last => ∃ after,
        desc.prepared.fill_cumulative Bank.reserve storage storage.trace_length before extra =
          ok (.Ok after, successor storage) ∧
        second.returned last after ∧ first.owns last after ∧ first.frame last ∧
        after.val = storage.buffers.cumulative.val ++ before.val ++ extra.val ∧
        after.val.length ≤ first.capacity)
        (NativeFill.rank extra second 0#usize second.administration) middle)
      (NativeFill.rank before first 0#usize admin) h := by
  apply (NativeFill.append_copy desc.Event.Insts.CoreMarkerCopy before first firstLaw h
    storage.buffers.cumulative admin entry).map
  rintro middle ⟨filled, firstCall, firstReturned, firstOwned, firstFramed, firstContents⟩
  have secondEntry := handoff middle filled firstReturned
  refine ⟨filled, firstReturned, firstOwned, firstFramed, ?_⟩
  apply (NativeFill.append_copy desc.Event.Insts.CoreMarkerCopy extra second secondLaw middle
    filled second.administration secondEntry).map
  rintro last ⟨after, afterCall, afterReturned, afterOwned, afterFramed, afterContents⟩
  obtain ⟨_, room, _, _, _⟩ := secondLaw.entry _ _ _ _ secondEntry
  refine ⟨after, ?_, afterReturned, sameOwner ▸ afterOwned, sameFrame ▸ afterFramed, ?_, ?_⟩
  · simp [desc.prepared.fill_cumulative, take storage stage, desc.prepared.reservation_result,
      core.result.Result.Insts.CoreOpsTry.branch, firstCall, afterCall]
  · simpa [firstContents] using afterContents
  · simpa [afterContents, List.length_append, sameCapacity] using room

end Desc.Prepared.Cumulative

/-- info: 'Desc.Prepared.Cumulative.successor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Cumulative.successor

/-- info: 'Desc.Prepared.Cumulative.take' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Cumulative.take

/-- info: 'Desc.Prepared.Cumulative.fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Cumulative.fill

/-- info: 'Desc.Prepared.Cumulative.denial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Cumulative.denial

/-- info: 'Desc.Prepared.Cumulative.native_fills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Cumulative.native_fills

/-- info: 'affectio.desc.prepared.fill_cumulative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.fill_cumulative

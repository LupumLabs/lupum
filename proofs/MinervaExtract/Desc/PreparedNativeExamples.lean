import Desc.PreparedNativeCumulative
import Desc.PreparedPool

/-! Separating obligations for native projections. These proofs reject invalid
local contracts; they do not establish a concrete Rust memory interpretation. -/

open Aeneas Aeneas.Std Result WP
open affectio

namespace Desc.Prepared.NativeExamples

theorem wrong_read_rejected {T H : Type} (source : Slice T) (b : NativeScalar.Boundary T H)
    (h next : H) (values : alloc.vec.Vec T) (index : Usize) (wrong : T)
    (located : b.site h = some (.read values index))
    (valid : NativeScalar.Invariant source b h (.read values index)) (step : b.step h next)
    (following : b.site next = some (.push values index wrong))
    (different : ∀ within : index.val < source.val.length, wrong ≠ source.val[index.val]) :
    ¬ NativeScalar.Primitives source b := by
  intro law
  obtain ⟨value, indexed, actualSite, _, _⟩ := law.read h next values index located valid step
  have same : value = wrong := by simpa using actualSite.symm.trans following
  subst value
  obtain ⟨actual, call, element⟩ := spec_imp_exists (Slice.index_usize_spec source index valid.2.2.1)
  have same : wrong = actual := Result.ok.inj (indexed.symm.trans call)
  exact different valid.2.2.1 (same.trans element)

theorem premature_return_rejected {T H : Type} (source : Slice T) (b : NativeScalar.Boundary T H)
    (h next : H) (values result : alloc.vec.Vec T) (index : Usize)
    (located : b.site h = some (.guard values index))
    (valid : NativeScalar.Invariant source b h (.guard values index))
    (within : index.val < source.val.length) (step : b.step h next)
    (returned : b.site next = some (.returned result)) : ¬ NativeScalar.Primitives source b := by
  intro law
  have following := (law.guard h next values index located valid step).1
  simp [within, returned] at following

theorem lost_push_owner_rejected {T H : Type} (source : Slice T) (b : NativeScalar.Boundary T H)
    (h next : H) (values after : alloc.vec.Vec T) (index : Usize) (value : T)
    (located : b.site h = some (.push values index value))
    (valid : NativeScalar.Invariant source b h (.push values index value))
    (step : b.step h next) (pushed : alloc.vec.Vec.push values value = ok after)
    (lost : ¬ b.owner.owns next after) : ¬ NativeScalar.Primitives source b := by
  intro law
  obtain ⟨actual, _, call, _, _, owned, _⟩ := law.push h next values index value located valid step
  have same : actual = after := Result.ok.inj (call.symm.trans pushed)
  exact lost (same ▸ owned)

theorem active_self_loop_rejected {T H : Type} (copy : core.marker.Copy T) (source : Slice T)
    (b : NativeScalar.Boundary T H) (h : H) (values : alloc.vec.Vec T)
    (located : b.site h = some (.guard values 0#usize)) (owned : b.owner.owns h values)
    (framed : b.owner.frame h) (room : values.val.length + source.val.length ≤ b.owner.storage.capacity)
    (cycle : b.step h h) : ¬ NativeScalar.Primitives source b := by
  intro law
  have run := NativeScalar.append_copy copy source b law h values located owned framed room
  exact NativeFill.self_loop_excluded (step := NativeScalar.segmentStep b)
    ⟨cycle, .guard values 0#usize, located, trivial⟩ _ run

/-- Empty contents never reset the bank's consuming request position. -/
theorem zero_length_take_cannot_repeat (storage : Bank.Storage)
    (stage : storage.stage = .Cumulative) (length : storage.trace_length = 0#usize) :
    Bank.reserve.events storage 0#usize =
        ok (.Ok storage.buffers.cumulative, Cumulative.successor storage) ∧
      Bank.reserve.events (Cumulative.successor storage) 0#usize =
        ok (.Err .Sequence, Cumulative.successor storage) := by
  constructor
  · simpa [length] using Cumulative.take storage stage
  · simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.events,
      Cumulative.successor]

theorem exhausted_bank_not_ready {H : Type} (b : NativeCumulative.Boundary H)
    (storage : Bank.Storage) (before extra : Slice desc.Event) (h : H) (done : storage.stage = .Done) :
    ¬ NativeCumulative.Ready b storage before extra h := by
  intro ready
  have impossible := done.symm.trans ready.stage
  cases impossible

/-- This pool policy counts denials; the concrete bank's denial has unchanged state. -/
theorem bank_rejects_counted_pool (snapshot : Bank.Storage → Pool.Snapshot)
    (native : Pool.NativeBacking Bank.Storage) (storage : Bank.Storage) (done : storage.stage = .Done) :
    ¬ Pool.Law Bank.reserve snapshot native := by
  intro law
  have call : Bank.reserve.events storage storage.trace_length = ok (.Err .Sequence, storage) := by
    simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.events, done]
  have returned := law.events storage storage.trace_length (.Err .Sequence) storage call
  change snapshot storage = Pool.denied (snapshot storage) at returned
  have counts := congrArg Pool.Snapshot.attempts returned
  simp only [Pool.denied] at counts
  omega

end Desc.Prepared.NativeExamples

/-- info: 'Desc.Prepared.NativeExamples.wrong_read_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeExamples.wrong_read_rejected

/-- info: 'Desc.Prepared.NativeExamples.premature_return_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeExamples.premature_return_rejected

/-- info: 'Desc.Prepared.NativeExamples.lost_push_owner_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeExamples.lost_push_owner_rejected

/-- info: 'Desc.Prepared.NativeExamples.active_self_loop_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeExamples.active_self_loop_rejected

/-- info: 'Desc.Prepared.NativeExamples.zero_length_take_cannot_repeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeExamples.zero_length_take_cannot_repeat

/-- info: 'Desc.Prepared.NativeExamples.exhausted_bank_not_ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeExamples.exhausted_bank_not_ready

/-- info: 'Desc.Prepared.NativeExamples.bank_rejects_counted_pool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeExamples.bank_rejects_counted_pool

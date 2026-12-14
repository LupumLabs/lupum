import Desc.PreparedCumulative
import Desc.PreparedNativeScalar

/-! One native cumulative-helper segment, conditional on local operation
realization. The supplied native execution and bank projection must describe
the actual owners. No logical descriptor or test trace establishes that premise. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.NativeCumulative

/-- Each field names the backing of that actual bank field, including empty placeholders. -/
structure Slots where
  «prefix» : Backing.Storage
  trace : Backing.Storage
  history : Backing.Storage
  view : Backing.Storage
  resource : Backing.Storage
  cumulative : Backing.Storage

def Slots.taken (slots : Slots) : Slots := { slots with cumulative := .empty }

structure Boundary (H : Type) where
  step : H → H → Prop
  slots : Slots
  bounded : slots.cumulative.capacity ≤ Usize.max
  bank : H → Bank.Storage → Slots → Prop
  vector : H → alloc.vec.Vec desc.Event → Backing.Storage → Prop
  retained : H → Prop
  taking : H → Prop
  firstSite : H → Option (NativeScalar.Site desc.Event)
  secondSite : H → Option (NativeScalar.Site desc.Event)
  returned : H → alloc.vec.Vec desc.Event → Prop

def owner {H : Type} (b : Boundary H) (storage : Bank.Storage) : NativeScalar.Owner desc.Event H where
  storage := b.slots.cumulative
  realizes := b.vector
  frame h := b.bank h (Cumulative.successor storage) b.slots.taken ∧ b.retained h
  bounded := b.bounded

def first {H : Type} (b : Boundary H) (storage : Bank.Storage) : NativeScalar.Boundary desc.Event H :=
  ⟨owner b storage, b.step, b.firstSite⟩

def second {H : Type} (b : Boundary H) (storage : Bank.Storage) : NativeScalar.Boundary desc.Event H :=
  ⟨owner b storage, b.step, b.secondSite⟩

/-- Readiness is about the actual selected slot and the complete cumulative request. -/
structure Ready {H : Type} (b : Boundary H) (storage : Bank.Storage)
    (before extra : Slice desc.Event) (h : H) : Prop where
  stage : storage.stage = .Cumulative
  empty : storage.buffers.cumulative.val = []
  length : storage.trace_length.val = before.val.length + extra.val.length
  capacity : storage.trace_length.val ≤ b.slots.cumulative.capacity
  native : b.bank h storage b.slots
  retained : b.retained h
  taking : b.taking h

/-- Take, handoff, and return are bounded local operations on the same supplied execution. -/
structure Primitives {H : Type} (b : Boundary H) (storage : Bank.Storage)
    (before extra : Slice desc.Event) : Prop where
  take_progress : ∀ h, Ready b storage before extra h → ∃ next, b.step h next
  take : ∀ h next, Ready b storage before extra h → b.step h next →
    b.firstSite next = some (.guard storage.buffers.cumulative 0#usize) ∧
    (owner b storage).owns next storage.buffers.cumulative ∧ (owner b storage).frame next
  first : NativeScalar.Primitives before (first b storage)
  second : NativeScalar.Primitives extra (second b storage)
  handoff_progress : ∀ h values, b.firstSite h = some (.returned values) →
    (owner b storage).owns h values → (owner b storage).frame h → ∃ next, b.step h next
  handoff : ∀ h next values, b.firstSite h = some (.returned values) →
    (owner b storage).owns h values → (owner b storage).frame h → b.step h next →
    b.secondSite next = some (.guard values 0#usize) ∧
    (owner b storage).owns next values ∧ (owner b storage).frame next
  return_progress : ∀ h values, b.secondSite h = some (.returned values) →
    (owner b storage).owns h values → (owner b storage).frame h → ∃ next, b.step h next
  finish : ∀ h next values, b.secondSite h = some (.returned values) →
    (owner b storage).owns h values → (owner b storage).frame h → b.step h next →
    b.returned next values ∧ (owner b storage).owns next values ∧ (owner b storage).frame next
  halt : ∀ h values, b.returned h values → ∀ next, ¬ b.step h next

def Post {H : Type} (b : Boundary H) (storage : Bank.Storage)
    (before extra : Slice desc.Event) (h : H) : Prop :=
  ∃ values, b.returned h values ∧
    desc.prepared.fill_cumulative Bank.reserve storage storage.trace_length before extra =
      ok (.Ok values, Cumulative.successor storage) ∧
    b.vector h values b.slots.cumulative ∧
    b.bank h (Cumulative.successor storage) b.slots.taken ∧ b.retained h ∧
    values.val = before.val ++ extra.val ∧ values.val.length ≤ b.slots.cumulative.capacity

/-- Both fills and their native handoffs share the taken owner and exact provider frame. -/
theorem complete {H : Type} (b : Boundary H) (storage : Bank.Storage)
    (before extra : Slice desc.Event) (law : Primitives b storage before extra)
    (h : H) (ready : Ready b storage before extra h) :
    NativeFill.MustReturn b.step (Post b storage before extra)
      ((before.val.length + extra.val.length) * 4 + 9) h := by
  have room : storage.buffers.cumulative.val.length + before.val.length + extra.val.length ≤
      b.slots.cumulative.capacity := by
        simpa [ready.empty, ready.length] using ready.capacity
  have afterTake : ∀ taken, b.step h taken →
      NativeFill.MustReturn b.step (Post b storage before extra)
        (before.val.length * 4 + 3 + (extra.val.length * 4 + 5)) taken := by
    intro taken takeStep
    obtain ⟨firstEntry, firstOwned, firstFramed⟩ := law.take h taken ready takeStep
    have firstRun := NativeScalar.append_copy desc.Event.Insts.CoreMarkerCopy before
      (first b storage) law.first taken storage.buffers.cumulative firstEntry firstOwned firstFramed (by dsimp [first, owner]; omega)
    apply (NativeScalar.reach (first b storage) firstRun).then_return
    rintro middle ⟨filled, firstCall, firstReturned, filledOwned, middleFrame, firstContents⟩
    apply NativeFill.MustReturn.next (law.handoff_progress middle filled firstReturned filledOwned middleFrame)
    intro handed handoffStep
    obtain ⟨secondEntry, secondOwned, secondFramed⟩ :=
      law.handoff middle handed filled firstReturned filledOwned middleFrame handoffStep
    have remaining : filled.val.length + extra.val.length ≤ b.slots.cumulative.capacity := by
      rw [firstContents, List.length_append]; exact room
    have secondRun := NativeScalar.append_copy desc.Event.Insts.CoreMarkerCopy extra
      (second b storage) law.second handed filled secondEntry secondOwned secondFramed remaining
    change NativeFill.MustReturn b.step (Post b storage before extra) (extra.val.length * 4 + 3 + 1) handed
    apply (NativeScalar.reach (second b storage) secondRun).then_return
    rintro last ⟨values, secondCall, secondReturned, valuesOwned, lastFrame, secondContents⟩
    apply NativeFill.MustReturn.next (law.return_progress last values secondReturned valuesOwned lastFrame)
    intro finished finishStep
    obtain ⟨returned, owned, framed⟩ :=
      law.finish last finished values secondReturned valuesOwned lastFrame finishStep
    apply NativeFill.MustReturn.done (halt := law.halt finished values returned)
    refine ⟨values, returned, ?_, owned, framed.1, framed.2, ?_, ?_⟩
    · simp [desc.prepared.fill_cumulative, Cumulative.take storage ready.stage,
        desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch, firstCall, secondCall]
    · simp [secondContents, firstContents, ready.empty]
    · rw [secondContents, List.length_append]; exact remaining
  have result := NativeFill.MustReturn.next (law.take_progress h ready) afterTake
  convert result using 1; omega

end Desc.Prepared.NativeCumulative

/-- info: 'Desc.Prepared.NativeCumulative.Slots' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.NativeCumulative.Slots

/-- info: 'Desc.Prepared.NativeCumulative.Slots.taken' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.NativeCumulative.Slots.taken

/-- info: 'Desc.Prepared.NativeCumulative.Boundary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeCumulative.Boundary

/-- info: 'Desc.Prepared.NativeCumulative.owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeCumulative.owner

/-- info: 'Desc.Prepared.NativeCumulative.first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeCumulative.first

/-- info: 'Desc.Prepared.NativeCumulative.second' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeCumulative.second

/-- info: 'Desc.Prepared.NativeCumulative.Ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeCumulative.Ready

/-- info: 'Desc.Prepared.NativeCumulative.Primitives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeCumulative.Primitives

/-- info: 'Desc.Prepared.NativeCumulative.Post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeCumulative.Post

/-- info: 'Desc.Prepared.NativeCumulative.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeCumulative.complete

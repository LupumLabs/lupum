import Desc.PreparedPlaces
import Desc.PreparedNativeCumulative

/-! Place effects at the audited cumulative replacement and scalar handoff.
These laws interpret consuming moves and relate their values to generated calls.
They do not establish native control coverage, primitive return, or memory adequacy. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.CumulativePlaces

open Places

/-- Remaining bank fields keep their actual descriptors, including fault-path backing. -/
def remaining (slots : NativeCumulative.Slots) : List Backing.Buffer :=
  [⟨.booleans, slots.prefix⟩, ⟨.events, slots.trace⟩, ⟨.packets, slots.history⟩,
    ⟨.booleans, slots.view⟩, ⟨.booleans, slots.resource⟩]

structure Selected (storage : Bank.Storage) (slots : NativeCumulative.Slots)
    (heap : Heap) (v : Vector) : Prop where
  present : heap .cumulative = some v
  values : v.values = storage.buffers.cumulative
  backing : v.storage = slots.cumulative

/-- The field replacement leaves a live allocation-free descriptor and transfers the old owner. -/
theorem take {platform : Backing.Platform} {slots : NativeCumulative.Slots}
    {frame : List Backing.Buffer} {loans : List Loan} {heap : Heap}
    {storage : Bank.Storage} {v : Vector} {identity : Nat}
    (valid : Valid platform (remaining slots ++ frame) loans heap)
    (selected : Selected storage slots heap v) (stage : storage.stage = .Cumulative)
    (ready : Movable heap loans .cumulative .taken v) (fresh : Fresh heap identity) :
    let next := replaceEmpty heap .cumulative .taken identity
    Bank.reserve.events storage storage.trace_length =
      ok (.Ok v.values, Cumulative.successor storage) ∧
      Selected (Cumulative.successor storage) slots.taken next (Vector.empty identity) ∧
      next .taken = some v ∧ v.storage = slots.cumulative ∧
      Valid platform (remaining slots.taken ++ frame) loans next ∧
      ∀ p, p ≠ .cumulative → p ≠ .taken → next p = heap p := by
  obtain ⟨placeholder, taken, preserved⟩ := replaceEmpty_transfer ready identity
  refine ⟨?_, ⟨placeholder, rfl, rfl⟩, taken, selected.backing, ?_, preserved⟩
  · simpa [selected.values] using Cumulative.take storage stage
  · exact replaceEmpty_valid valid ready fresh

/-- LLBC function 112 moves local 14 into local 18 before the second append call. -/
theorem handoff {platform : Backing.Platform} {frame : List Backing.Buffer}
    {loans : List Loan} {heap : Heap} {v : Vector}
    (valid : Valid platform frame loans heap)
    (ready : Movable heap loans .firstReturn .secondArgument v) :
    let next := move heap .firstReturn .secondArgument
    next .firstReturn = none ∧ next .secondArgument = some v ∧
      Valid platform frame loans next ∧
      next .before = heap .before ∧ next .extra = heap .extra := by
  obtain ⟨preserved, vacated, arrived, other⟩ := move_transfer valid ready
  exact ⟨vacated, arrived, preserved, other .before (by decide) (by decide),
    other .extra (by decide) (by decide)⟩

/-- The second logical call receives the first call's entire owner, with unchanged spare capacity. -/
theorem second_fill {platform : Backing.Platform} {frame : List Backing.Buffer}
    {loans : List Loan} {heap : Heap} {v : Vector}
    (valid : Valid platform frame loans heap)
    (ready : Movable heap loans .firstReturn .secondArgument v)
    (loan : Loan) (member : loan ∈ loans) (place : loan.place = .extra)
    (source : Slice desc.Event) (borrowed : loan.values.val = source.val)
    (capacity : v.storage.capacity ≤ Usize.max)
    (room : v.values.val.length + source.val.length ≤ v.storage.capacity) :
    let next := move heap .firstReturn .secondArgument
    next .secondArgument = some v ∧ loan.Grounded next ∧
      (∃ owner, next .extra = some owner ∧ owner.identity = loan.identity ∧
        owner.storage = loan.storage ∧ owner.values.val = source.val) ∧
      ∃ after, desc.prepared.append_copy desc.Event.Insts.CoreMarkerCopy v.values source = ok after ∧
        after.val = v.values.val ++ source.val ∧ after.val.length ≤ v.storage.capacity := by
  obtain ⟨_, arrived, kept, _, _⟩ := handoff valid ready
  have grounded := kept.loans loan member
  obtain ⟨owner, present, identity, storage, values⟩ := grounded
  have actual : owner.values.val = source.val := (congrArg (fun v => v.val) values).trans borrowed
  obtain ⟨after, call, contents⟩ := append_copy_contents desc.Event.Insts.CoreMarkerCopy v.values source
    (Nat.le_trans room capacity)
  exact ⟨arrived, ⟨owner, present, identity, storage, values⟩,
    ⟨owner, by simpa [place] using present, identity, storage, actual⟩,
    after, call, contents, by simpa [contents] using room⟩

/-- Connect an owned return place and the generated first-call equation to the helper. -/
theorem fill_after_handoff {platform : Backing.Platform} {frame : List Backing.Buffer}
    {loans : List Loan} {heap : Heap} {v : Vector}
    (valid : Valid platform frame loans heap)
    (ready : Movable heap loans .firstReturn .secondArgument v)
    (storage : Bank.Storage) (stage : storage.stage = .Cumulative)
    (before extra : Slice desc.Event) (loan : Loan)
    (member : loan ∈ loans) (place : loan.place = .extra) (borrowed : loan.values.val = extra.val)
    (firstCall : desc.prepared.append_copy desc.Event.Insts.CoreMarkerCopy
      storage.buffers.cumulative before = ok v.values)
    (capacity : v.storage.capacity ≤ Usize.max)
    (room : v.values.val.length + extra.val.length ≤ v.storage.capacity) :
    let next := move heap .firstReturn .secondArgument
    next .secondArgument = some v ∧ loan.Grounded next ∧
      ∃ after, desc.prepared.fill_cumulative Bank.reserve storage storage.trace_length before extra =
        ok (.Ok after, Cumulative.successor storage) ∧
        after.val = v.values.val ++ extra.val ∧ after.val.length ≤ v.storage.capacity := by
  obtain ⟨arrived, grounded, _, after, secondCall, contents, fits⟩ :=
    second_fill valid ready loan member place extra borrowed capacity room
  refine ⟨arrived, grounded, after, ?_, contents, fits⟩
  simp [desc.prepared.fill_cumulative, Cumulative.take storage stage,
    desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch, firstCall, secondCall]

/-- Logical empty vectors do not identify which live descriptor or backing was transferred. -/
theorem wrong_selected_owner {storage : Bank.Storage} {slots : NativeCumulative.Slots}
    {heap : Heap} {actual wrong : Vector}
    (present : heap .cumulative = some actual) (different : actual.identity ≠ wrong.identity) :
    ¬ Selected storage slots heap wrong := by
  intro selected
  have same := Option.some.inj (present.symm.trans selected.present)
  exact different (congrArg Vector.identity same)

theorem handoff_consumes_empty {platform : Backing.Platform} {frame : List Backing.Buffer}
    {loans : List Loan} {heap : Heap} {identity : Nat}
    (valid : Valid platform frame loans heap)
    (ready : Movable heap loans .firstReturn .secondArgument (Vector.empty identity)) :
    move heap .firstReturn .secondArgument .firstReturn = none ∧
      move heap .firstReturn .secondArgument .secondArgument = some (Vector.empty identity) := by
  obtain ⟨vacated, arrived, _, _, _⟩ := handoff valid ready
  exact ⟨vacated, arrived⟩

end Desc.Prepared.CumulativePlaces

/-- info: 'Desc.Prepared.CumulativePlaces.remaining' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.CumulativePlaces.remaining

/-- info: 'Desc.Prepared.CumulativePlaces.Selected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.CumulativePlaces.Selected

/-- info: 'Desc.Prepared.CumulativePlaces.take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.CumulativePlaces.take

/-- info: 'Desc.Prepared.CumulativePlaces.handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.CumulativePlaces.handoff

/-- info: 'Desc.Prepared.CumulativePlaces.second_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.CumulativePlaces.second_fill

/-- info: 'Desc.Prepared.CumulativePlaces.fill_after_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.CumulativePlaces.fill_after_handoff

/-- info: 'Desc.Prepared.CumulativePlaces.wrong_selected_owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.CumulativePlaces.wrong_selected_owner

/-- info: 'Desc.Prepared.CumulativePlaces.handoff_consumes_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.CumulativePlaces.handoff_consumes_empty

import Desc.PreparedObserved

/-! All-path scalar completion from observed local effects on supplied execution.
No execution evaluator is defined here. Native projection fidelity, control-cut
coverage, primitive progress, and effects remain obligations of the bridge.
Ownership and protected bytes are derived at every admitted successor. -/

open Aeneas Aeneas.Std Result WP
open affectio

namespace Desc.Prepared.ObservedFill

inductive Phase where
  | guard | read | push (value : desc.Event) | increment | returning | returned | outside

def Phase.active : Phase → Prop
  | .returned | .outside => False
  | _ => True

structure Boundary (H : Type) where
  step : H → H → Prop
  phase : H → Phase
  observe : H → Observed.ScalarSnapshot

/-- Fixed ownership and source capabilities for one scalar invocation. -/
structure Context (platform : Backing.Platform) where
  view : Payload.View platform
  identity : Nat
  storage : Backing.Storage
  bounded : storage.capacity ≤ Usize.max
  input : Places.Place
  output : Places.Place
  distinct : input ≠ output
  loans : List Places.Loan
  inputFree : ¬ Places.Pinned loans input
  outputFree : ¬ Places.Pinned loans output
  loan : Places.Loan
  member : loan ∈ loans
  source : Slice desc.Event
  borrowed : loan.values.val = source.val
  frame : List Backing.Buffer
  baseline : Payload.Memory

def Framed {platform : Backing.Platform} (c : Context platform) (memory : Payload.Memory) : Prop :=
  (∀ buffer ∈ c.frame, Payload.Unchanged platform c.baseline memory buffer) ∧
    ∀ loan ∈ c.loans, Payload.Unchanged platform c.baseline memory ⟨.events, loan.storage⟩

def Realizes {platform : Backing.Platform} (c : Context platform)
    (snapshot : Observed.Snapshot) (place : Places.Place) (values : alloc.vec.Vec desc.Event) : Prop :=
  ∃ heap v, Observed.Matches c.view snapshot heap ∧ Places.Valid platform c.frame c.loans heap ∧
    heap place = some v ∧ v.identity = c.identity ∧ v.storage = c.storage ∧ v.values = values ∧
    Framed c snapshot.memory

theorem Realizes.framed {platform : Backing.Platform} {c : Context platform}
    {snapshot : Observed.Snapshot} {place : Places.Place} {values : alloc.vec.Vec desc.Event}
    (owned : Realizes c snapshot place values) : Framed c snapshot.memory := by
  obtain ⟨_, _, _, _, _, _, _, _, framed⟩ := owned
  exact framed

theorem Realizes.stable {platform : Backing.Platform} {c : Context platform}
    {before after : Observed.Snapshot} {place : Places.Place} {values : alloc.vec.Vec desc.Event}
    (owned : Realizes c before place values)
    (descriptors : after.descriptors = before.descriptors) (memory : after.memory = before.memory) :
    Realizes c after place values := by
  obtain ⟨heap, v, matched, valid, present, identity, storage, contents, framed⟩ := owned
  exact ⟨heap, v, matched.stable descriptors memory, valid, present, identity, storage, contents,
    memory ▸ framed⟩

/-- Logical progress synchronizes at push return; the observed cursor advances later. -/
def Position {platform : Backing.Platform} (c : Context platform)
    (phase : Phase) (snapshot : Observed.ScalarSnapshot) (index : Usize) (admin : Nat) : Prop :=
  match phase with
  | .guard => index = snapshot.index ∧ admin = 2
  | .read => index = snapshot.index ∧ admin = 1 ∧ snapshot.index.val < c.source.val.length
  | .push value => index = snapshot.index ∧ admin = 0 ∧ snapshot.index.val < c.source.val.length ∧
      Payload.Reads c.view snapshot.data.memory c.loan.storage snapshot.index.val value
  | .increment => index.val = snapshot.index.val + 1 ∧ admin = 3
  | .returning => index = snapshot.index ∧ admin = 1 ∧ snapshot.index.val = c.source.val.length
  | .returned | .outside => False

theorem Position.active {platform : Backing.Platform} {c : Context platform}
    {phase : Phase} {snapshot : Observed.ScalarSnapshot} {index : Usize} {admin : Nat}
    (position : Position c phase snapshot index admin) : phase.active := by
  cases phase <;> simp_all [Position, Phase.active]

theorem Position.bound {platform : Backing.Platform} {c : Context platform}
    {phase : Phase} {snapshot : Observed.ScalarSnapshot} {index : Usize} {admin : Nat}
    (position : Position c phase snapshot index admin) : admin ≤ 3 := by
  cases phase <;> simp_all [Position]

def Running {platform : Backing.Platform} {H : Type} (c : Context platform) (b : Boundary H)
    (h : H) (values : alloc.vec.Vec desc.Event) (index : Usize) (admin : Nat) : Prop :=
  Realizes c (b.observe h).data c.input values ∧ (b.observe h).data.descriptors c.output = none ∧
    index.val ≤ c.source.val.length ∧
    values.val.length + (c.source.val.length - index.val) ≤ c.storage.capacity ∧
    Position c (b.phase h) (b.observe h) index admin

def Ready {platform : Backing.Platform} {H : Type} (c : Context platform) (b : Boundary H) (h : H) : Prop :=
  ∃ values index admin, Running c b h values index admin

/-- Every successor of an active native cut remains visible, including exceptional ones. -/
def segmentStep {H : Type} (b : Boundary H) (h next : H) : Prop :=
  b.step h next ∧ (b.phase h).active

def fill {platform : Backing.Platform} {H : Type} (c : Context platform) (b : Boundary H) :
    NativeFill.Boundary desc.Event H where
  capacity := c.storage.capacity
  administration := 3
  step := segmentStep b
  owns h values := Realizes c (b.observe h).data c.input values ∨ Realizes c (b.observe h).data c.output values
  frame h := Framed c (b.observe h).data.memory
  running := Running c b
  returned h values := b.phase h = .returned ∧ Realizes c (b.observe h).data c.output values ∧
    (b.observe h).data.descriptors c.input = none

/-- Native progress and effects cover all actual successors under the observed invariant. -/
structure Effects {platform : Backing.Platform} {H : Type} (c : Context platform) (b : Boundary H) : Prop where
  progress : ∀ h, Ready c b h → ∃ next, b.step h next
  guard : ∀ h next, Ready c b h → b.phase h = .guard → b.step h next →
    b.phase next = (if (b.observe h).index.val < c.source.val.length then .read else .returning) ∧
      b.observe next = b.observe h
  read : ∀ h next, Ready c b h → b.phase h = .read → b.step h next →
    ∃ value, b.phase next = .push value ∧
      Payload.Reads c.view (b.observe h).data.memory c.loan.storage (b.observe h).index.val value ∧
      b.observe next = b.observe h
  push : ∀ h next value, Ready c b h → b.phase h = .push value → b.step h next →
    b.phase next = .increment ∧ Observed.ScalarPushEffect c.view (b.observe h) (b.observe next) c.input value
  increment : ∀ h next, Ready c b h → b.phase h = .increment → b.step h next →
    b.phase next = .guard ∧ Observed.IncrementEffect (b.observe h) (b.observe next)
  returning : ∀ h next, Ready c b h → b.phase h = .returning → b.step h next →
    b.phase next = .returned ∧
      (b.observe next).data.descriptors = (b.observe h).data.descriptors ∘ Equiv.swap c.input c.output ∧
      (b.observe next).data.memory = (b.observe h).data.memory

theorem Realizes.iteration {platform : Backing.Platform} {c : Context platform}
    {before after : Observed.ScalarSnapshot} {values : alloc.vec.Vec desc.Event} {value : desc.Event}
    (owned : Realizes c before.data c.input values) (vacant : before.data.descriptors c.output = none)
    (within : before.index.val < c.source.val.length)
    (observed : Payload.Reads c.view before.data.memory c.loan.storage before.index.val value)
    (room : values.val.length + (c.source.val.length - before.index.val) ≤ c.storage.capacity)
    (effect : Observed.ScalarPushEffect c.view before after c.input value) :
    ∃ result offset, desc.prepared.append_copy_loop.body c.source values before.index = ok (.cont (result, offset)) ∧
      Realizes c after.data c.input result ∧ after.data.descriptors c.output = none ∧
      offset.val = before.index.val + 1 ∧
      result.val.length + (c.source.val.length - offset.val) ≤ c.storage.capacity := by
  obtain ⟨heap, v, matched, valid, present, identity, storage, rfl, framed⟩ := owned
  obtain ⟨next, offset, body, sameId, sameStorage, contents, distance, remaining,
    afterMatches, kept, owners, buffers⟩ :=
    matched.iteration valid c.input v present c.inputFree c.source c.loan c.member c.borrowed before.index
      within value observed (by simpa [storage] using c.bounded) (by simpa [storage] using room) effect.1
  have framedAfter : Framed c after.data.memory := by
    constructor
    · intro buffer member byte covered
      exact (buffers buffer member byte covered).trans (framed.1 buffer member byte covered)
    · intro loan member
      obtain ⟨source, located, _, backed, _⟩ := valid.loans loan member
      have different : loan.place ≠ c.input := fun same => c.inputFree ⟨loan, member, same⟩
      have unchanged := owners loan.place source different located
      have sameBuffer : source.buffer = ⟨.events, loan.storage⟩ := by simp [Places.Vector.buffer, backed]
      rw [sameBuffer] at unchanged
      intro byte covered
      exact (unchanged byte covered).trans (framed.2 loan member byte covered)
  refine ⟨next.values, offset, body,
    ⟨Function.update heap c.input (some next), next, afterMatches, kept, by simp,
      sameId.trans identity, sameStorage.trans storage, rfl, framedAfter⟩, ?_, distance, ?_⟩
  · rw [afterMatches.descriptors, Observed.project_update,
      Function.update_of_ne (Ne.symm c.distinct), ← matched.descriptors]
    exact vacant
  · simpa [storage] using remaining

theorem Realizes.returning {platform : Backing.Platform} {c : Context platform}
    {before after : Observed.Snapshot} {values : alloc.vec.Vec desc.Event}
    (owned : Realizes c before c.input values) (vacant : before.descriptors c.output = none)
    (descriptors : after.descriptors = before.descriptors ∘ Equiv.swap c.input c.output)
    (memory : after.memory = before.memory) :
    Realizes c after c.output values ∧ after.descriptors c.input = none := by
  obtain ⟨heap, v, matched, valid, present, identity, storage, contents, framed⟩ := owned
  have empty : heap c.output = none := by
    cases found : heap c.output with
    | none => rfl
    | some w => simp [matched.descriptors, Observed.project, found] at vacant
  have ready : Places.Movable heap c.loans c.input c.output v :=
    ⟨present, empty, c.inputFree, c.outputFree⟩
  obtain ⟨kept, vacated, arrived, _⟩ := Places.move_transfer valid ready
  refine ⟨⟨Places.move heap c.input c.output, v, matched.move c.input c.output descriptors memory,
    kept, arrived, identity, storage, contents, memory ▸ framed⟩, ?_⟩
  simpa [descriptors] using vacant

theorem laws {platform : Backing.Platform} {H : Type} (c : Context platform) (b : Boundary H)
    (effects : Effects c b) : NativeFill.Laws c.source (fill c b) := by
  constructor
  · exact c.bounded
  · rintro h values index admin ⟨owned, vacant, within, room, position⟩
    exact ⟨within, room, position.bound, Or.inl owned, owned.framed⟩
  · rintro h values ⟨_, owned, _⟩
    exact ⟨Or.inr owned, owned.framed⟩
  · intro h values index admin running
    obtain ⟨next, step⟩ := effects.progress h ⟨values, index, admin, running⟩
    exact ⟨next, step, running.2.2.2.2.active⟩
  · intro h next values index admin running enabled
    have ready : Ready c b h := ⟨values, index, admin, running⟩
    obtain ⟨owned, vacant, bound, room, position⟩ := running
    cases phase : b.phase h with
    | guard =>
      obtain ⟨rfl, rfl⟩ : index = (b.observe h).index ∧ admin = 2 := by simpa [Position, phase] using position
      obtain ⟨following, same⟩ := effects.guard h next ready phase enabled.1
      by_cases within : (b.observe h).index.val < c.source.val.length
      · apply NativeFill.Advance.silent (remaining := 1) (by decide)
        refine ⟨by simpa [same] using owned, by simpa [same] using vacant, bound, room, ?_⟩
        simp [Position, following, within, same]
      · apply NativeFill.Advance.silent (remaining := 1) (by decide)
        refine ⟨by simpa [same] using owned, by simpa [same] using vacant, bound, room, ?_⟩
        have last : (b.observe h).index.val = c.source.val.length := by omega
        simp [Position, following, same, last]
    | read =>
      obtain ⟨rfl, rfl, within⟩ : index = (b.observe h).index ∧ admin = 1 ∧
          (b.observe h).index.val < c.source.val.length := by simpa [Position, phase] using position
      obtain ⟨value, following, read, same⟩ := effects.read h next ready phase enabled.1
      apply NativeFill.Advance.silent (remaining := 0) (by decide)
      refine ⟨by simpa [same] using owned, by simpa [same] using vacant, bound, room, ?_⟩
      simpa [Position, following, same, within] using read
    | push value =>
      obtain ⟨rfl, rfl, within, read⟩ : index = (b.observe h).index ∧ admin = 0 ∧
          (b.observe h).index.val < c.source.val.length ∧
          Payload.Reads c.view (b.observe h).data.memory c.loan.storage (b.observe h).index.val value := by
        simpa [Position, phase] using position
      obtain ⟨following, push⟩ := effects.push h next value ready phase enabled.1
      obtain ⟨result, offset, body, afterOwned, afterVacant, distance, remaining⟩ :=
        owned.iteration vacant within read room push
      apply NativeFill.Advance.iteration (remaining := 3) body
      refine ⟨afterOwned, afterVacant, by omega, remaining, ?_⟩
      simpa [Position, following, push.2] using (show offset.val = (b.observe h).index.val + 1 ∧ 3 = 3 from ⟨distance, rfl⟩)
    | increment =>
      obtain ⟨distance, rfl⟩ : index.val = (b.observe h).index.val + 1 ∧ admin = 3 := by
        simpa [Position, phase] using position
      obtain ⟨following, increment⟩ := effects.increment h next ready phase enabled.1
      have indexEq : index = (b.observe next).index := UScalar.eq_of_val_eq (distance.trans increment.index.symm)
      apply NativeFill.Advance.silent (remaining := 2) (by decide)
      refine ⟨owned.stable increment.descriptors increment.memory,
        by simpa [increment.descriptors] using vacant, bound, room, ?_⟩
      simp [Position, following, indexEq]
    | returning =>
      obtain ⟨rfl, rfl, last⟩ : index = (b.observe h).index ∧ admin = 1 ∧
          (b.observe h).index.val = c.source.val.length := by simpa [Position, phase] using position
      obtain ⟨following, descriptors, memory⟩ := effects.returning h next ready phase enabled.1
      obtain ⟨afterOwned, empty⟩ := owned.returning vacant descriptors memory
      apply NativeFill.Advance.returned
      · have test : ¬ (b.observe h).index < Slice.len c.source := by simpa using (show ¬ (b.observe h).index.val < c.source.val.length by omega)
        simp [desc.prepared.append_copy_loop.body, test]
      · exact ⟨following, afterOwned, empty⟩
    | returned => simp [Position, phase] at position
    | outside => simp [Position, phase] at position
  · rintro h values ⟨phase, _, _⟩ next ⟨_, active⟩
    simp [phase, Phase.active] at active

theorem entry {platform : Backing.Platform} {H : Type} (c : Context platform) (b : Boundary H)
    (h : H) (values : alloc.vec.Vec desc.Event) (phase : b.phase h = .guard)
    (cursor : (b.observe h).index = 0#usize) (owned : Realizes c (b.observe h).data c.input values)
    (vacant : (b.observe h).data.descriptors c.output = none)
    (room : values.val.length + c.source.val.length ≤ c.storage.capacity) :
    Running c b h values 0#usize 2 := by
  exact ⟨owned, vacant, by simp, by simpa using room, by simp [Position, phase, cursor]⟩

/-- The existing all-path theorem now carries concrete descriptor and payload interpretation. -/
theorem append_copy {platform : Backing.Platform} {H : Type} (c : Context platform) (b : Boundary H)
    (effects : Effects c b) (h : H) (values : alloc.vec.Vec desc.Event) (phase : b.phase h = .guard)
    (cursor : (b.observe h).index = 0#usize) (owned : Realizes c (b.observe h).data c.input values)
    (vacant : (b.observe h).data.descriptors c.output = none)
    (room : values.val.length + c.source.val.length ≤ c.storage.capacity) :
    NativeFill.MustReturn (segmentStep b) (fun last => ∃ after,
      desc.prepared.append_copy desc.Event.Insts.CoreMarkerCopy values c.source = ok after ∧
      b.phase last = .returned ∧ Realizes c (b.observe last).data c.output after ∧
      (b.observe last).data.descriptors c.input = none ∧ Framed c (b.observe last).data.memory ∧
      after.val = values.val ++ c.source.val) (c.source.val.length * 4 + 3) h := by
  have run := NativeFill.append_copy desc.Event.Insts.CoreMarkerCopy c.source (fill c b) (laws c b effects)
    h values 2 (entry c b h values phase cursor owned vacant room)
  suffices result : NativeFill.MustReturn (segmentStep b) (fun last => ∃ after,
      desc.prepared.append_copy desc.Event.Insts.CoreMarkerCopy values c.source = ok after ∧
      b.phase last = .returned ∧ Realizes c (b.observe last).data c.output after ∧
      (b.observe last).data.descriptors c.input = none ∧ Framed c (b.observe last).data.memory ∧
      after.val = values.val ++ c.source.val) (NativeFill.rank c.source (fill c b) 0#usize 2) h by
    simpa [NativeFill.rank, fill, Nat.add_assoc] using result
  apply run.map
  rintro last ⟨after, call, ⟨returned, owned, empty⟩, _, framed, contents⟩
  exact ⟨after, call, returned, owned, empty, framed, contents⟩

theorem prefix_realized {platform : Backing.Platform} {H : Type} (c : Context platform) (b : Boundary H)
    (effects : Effects c b) {h : H} {values : alloc.vec.Vec desc.Event} {index : Usize} {admin n : Nat}
    (running : Running c b h values index admin) {last : H} (path : NativeFill.Steps (segmentStep b) n h last) :
    ∃ current, (Realizes c (b.observe last).data c.input current ∨ Realizes c (b.observe last).data c.output current) ∧
      Framed c (b.observe last).data.memory :=
  NativeFill.prefix_realized c.source (fill c b) (laws c b effects) h values index admin running path

/-- A scalar return hands control back to the enclosing native execution. -/
theorem reach {H : Type} (b : Boundary H) {post : H → Prop} {budget : Nat} {h : H}
    (run : NativeFill.MustReturn (segmentStep b) post budget h) : NativeFill.MustReach b.step post budget h := by
  induction run with
  | done result _ => exact .done result
  | next progress all ih =>
    obtain ⟨next, actual, active⟩ := progress
    exact .next ⟨next, actual⟩ (fun following step => ih following ⟨step, active⟩)

theorem active_step_visible {H : Type} {b : Boundary H} {h next : H}
    (active : (b.phase h).active) (step : b.step h next) : segmentStep b h next := ⟨step, active⟩

theorem outside_successor_rejected {platform : Backing.Platform} {H : Type}
    {c : Context platform} {b : Boundary H} {h next : H} (ready : Ready c b h)
    (step : b.step h next) (outside : b.phase next = .outside) : ¬ Effects c b := by
  intro effects
  obtain ⟨values, index, admin, running⟩ := ready
  have advance := (laws c b effects).step h next values index admin running
    (active_step_visible running.2.2.2.2.active step)
  cases advance with
  | silent _ running => simpa [outside, Phase.active] using running.2.2.2.2.active
  | iteration _ running => simpa [outside, Phase.active] using running.2.2.2.2.active
  | returned _ returned => simp [fill, outside] at returned

theorem stalled_cut_rejected {platform : Backing.Platform} {H : Type}
    {c : Context platform} {b : Boundary H} {h : H} (ready : Ready c b h)
    (stalled : ∀ next, ¬ b.step h next) : ¬ Effects c b := by
  intro effects
  obtain ⟨next, step⟩ := effects.progress h ready
  exact stalled next step

theorem lost_return_rejected {platform : Backing.Platform} {H : Type}
    {c : Context platform} {b : Boundary H} {h next : H} (ready : Ready c b h)
    (phase : b.phase h = .returning) (step : b.step h next)
    (missing : (b.observe next).data.descriptors c.output = none) : ¬ Effects c b := by
  intro effects
  obtain ⟨_, descriptors, memory⟩ := effects.returning h next ready phase step
  obtain ⟨values, index, admin, owned, vacant, _⟩ := ready
  obtain ⟨returned, _⟩ := owned.returning vacant descriptors memory
  obtain ⟨heap, v, matched, _, present, _⟩ := returned
  simp [matched.descriptors, Observed.project, present] at missing

end Desc.Prepared.ObservedFill

/-- info: 'Desc.Prepared.ObservedFill.Phase' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Phase

/-- info: 'Desc.Prepared.ObservedFill.Phase.active' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Phase.active

/-- info: 'Desc.Prepared.ObservedFill.Boundary' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Boundary

/-- info: 'Desc.Prepared.ObservedFill.Context' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Context

/-- info: 'Desc.Prepared.ObservedFill.Framed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Framed

/-- info: 'Desc.Prepared.ObservedFill.Realizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Realizes

/-- info: 'Desc.Prepared.ObservedFill.Realizes.framed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Realizes.framed

/-- info: 'Desc.Prepared.ObservedFill.Realizes.stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Realizes.stable

/-- info: 'Desc.Prepared.ObservedFill.Position' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Position

/-- info: 'Desc.Prepared.ObservedFill.Position.active' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Position.active

/-- info: 'Desc.Prepared.ObservedFill.Position.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Position.bound

/-- info: 'Desc.Prepared.ObservedFill.Running' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Running

/-- info: 'Desc.Prepared.ObservedFill.Ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Ready

/-- info: 'Desc.Prepared.ObservedFill.segmentStep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.segmentStep

/-- info: 'Desc.Prepared.ObservedFill.fill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.fill

/-- info: 'Desc.Prepared.ObservedFill.Effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Effects

/-- info: 'Desc.Prepared.ObservedFill.Realizes.iteration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Realizes.iteration

/-- info: 'Desc.Prepared.ObservedFill.Realizes.returning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.Realizes.returning

/-- info: 'Desc.Prepared.ObservedFill.laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.laws

/-- info: 'Desc.Prepared.ObservedFill.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.entry

/-- info: 'Desc.Prepared.ObservedFill.append_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.append_copy

/-- info: 'Desc.Prepared.ObservedFill.prefix_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.prefix_realized

/-- info: 'Desc.Prepared.ObservedFill.reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.reach

/-- info: 'Desc.Prepared.ObservedFill.active_step_visible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.active_step_visible

/-- info: 'Desc.Prepared.ObservedFill.outside_successor_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.outside_successor_rejected

/-- info: 'Desc.Prepared.ObservedFill.stalled_cut_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.stalled_cut_rejected

/-- info: 'Desc.Prepared.ObservedFill.lost_return_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ObservedFill.lost_return_rejected

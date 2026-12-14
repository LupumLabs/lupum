import Desc.PreparedNativeFill
import Desc.PreparedBacking

/-! Local native contracts for the emitted scalar loop. `site` describes the
actual control point; `step` is supplied native execution, not an interpreter
defined here. Each step completes one bounded primitive or control operation.
Native realization of these operations and their compiled costs remain premises. -/

open Aeneas Aeneas.Std Result ControlFlow WP
open affectio

namespace Desc.Prepared.NativeScalar

inductive Site (T : Type) where
  | guard (values : alloc.vec.Vec T) (index : Usize)
  | read (values : alloc.vec.Vec T) (index : Usize)
  | push (values : alloc.vec.Vec T) (index : Usize) (value : T)
  | advance (values : alloc.vec.Vec T) (previous next : Usize)
  | returning (values : alloc.vec.Vec T) (index : Usize)
  | returned (values : alloc.vec.Vec T)

def Site.active {T : Type} : Site T → Prop
  | .returned _ => False
  | _ => True

/-- The fixed descriptor must be realized by the same native owner at every site. -/
structure Owner (T H : Type) where
  storage : Backing.Storage
  realizes : H → alloc.vec.Vec T → Backing.Storage → Prop
  frame : H → Prop
  bounded : storage.capacity ≤ Usize.max

def Owner.owns {T H : Type} (owner : Owner T H) (h : H) (values : alloc.vec.Vec T) : Prop :=
  owner.realizes h values owner.storage

/-- A projection of actual configurations; `none` lies outside this scalar segment. -/
structure Boundary (T H : Type) where
  owner : Owner T H
  step : H → H → Prop
  site : H → Option (Site T)

def Invariant {T H : Type} (source : Slice T) (b : Boundary T H) (h : H) : Site T → Prop
  | .guard values index =>
      b.owner.owns h values ∧ b.owner.frame h ∧ index.val ≤ source.val.length ∧
      values.val.length + (source.val.length - index.val) ≤ b.owner.storage.capacity
  | .read values index =>
      b.owner.owns h values ∧ b.owner.frame h ∧ index.val < source.val.length ∧
      values.val.length + (source.val.length - index.val) ≤ b.owner.storage.capacity
  | .push values index value =>
      b.owner.owns h values ∧ b.owner.frame h ∧
      ∃ within : index.val < source.val.length,
        value = source.val[index.val] ∧
        values.val.length + (source.val.length - index.val) ≤ b.owner.storage.capacity
  | .advance values previous next =>
      b.owner.owns h values ∧ b.owner.frame h ∧ next.val = previous.val + 1 ∧
      next.val ≤ source.val.length ∧
      values.val.length + (source.val.length - next.val) ≤ b.owner.storage.capacity
  | .returning values index =>
      b.owner.owns h values ∧ b.owner.frame h ∧ index.val = source.val.length ∧
      values.val.length ≤ b.owner.storage.capacity
  | .returned values => b.owner.owns h values ∧ b.owner.frame h

/-- Progress and correspondence for each named native operation, including all successors. -/
structure Primitives {T H : Type} (source : Slice T) (b : Boundary T H) : Prop where
  progress : ∀ h site, b.site h = some site → site.active → Invariant source b h site →
    ∃ next, b.step h next
  guard : ∀ h next values index, b.site h = some (.guard values index) →
    Invariant source b h (.guard values index) → b.step h next →
    b.site next = some (if index.val < source.val.length then .read values index else .returning values index) ∧
    b.owner.owns next values ∧ b.owner.frame next
  read : ∀ h next values index, b.site h = some (.read values index) →
    Invariant source b h (.read values index) → b.step h next →
    ∃ value, Slice.index_usize source index = ok value ∧
      b.site next = some (.push values index value) ∧ b.owner.owns next values ∧ b.owner.frame next
  push : ∀ h next values index value, b.site h = some (.push values index value) →
    Invariant source b h (.push values index value) → b.step h next →
    ∃ after offset, alloc.vec.Vec.push values value = ok after ∧
      index + 1#usize = ok offset ∧ b.site next = some (.advance after index offset) ∧
      b.owner.owns next after ∧ b.owner.frame next
  advance : ∀ h next values previous offset, b.site h = some (.advance values previous offset) →
    Invariant source b h (.advance values previous offset) → b.step h next →
    b.site next = some (.guard values offset) ∧ b.owner.owns next values ∧ b.owner.frame next
  returning : ∀ h next values index, b.site h = some (.returning values index) →
    Invariant source b h (.returning values index) → b.step h next →
    b.site next = some (.returned values) ∧ b.owner.owns next values ∧ b.owner.frame next

/-- The loop's logical index advances at push synchronization; native increment follows. -/
def Position {T : Type} : Site T → alloc.vec.Vec T → Usize → Nat → Prop
  | .guard values index, current, offset, admin => current = values ∧ offset = index ∧ admin = 2
  | .read values index, current, offset, admin => current = values ∧ offset = index ∧ admin = 1
  | .push values index _, current, offset, admin => current = values ∧ offset = index ∧ admin = 0
  | .advance values _ index, current, offset, admin => current = values ∧ offset = index ∧ admin = 3
  | .returning values index, current, offset, admin => current = values ∧ offset = index ∧ admin = 1
  | .returned _, _, _, _ => False

def segmentStep {T H : Type} (b : Boundary T H) (h next : H) : Prop :=
  b.step h next ∧ ∃ site, b.site h = some site ∧ site.active

def fill {T H : Type} (source : Slice T) (b : Boundary T H) : NativeFill.Boundary T H where
  capacity := b.owner.storage.capacity
  administration := 3
  step := segmentStep b
  owns := b.owner.owns
  frame := b.owner.frame
  running h values index admin := ∃ site,
    b.site h = some site ∧ Invariant source b h site ∧ Position site values index admin
  returned h values := b.site h = some (.returned values) ∧ b.owner.owns h values ∧ b.owner.frame h

theorem laws {T H : Type} (source : Slice T) (b : Boundary T H) (law : Primitives source b) :
    NativeFill.Laws source (fill source b) := by
  constructor
  · exact b.owner.bounded
  · rintro h values index admin ⟨site, located, valid, position⟩
    cases site <;> simp only [Position] at position
    all_goals obtain ⟨rfl, rfl, rfl⟩ := position
    all_goals simp only [Invariant] at valid
    all_goals simp only [fill]
    case guard => exact ⟨valid.2.2.1, valid.2.2.2, by omega, valid.1, valid.2.1⟩
    case read => exact ⟨by omega, valid.2.2.2, by omega, valid.1, valid.2.1⟩
    case push =>
      obtain ⟨within, _, room⟩ := valid.2.2
      exact ⟨by omega, room, by omega, valid.1, valid.2.1⟩
    case advance => exact ⟨valid.2.2.2.1, valid.2.2.2.2, by omega, valid.1, valid.2.1⟩
    case returning => exact ⟨by omega, by simpa [valid.2.2.1] using valid.2.2.2,
      by omega, valid.1, valid.2.1⟩
  · rintro h values ⟨_, owned, framed⟩; exact ⟨owned, framed⟩
  · rintro h values index admin ⟨site, located, valid, position⟩
    have active : site.active := by cases site <;> simp_all [Site.active, Position]
    obtain ⟨next, step⟩ := law.progress h site located active valid
    exact ⟨next, step, site, located, active⟩
  · rintro h next values index admin ⟨site, located, valid, position⟩ ⟨step, active⟩
    cases site with
    | guard values index =>
      obtain ⟨rfl, rfl, rfl⟩ := position
      obtain ⟨following, owned, framed⟩ := law.guard h next values index located valid step
      obtain ⟨_, _, position, room⟩ := valid
      by_cases within : index.val < source.val.length
      · apply NativeFill.Advance.silent (remaining := 1) (by decide)
        exact ⟨.read values index, by simpa [within] using following,
          ⟨owned, framed, within, room⟩, rfl, rfl, rfl⟩
      · apply NativeFill.Advance.silent (remaining := 1) (by decide)
        exact ⟨.returning values index, by simpa [within] using following,
          ⟨owned, framed, by omega, by omega⟩, rfl, rfl, rfl⟩
    | read values index =>
      obtain ⟨rfl, rfl, rfl⟩ := position
      obtain ⟨value, indexed, following, owned, framed⟩ := law.read h next values index located valid step
      obtain ⟨_, _, within, room⟩ := valid
      obtain ⟨actual, call, element⟩ := spec_imp_exists (Slice.index_usize_spec source index within)
      have same : value = actual := Result.ok.inj (indexed.symm.trans call)
      apply NativeFill.Advance.silent (remaining := 0) (by decide)
      exact ⟨.push values index value, following, ⟨owned, framed, within, same.trans element, room⟩,
        rfl, rfl, rfl⟩
    | push values index value =>
      obtain ⟨rfl, rfl, rfl⟩ := position
      obtain ⟨after, offset, pushed, advanced, following, owned, framed⟩ :=
        law.push h next values index value located valid step
      obtain ⟨_, _, within, element, room⟩ := valid
      obtain ⟨expected, expectedOffset, body, appended, distance, _, remaining⟩ :=
        append_copy_step source values index b.owner.storage.capacity b.owner.bounded within room
      have test : index < Slice.len source := by simpa using within
      obtain ⟨actual, indexed, actualElement⟩ := spec_imp_exists (Slice.index_usize_spec source index within)
      have sameElement : actual = value := actualElement.trans element.symm
      have indexedValue := indexed.trans (congrArg Result.ok sameElement)
      have actualBody : desc.prepared.append_copy_loop.body source values index = ok (.cont (after, offset)) := by
        simp [desc.prepared.append_copy_loop.body, test, indexedValue, pushed, advanced]
      have same : after = expected ∧ offset = expectedOffset := by
        simpa only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] using actualBody.symm.trans body
      obtain ⟨sameAfter, sameOffset⟩ := same
      subst expected expectedOffset
      apply NativeFill.Advance.iteration actualBody
      exact ⟨.advance after index offset, following,
        ⟨owned, framed, distance, by omega, remaining⟩, rfl, rfl, rfl⟩
    | advance values previous offset =>
      obtain ⟨rfl, rfl, rfl⟩ := position
      obtain ⟨following, owned, framed⟩ := law.advance h next values previous index located valid step
      apply NativeFill.Advance.silent (remaining := 2) (by decide)
      exact ⟨.guard values index, following, ⟨owned, framed, valid.2.2.2.1, valid.2.2.2.2⟩,
        rfl, rfl, rfl⟩
    | returning values index =>
      obtain ⟨rfl, rfl, rfl⟩ := position
      obtain ⟨following, owned, framed⟩ := law.returning h next values index located valid step
      simp only [Invariant] at valid
      have test : ¬ index < Slice.len source := by simpa using (show ¬ index.val < source.val.length by omega)
      apply NativeFill.Advance.returned
        (by simp [desc.prepared.append_copy_loop.body, test])
      exact ⟨following, owned, framed⟩
    | returned => contradiction
  · rintro h values ⟨located, _, _⟩ next ⟨_, site, other, active⟩
    have same : site = .returned values := Option.some.inj (other.symm.trans located)
    simp [same, Site.active] at active

theorem entry {T H : Type} (source : Slice T) (b : Boundary T H) (h : H)
    (values : alloc.vec.Vec T) (located : b.site h = some (.guard values 0#usize))
    (owned : b.owner.owns h values) (framed : b.owner.frame h)
    (room : values.val.length + source.val.length ≤ b.owner.storage.capacity) :
    (fill source b).running h values 0#usize 2 :=
  ⟨.guard values 0#usize, located, ⟨owned, framed, by simp, by simpa using room⟩, rfl, rfl, rfl⟩

/-- Local read/push/control contracts derive all-path completion of the emitted loop. -/
theorem append_copy {T H : Type} (copy : core.marker.Copy T) (source : Slice T)
    (b : Boundary T H) (law : Primitives source b) (h : H) (values : alloc.vec.Vec T)
    (located : b.site h = some (.guard values 0#usize)) (owned : b.owner.owns h values)
    (framed : b.owner.frame h) (room : values.val.length + source.val.length ≤ b.owner.storage.capacity) :
    NativeFill.MustReturn (segmentStep b) (fun last => ∃ after,
      desc.prepared.append_copy copy values source = ok after ∧
      b.site last = some (.returned after) ∧ b.owner.owns last after ∧ b.owner.frame last ∧
      after.val = values.val ++ source.val) (source.val.length * 4 + 3) h := by
  have complete := NativeFill.append_copy copy source (fill source b) (laws source b law)
    h values 2 (entry source b h values located owned framed room)
  suffices result : NativeFill.MustReturn (segmentStep b) (fun last => ∃ after,
      desc.prepared.append_copy copy values source = ok after ∧
      b.site last = some (.returned after) ∧ b.owner.owns last after ∧ b.owner.frame last ∧
      after.val = values.val ++ source.val) (NativeFill.rank source (fill source b) 0#usize 2) h by
    simpa [NativeFill.rank, fill, Nat.add_assoc] using result
  apply complete.map
  rintro last ⟨after, call, ⟨located, owned, framed⟩, _, _, contents⟩
  exact ⟨after, call, located, owned, framed, contents⟩

/-- Reaching the scalar return does not halt the enclosing native helper. -/
theorem reach {T H : Type} (b : Boundary T H) {post : H → Prop} {budget h}
    (run : NativeFill.MustReturn (segmentStep b) post budget h) :
    NativeFill.MustReach b.step post budget h := by
  induction run with
  | done result _ => exact .done result
  | next progress all ih =>
    obtain ⟨next, step, active⟩ := progress
    exact .next ⟨next, step⟩ (fun following actual => ih following ⟨actual, active⟩)

end Desc.Prepared.NativeScalar

/-- info: 'Desc.Prepared.NativeScalar.Site' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.Site

/-- info: 'Desc.Prepared.NativeScalar.Site.active' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.Site.active

/-- info: 'Desc.Prepared.NativeScalar.Owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.Owner

/-- info: 'Desc.Prepared.NativeScalar.Owner.owns' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.Owner.owns

/-- info: 'Desc.Prepared.NativeScalar.Boundary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.Boundary

/-- info: 'Desc.Prepared.NativeScalar.Invariant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.Invariant

/-- info: 'Desc.Prepared.NativeScalar.Primitives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.Primitives

/-- info: 'Desc.Prepared.NativeScalar.Position' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.Position

/-- info: 'Desc.Prepared.NativeScalar.segmentStep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.segmentStep

/-- info: 'Desc.Prepared.NativeScalar.fill' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.fill

/-- info: 'Desc.Prepared.NativeScalar.laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.laws

/-- info: 'Desc.Prepared.NativeScalar.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.entry

/-- info: 'Desc.Prepared.NativeScalar.append_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.append_copy

/-- info: 'Desc.Prepared.NativeScalar.reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeScalar.reach

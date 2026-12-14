import Issy.GuardFlow.Funs
import Minerva.Verification.CollectionModels

/-! Production guard removal, relative to the shared collection models.

Allocation, destructor effects, and unwind state lie outside these models.
This file proves an analyzer operation, not source-program deadlock freedom.
-/

open Aeneas Aeneas.Std Result WP ControlFlow
open horatio.control.guards
open Minerva.Verification.CollectionModels (mapBefore mapBefore_step mapBefore_done)

namespace Minerva.Verification.Issy.GuardState

deriving instance DecidableEq for horatio.control.guards.Field

theorem field_eq (a b : Field) :
    Field.Insts.CoreCmpPartialEqField.eq a b = ok (decide (a = b)) := by
  cases a with
  | mk av ai =>
    cases b with
    | mk bv bi =>
      cases av <;> cases bv <;>
        simp [Field.Insts.CoreCmpPartialEqField.eq,
          core.option.Option.Insts.CoreCmpPartialEqOption.eq,
          core.cmp.impls.PartialEqUsize.eq]
      all_goals split <;> simp_all

private theorem forget_preserves_held (s t : State) (p : HeldPlace)
    (h : State.forget_discriminants s p = ok t) : t.held = s.held := by
  cases result : State.forget_discriminants_loop
      { start := 0#usize, «end» := alloc.vec.Vec.len s.discriminants }
      s.discriminants p <;>
    simp [State.forget_discriminants, result] at h
  cases h
  rfl

def Contains (a b : HeldPlace) : Prop :=
  a.«local» = b.«local» ∧ a.fields.val <+: b.fields.val

instance (a b : HeldPlace) : Decidable (Contains a b) := by
  unfold Contains
  infer_instance

theorem contains_eq (a b : HeldPlace) :
    HeldPlace.contains a b = ok (decide (Contains a b)) := by
  unfold HeldPlace.contains Contains
  by_cases h : a.«local» = b.«local» <;>
    simp [h, alloc.vec.Vec.deref,
      Minerva.Verification.CollectionModels.startsWith_exact Field.Insts.CoreCmpPartialEqField field_eq]

def keep (p q : HeldPlace) : Bool := decide (¬ Contains p q)

theorem retained_eq (xs : List HeldPlace) (p : HeldPlace) :
    MinervaExtract.retainList
      State.remove.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeldPlaceBool xs p =
      ok ⟨xs.filter (keep p), List.length_filter_le _ _⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [MinervaExtract.retainList,
      State.remove.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeldPlaceBool,
      State.remove.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeldPlaceBool.call_mut,
      contains_eq, bind_tc_ok]
    by_cases h : Contains p x <;> simp_all [keep]

theorem remove_exact (s t : State) (p : HeldPlace)
    (h : State.remove s p = ok t) :
    t.held.entries = s.held.entries.filter (keep p) := by
  simp only [State.remove, alloc.collections.btree.set.BTreeSet.retain,
    retained_eq, bind_tc_ok] at h
  exact congrArg alloc.collections.btree.set.BTreeSet.entries
    (forget_preserves_held _ t p h)

theorem remove_member (s t : State) (p q : HeldPlace)
    (h : State.remove s p = ok t) :
    q ∈ t.held.entries ↔ q ∈ s.held.entries ∧ ¬ Contains p q := by
  rw [remove_exact s t p h]
  simp [keep]

theorem invalidates_exact (origin : Option HeldPlace) (p : HeldPlace) :
    core.option.Option.is_some_and
      State.forget_discriminants.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeldPlaceBool
      origin p = ok (origin.any fun q => decide (Contains p q ∨ Contains q p)) := by
  cases origin with
  | none => rfl
  | some q =>
    simp only [core.option.Option.is_some_and,
      State.forget_discriminants.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeldPlaceBool.call_once,
      contains_eq, bind_tc_ok]
    by_cases h : Contains p q <;> simp [h]

def invalidate (p : HeldPlace) (i : Nat) (origin : Option HeldPlace) : Option HeldPlace :=
  if i = p.«local».val then none
  else if origin.any (fun q => decide (Contains p q ∨ Contains q p)) then none
  else origin

theorem forget_loop_exact (v : alloc.vec.Vec (Option HeldPlace)) (p : HeldPlace) :
    State.forget_discriminants_loop
      {start := 0#usize, «end» := alloc.vec.Vec.len v} v p
      ⦃ out => out.val = v.val.mapIdx (invalidate p) ⦄ := by
  unfold State.forget_discriminants_loop
  apply loop.spec_decr_nat
    (measure := fun state : core.ops.range.Range Std.Usize × alloc.vec.Vec (Option HeldPlace) =>
      state.1.end.val - state.1.start.val)
    (inv := fun state => state.1.start.val ≤ state.1.end.val ∧
      state.1.end.val = v.val.length ∧ state.2.val = mapBefore (invalidate p) v.val state.1.start.val)
    (post := fun out => out.val = v.val.mapIdx (invalidate p))
    (body := fun state => State.forget_discriminants_loop.body p state.1 state.2)
    (x := ({start := 0#usize, «end» := alloc.vec.Vec.len v}, v))
  · rintro ⟨iter, entries⟩ invariant
    dsimp at invariant
    rcases invariant with ⟨ordered, size, mapped⟩
    have entriesLength : entries.val.length = v.val.length := by simp [mapped, mapBefore]
    unfold State.forget_discriminants_loop.body
    step as ⟨opt, next, choice, endpoint⟩
    by_cases active : iter.start.val < iter.end.val
    · simp only [active, ↓reduceIte] at choice
      rcases choice with ⟨selected, advanced⟩
      have within : iter.start.val < v.val.length := by omega
      have current : entries.val[iter.start.val]'(by omega) = v.val[iter.start.val] := by
        simp [mapped, mapBefore]
      have advance := mapBefore_step (invalidate p) v.val iter.start.val within
      simp only [selected]
      split
      · rename_i same
        step as ⟨old, back, oldEq, backEq⟩
        simp only [backEq]
        refine ⟨by scalar_tac, by simpa [endpoint], ?_, by scalar_tac⟩
        simp only [alloc.vec.Vec.set_val_eq, mapped, advanced, advance]
        simp [invalidate, same]
      · rename_i different
        have differentVal : iter.start.val ≠ p.local.val := fun h => different (UScalar.eq_of_val_eq h)
        step as ⟨origin, read⟩
        have source : origin = v.val[iter.start.val] := read.trans current
        simp only [core.option.Option.as_ref, bind_tc_ok, invalidates_exact]
        split
        · rename_i overlap
          step as ⟨old, back, oldEq, backEq⟩
          simp only [backEq]
          refine ⟨by scalar_tac, by simpa [endpoint], ?_, by scalar_tac⟩
          simp only [alloc.vec.Vec.set_val_eq, mapped, advanced, advance]
          simp only [invalidate, differentVal, ↓reduceIte, ← source, overlap]
        · rename_i separate
          simp only [spec_ok]
          refine ⟨by scalar_tac, by simpa [endpoint], ?_, by scalar_tac⟩
          have unchanged : invalidate p iter.start.val v.val[iter.start.val] =
              entries.val[iter.start.val]'(by omega) := by
            rw [current]
            simp only [invalidate, differentVal, ↓reduceIte, ← source, separate, Bool.false_eq_true, ↓reduceIte]
          rw [advanced, advance, unchanged, ← mapped]
          simp
    · simp only [active, ↓reduceIte] at choice
      rcases choice with ⟨selected, stopped⟩
      simp only [selected, spec_ok]
      rw [mapped, mapBefore_done (invalidate p) v.val iter.start.val (by omega)]
  · simp [alloc.vec.Vec.len, mapBefore]
    apply List.ext_getElem?
    intro i
    simp

/-- Forgetting a place preserves held guards and changes only affected cache entries. -/
theorem forget_exact (s : State) (p : HeldPlace) :
    ∃ t, State.forget_discriminants s p = ok t ∧ t.held = s.held ∧
      t.discriminants.val = s.discriminants.val.mapIdx (invalidate p) := by
  obtain ⟨out, returned, mapped⟩ := spec_imp_exists (forget_loop_exact s.discriminants p)
  exact ⟨{s with discriminants := out},
    by simp [State.forget_discriminants, returned], rfl, mapped⟩

/-- Removal terminates in the generated model with exact held-place and cache contents. -/
theorem remove_total (s : State) (p : HeldPlace) :
    ∃ t, State.remove s p = ok t ∧
      t.held.entries = s.held.entries.filter (keep p) ∧
      t.discriminants.val = s.discriminants.val.mapIdx (invalidate p) := by
  obtain ⟨t, returned, _, mapped⟩ := forget_exact
    {s with held := {entries := s.held.entries.filter (keep p)}} p
  have removed : State.remove s p = ok t := by
    simpa [State.remove, alloc.collections.btree.set.BTreeSet.retain,
      retained_eq, bind_tc_ok] using returned
  exact ⟨t, removed, remove_exact s t p removed, mapped⟩

@[step]
theorem remove_spec (s : State) (p : HeldPlace) :
    State.remove s p ⦃ out =>
      out.held.entries = s.held.entries.filter (keep p) ∧
      out.discriminants.val = s.discriminants.val.mapIdx (invalidate p) ⦄ := by
  obtain ⟨out, returned, held, cache⟩ := remove_total s p
  rw [returned]
  exact ⟨held, cache⟩

end Minerva.Verification.Issy.GuardState

/-- info: 'Minerva.Verification.Issy.GuardState.field_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardState.field_eq

/-- info: 'Minerva.Verification.Issy.GuardState.contains_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardState.contains_eq

/-- info: 'Minerva.Verification.Issy.GuardState.retained_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardState.retained_eq

/-- info: 'Minerva.Verification.Issy.GuardState.remove_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardState.remove_exact

/-- info: 'Minerva.Verification.Issy.GuardState.remove_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardState.remove_member

/-- info: 'Minerva.Verification.Issy.GuardState.invalidates_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardState.invalidates_exact

/-- info: 'Minerva.Verification.Issy.GuardState.forget_loop_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardState.forget_loop_exact

/-- info: 'Minerva.Verification.Issy.GuardState.forget_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardState.forget_exact

/-- info: 'Minerva.Verification.Issy.GuardState.remove_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardState.remove_total

/-- info: 'Minerva.Verification.Issy.GuardState.remove_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardState.remove_spec

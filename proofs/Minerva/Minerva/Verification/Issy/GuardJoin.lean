import Minerva.Verification.Issy.GuardState

/-! Production branch joining over a fixed function-local domain.

Held membership is combined by union; cached origins survive only agreement.
The change flag observes stored contents. Relating list equality to native set
identity still requires canonical entries and collection-model adequacy.
-/

open Aeneas Aeneas.Std Result WP ControlFlow
open horatio.control.guards
open Minerva.Verification.Issy.GuardState
open MinervaExtract.CollectionModel

namespace Minerva.Verification.Issy.GuardJoin

open Minerva.Verification.CollectionModels

local instance [DecidableEq T] : DecidableEq (alloc.vec.Vec T) :=
  inferInstanceAs (DecidableEq { _l : List T // _ })
deriving instance DecidableEq for HeldPlace

theorem held_eq (a b : HeldPlace) :
    HeldPlace.Insts.CoreCmpPartialEqHeldPlace.eq a b = ok (decide (a = b)) := by
  cases a with
  | mk al af =>
    cases b with
    | mk bl bf =>
      simp only [HeldPlace.Insts.CoreCmpPartialEqHeldPlace.eq,
        vecEq_exact Field.Insts.CoreCmpPartialEqField field_eq]
      by_cases same : al = bl <;> simp [same, alloc.vec.Vec, Subtype.ext_iff]

private theorem field_clone (v : Field) : Field.Insts.CoreCloneClone.clone v = ok v := by
  cases v with
  | mk variant index =>
    cases variant <;> rfl

private theorem held_clone (v : HeldPlace) : HeldPlace.Insts.CoreCloneClone.clone v = ok v := by
  simp [HeldPlace.Insts.CoreCloneClone.clone, vecClone_exact Field.Insts.CoreCloneClone field_clone, lift]

private theorem option_clone (v : Option HeldPlace) :
    core.option.Option.Insts.CoreCloneClone.clone HeldPlace.Insts.CoreCloneClone v = ok v := by
  cases v <;> simp [core.option.Option.Insts.CoreCloneClone.clone, held_clone]

private theorem state_clone (s : State) : State.Insts.CoreCloneClone.clone s = ok s := by
  simp [State.Insts.CoreCloneClone.clone,
    alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone,
    vecClone_exact (horatio.core.option.Option.Insts.CoreCloneClone HeldPlace.Insts.CoreCloneClone) option_clone]

private theorem scalar_cmp (a b : Usize) :
    ∃ o, core.cmp.OrdUsize.cmp a b = ok o ∧ (o = .eq ↔ a = b) := by
  refine ⟨compare a.val b.val, rfl, ?_⟩
  rw [compare_eq_iff_eq]
  exact ⟨UScalar.eq_of_val_eq, fun h => congrArg UScalar.val h⟩

private theorem field_cmp (a b : Field) :
    ∃ o, Field.Insts.CoreCmpOrd.cmp a b = ok o ∧ (o = .eq ↔ a = b) := by
  cases a with
  | mk av ai =>
    cases b with
    | mk bv bi =>
      obtain ⟨o, returned, reflect⟩ := optionCmp_total core.cmp.OrdUsize scalar_cmp av bv
      simp only [Field.Insts.CoreCmpOrd.cmp, returned, bind_tc_ok]
      cases o with
      | lt => exact ⟨.lt, rfl, by simp_all⟩
      | gt => exact ⟨.gt, rfl, by simp_all⟩
      | eq =>
        have same := reflect.mp rfl
        subst bv
        obtain ⟨o, returned, reflect⟩ := scalar_cmp ai bi
        exact ⟨o, returned, by simpa using reflect⟩

theorem held_cmp (a b : HeldPlace) :
    ∃ o, HeldPlace.Insts.CoreCmpOrd.cmp a b = ok o ∧ (o = .eq ↔ a = b) := by
  cases a with
  | mk al af =>
    cases b with
    | mk bl bf =>
      obtain ⟨o, returned, reflect⟩ := scalar_cmp al bl
      have compared : core.cmp.impls.OrdUsize.cmp al bl = o := by
        simpa [core.cmp.OrdUsize, liftFun2, lift] using returned
      simp only [HeldPlace.Insts.CoreCmpOrd.cmp, compared, lift, bind_tc_ok,
        alloc.vec.Vec.Insts.CoreCmpOrd.cmp]
      cases o with
      | lt => exact ⟨.lt, rfl, by simp_all⟩
      | gt => exact ⟨.gt, rfl, by simp_all⟩
      | eq =>
        have same := reflect.mp rfl
        subst bl
        obtain ⟨o, returned, reflect⟩ := compareLists_total Field.Insts.CoreCmpOrd field_cmp af.val bf.val
        refine ⟨o, returned, ?_⟩
        simpa only [HeldPlace.mk.injEq, true_and, alloc.vec.Vec, Subtype.ext_iff] using reflect

theorem state_eq (a b : State) :
    State.Insts.CoreCmpPartialEqState.eq a b =
      ok (decide (a.held.entries = b.held.entries ∧ a.discriminants.val = b.discriminants.val)) := by
  simp only [State.Insts.CoreCmpPartialEqState.eq,
    alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq,
    listEq_exact HeldPlace.Insts.CoreCmpPartialEqHeldPlace held_eq, bind_tc_ok]
  rw [vecEq_exact _ (optionEq_exact _ held_eq)]
  by_cases same : a.held.entries = b.held.entries <;>
    simp [same]

theorem union_loop (iter : alloc.collections.btree.set.Iter HeldPlace) (s : State) :
    State.join_loop0 iter s ⦃ out => out.discriminants = s.discriminants ∧
      ∀ q, q ∈ out.held.entries ↔ q ∈ s.held.entries ∨ q ∈ iter.remaining ⦄ := by
  unfold State.join_loop0
  apply loop.spec_decr_nat
    (measure := fun state : alloc.collections.btree.set.Iter HeldPlace × State => state.1.remaining.length)
    (inv := fun state => state.2.discriminants = s.discriminants ∧
      ∀ q, q ∈ state.2.held.entries ∨ q ∈ state.1.remaining ↔
        q ∈ s.held.entries ∨ q ∈ iter.remaining)
    (post := fun out => out.discriminants = s.discriminants ∧
      ∀ q, q ∈ out.held.entries ↔ q ∈ s.held.entries ∨ q ∈ iter.remaining)
    (body := fun state => State.join_loop0.body state.1 state.2)
    (x := (iter, s))
  · rintro ⟨⟨remaining⟩, current⟩ ⟨cache, members⟩
    cases remaining with
    | nil =>
      simpa [State.join_loop0.body,
        alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
        spec_ok] using And.intro cache members
    | cons leaf rest =>
      obtain ⟨added, entries, returned, member⟩ := insertSet_members HeldPlace.Insts.CoreCmpOrd held_cmp leaf current.held.entries
      have body : State.join_loop0.body ⟨leaf :: rest⟩ current =
          ok (cont (⟨rest⟩, { current with held := ⟨entries⟩ })) := by
        simp [State.join_loop0.body,
          alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
          held_clone, alloc.collections.btree.set.BTreeSet.insert, returned]
      rw [body]
      simp only [spec_ok]
      refine ⟨⟨cache, ?_⟩, by simp⟩
      intro q
      have old := members q
      simp only [List.mem_cons] at old
      simpa only [member, or_assoc, or_left_comm] using old
  · exact ⟨rfl, fun _ => Iff.rfl⟩

def agree [DecidableEq T] (a b : Option T) : Option T := if a = b then a else none

theorem agree_self [DecidableEq T] (a : Option T) : agree a a = a := by simp [agree]

theorem agree_comm [DecidableEq T] (a b : Option T) : agree a b = agree b a := by
  by_cases same : a = b <;> simp_all [agree, eq_comm]

theorem agree_assoc [DecidableEq T] (a b c : Option T) :
    agree (agree a b) c = agree a (agree b c) := by
  cases a <;> cases b <;> cases c <;> simp [agree]
  split_ifs <;> simp_all

private theorem option_ne (a b : Option HeldPlace) :
    core.cmp.PartialEq.ne.trait_default
      (horatio.core.option.Option.Insts.CoreCmpPartialEqOption HeldPlace.Insts.CoreCmpPartialEqHeldPlace)
      a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    optionEq_exact HeldPlace.Insts.CoreCmpPartialEqHeldPlace held_eq]

theorem cache_loop (left right : alloc.vec.Vec (Option HeldPlace))
    (sameSize : left.val.length = right.val.length) :
    State.join_loop1 {start := 0#usize, «end» := alloc.vec.Vec.len left} left right
      ⦃ out => out.val = left.val.zipWith agree right.val ⦄ := by
  let merged := fun (i : Nat) (value : Option HeldPlace) => agree value (right.val[i]?.getD none)
  have finished : left.val.mapIdx merged = left.val.zipWith agree right.val := by
    apply List.ext_getElem
    · simp [sameSize]
    · intro i hl hr
      have within : i < right.val.length := by simpa [sameSize] using hl
      simp [merged, within]
  unfold State.join_loop1
  apply loop.spec_decr_nat
    (measure := fun state : core.ops.range.Range Std.Usize × alloc.vec.Vec (Option HeldPlace) =>
      state.1.end.val - state.1.start.val)
    (inv := fun state => state.1.start.val ≤ state.1.end.val ∧
      state.1.end.val = left.val.length ∧ state.2.val = mapBefore merged left.val state.1.start.val)
    (post := fun out => out.val = left.val.zipWith agree right.val)
    (body := fun state => State.join_loop1.body right state.1 state.2)
    (x := ({start := 0#usize, «end» := alloc.vec.Vec.len left}, left))
  · rintro ⟨iter, entries⟩ invariant
    dsimp at invariant
    rcases invariant with ⟨ordered, size, mapped⟩
    have entriesLength : entries.val.length = left.val.length := by simp [mapped, mapBefore]
    unfold State.join_loop1.body
    step as ⟨opt, next, choice, endpoint⟩
    by_cases active : iter.start.val < iter.end.val
    · simp only [active, ↓reduceIte] at choice
      rcases choice with ⟨selected, advanced⟩
      have within : iter.start.val < left.val.length := by omega
      have withinRight : iter.start.val < right.val.length := by omega
      have current : entries.val[iter.start.val]'(by omega) = left.val[iter.start.val] := by
        simp [mapped, mapBefore]
      have advance := mapBefore_step merged left.val iter.start.val within
      simp only [selected]
      step as ⟨a, readA⟩
      step as ⟨b, readB⟩
      have source : a = left.val[iter.start.val] := readA.trans current
      have merger : merged iter.start.val left.val[iter.start.val] = agree a b := by
        simp [merged, withinRight, ← source, readB]
      simp only [option_ne, bind_tc_ok, decide_eq_true_eq]
      split
      · rename_i different
        step as ⟨old, back, oldEq, backEq⟩
        simp only [backEq]
        refine ⟨by scalar_tac, by simpa [endpoint], ?_, by scalar_tac⟩
        simp only [alloc.vec.Vec.set_val_eq, mapped, advanced, advance, merger]
        simp [agree, different]
      · rename_i same
        simp only [spec_ok]
        refine ⟨by scalar_tac, by simpa [endpoint], ?_, by scalar_tac⟩
        have unchanged : merged iter.start.val left.val[iter.start.val] =
            entries.val[iter.start.val]'(by omega) := by
          rw [merger, ← readA]
          simp_all [agree]
        rw [advanced, advance, unchanged, ← mapped]
        simp
    · simp only [active, ↓reduceIte] at choice
      rcases choice with ⟨selected, stopped⟩
      simp only [selected, spec_ok]
      rw [mapped, mapBefore_done merged left.val iter.start.val (by omega), finished]
  · simp [alloc.vec.Vec.len, mapBefore]
    apply List.ext_getElem?
    intro i
    simp

theorem join_total (self other : State)
    (sameSize : self.discriminants.val.length = other.discriminants.val.length) :
    ∃ changed out, State.join self other = ok (changed, out) ∧
      (∀ q, q ∈ out.held.entries ↔ q ∈ self.held.entries ∨ q ∈ other.held.entries) ∧
      out.discriminants.val = self.discriminants.val.zipWith agree other.discriminants.val ∧
      changed = decide (out.held.entries ≠ self.held.entries ∨
        out.discriminants.val ≠ self.discriminants.val) := by
  obtain ⟨merged, united, cache, members⟩ := spec_imp_exists (union_loop ⟨other.held.entries⟩ self)
  obtain ⟨bound, bounded, boundEq⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec
      (alloc.vec.Vec.len merged.discriminants) (alloc.vec.Vec.len other.discriminants))
  have endpoint : bound = alloc.vec.Vec.len self.discriminants := by
    apply UScalar.eq_of_val_eq
    simp [boundEq, cache, sameSize]
  rw [endpoint, cache] at bounded
  obtain ⟨out, returned, mapped⟩ := spec_imp_exists (cache_loop self.discriminants other.discriminants sameSize)
  refine ⟨decide (merged.held.entries ≠ self.held.entries ∨ out.val ≠ self.discriminants.val),
    {merged with discriminants := out}, ?_, members, mapped, rfl⟩
  simp only [State.join, state_clone,
    SharedABTreeSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
    united, bind_tc_ok, bounded, cache, returned]
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, state_eq]

@[step]
theorem join_spec (self other : State)
    (sameSize : self.discriminants.val.length = other.discriminants.val.length) :
    State.join self other ⦃ result =>
      (∀ q, q ∈ result.2.held.entries ↔ q ∈ self.held.entries ∨ q ∈ other.held.entries) ∧
      result.2.discriminants.val = self.discriminants.val.zipWith agree other.discriminants.val ∧
      result.1 = decide (result.2.held.entries ≠ self.held.entries ∨
        result.2.discriminants.val ≠ self.discriminants.val) ⦄ := by
  obtain ⟨changed, out, returned, held, cache, flag⟩ := join_total self other sameSize
  rw [returned]
  exact ⟨held, cache, flag⟩

-- Composes the registered rules without unfolding either generated operation.
example (s t : State) (p : HeldPlace)
    (sameSize : s.discriminants.val.length = t.discriminants.val.length) :
    (do let removed ← State.remove s p; State.join removed t)
      ⦃ out => ∀ q, q ∈ out.2.held.entries ↔
        (q ∈ s.held.entries ∧ keep p q = true) ∨ q ∈ t.held.entries ⦄ := by
  step as ⟨removed, held, cache⟩
  have sizes : removed.discriminants.val.length = t.discriminants.val.length := by
    simpa [cache] using sameSize
  step as ⟨out, members, joined, changed⟩
  simpa [held] using members _

end Minerva.Verification.Issy.GuardJoin

/-- info: 'Minerva.Verification.Issy.GuardJoin.held_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardJoin.held_eq

/-- info: 'Minerva.Verification.Issy.GuardJoin.held_cmp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardJoin.held_cmp

/-- info: 'Minerva.Verification.Issy.GuardJoin.state_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardJoin.state_eq

/-- info: 'Minerva.Verification.Issy.GuardJoin.union_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardJoin.union_loop

/-- info: 'Minerva.Verification.Issy.GuardJoin.agree_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardJoin.agree_self

/-- info: 'Minerva.Verification.Issy.GuardJoin.agree_comm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardJoin.agree_comm

/-- info: 'Minerva.Verification.Issy.GuardJoin.agree_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardJoin.agree_assoc

/-- info: 'Minerva.Verification.Issy.GuardJoin.cache_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardJoin.cache_loop

/-- info: 'Minerva.Verification.Issy.GuardJoin.join_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardJoin.join_total

/-- info: 'Minerva.Verification.Issy.GuardJoin.join_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.GuardJoin.join_spec

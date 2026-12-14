import DotFun.CausalMerge.FunsExternal

open Aeneas Aeneas.Std Result
open minerva
open alloc.collections.btree.map alloc.collections.btree.map.entry

namespace Minerva.Verification.DotFunCausalMergePrimitives

theorem occupied_lazy {K V A F : Type} (ord : core.cmp.Ord K)
    (cloneA : core.clone.Clone A) (callback : core.ops.function.FnOnce F Unit V)
    (cursor : OccupiedEntry K V A) (state : F) :
    Entry.or_insert_with ord cloneA callback (.Occupied cursor) state =
      ok (cursor.value, fun replacement => .Occupied { cursor with value := replacement }) := rfl

theorem occupied_writeback {K V A F : Type} (ord : core.cmp.Ord K)
    (cloneA : core.clone.Clone A) (callback : core.ops.function.FnOnce F Unit V)
    (cursor : OccupiedEntry K V A) (state : F) (replacement : V) :
    (do
      let (_, back) ← Entry.or_insert_with ord cloneA callback (.Occupied cursor) state
      ok (VersionVector.CollectionModel.rebuild (back replacement))) =
      ok ({ entries := cursor.before ++ (cursor.key, replacement) :: cursor.after } : BTreeMap K V A) := rfl

theorem vacant_writeback {K V A F : Type} (ord : core.cmp.Ord K)
    (cloneA : core.clone.Clone A) (callback : core.ops.function.FnOnce F Unit V)
    (cursor : VacantEntry K V A) (state : F) (replacement : V) :
    (do
      let (produced, back) ← Entry.or_insert_with ord cloneA callback (.Vacant cursor) state
      ok (produced, VersionVector.CollectionModel.rebuild (back replacement))) =
    (do
      let produced ← callback.call_once state ()
      ok (produced, ({ entries := cursor.before ++ (cursor.key, replacement) :: cursor.after } : BTreeMap K V A))) := by
  cases result : callback.call_once state () <;>
    simp [Entry.or_insert_with, Entry.or_insert, result, VersionVector.CollectionModel.rebuild]

theorem vacant_failure {K V A F : Type} (ord : core.cmp.Ord K)
    (cloneA : core.clone.Clone A) (callback : core.ops.function.FnOnce F Unit V)
    (cursor : VacantEntry K V A) (state : F) (error : Error)
    (failed : callback.call_once state () = fail error) :
    Entry.or_insert_with ord cloneA callback (.Vacant cursor) state = fail error := by
  simp [Entry.or_insert_with, failed]

theorem vacant_divergence {K V A F : Type} (ord : core.cmp.Ord K)
    (cloneA : core.clone.Clone A) (callback : core.ops.function.FnOnce F Unit V)
    (cursor : VacantEntry K V A) (state : F)
    (diverged : callback.call_once state () = div) :
    Entry.or_insert_with ord cloneA callback (.Vacant cursor) state = div := by
  simp [Entry.or_insert_with, diverged]

theorem retain_empty {F K V : Type}
    (callback : core.ops.function.FnMut_MutArgs_21 F K V Bool) (state : F) :
    DotFun.CausalMerge.CollectionModel.retainEntries callback state [] = ok [] := rfl

theorem retain_step {F K V : Type}
    (callback : core.ops.function.FnMut_MutArgs_21 F K V Bool) (state : F)
    (key : K) (value : V) (rest : List (K × V)) :
    DotFun.CausalMerge.CollectionModel.retainEntries callback state ((key, value) :: rest) =
    (do
      let (keep, next, updated) ← callback.call_mut state (key, value)
      let following ← DotFun.CausalMerge.CollectionModel.retainEntries callback next rest
      if keep then ok ((key, updated) :: following) else ok following) := rfl

/-- The discarded first row still advances callback state; surviving rows retain
the values written back in the actual source order. -/
def changing : core.ops.function.FnMut_MutArgs_21 Nat Nat Nat Bool where
  FnOnce_MutArgs_20Inst := {
    call_once := fun state (_, value) => ok (value != 0, value + state)
  }
  call_mut := fun state (_, value) => ok (value != 0, state + 1, value + state)

theorem retain_changed_state_and_values :
    DotFun.CausalMerge.CollectionModel.retainEntries changing 5
      [(10, 0), (20, 3), (30, 4)] = ok [(20, 9), (30, 11)] := rfl

theorem retain_failure {F K V : Type}
    (callback : core.ops.function.FnMut_MutArgs_21 F K V Bool) (state : F)
    (key : K) (value : V) (rest : List (K × V)) (error : Error)
    (failed : callback.call_mut state (key, value) = fail error) :
    DotFun.CausalMerge.CollectionModel.retainEntries callback state ((key, value) :: rest) = fail error := by
  simp [DotFun.CausalMerge.CollectionModel.retainEntries, failed]

theorem retain_divergence {F K V : Type}
    (callback : core.ops.function.FnMut_MutArgs_21 F K V Bool) (state : F)
    (key : K) (value : V) (rest : List (K × V))
    (diverged : callback.call_mut state (key, value) = div) :
    DotFun.CausalMerge.CollectionModel.retainEntries callback state ((key, value) :: rest) = div := by
  simp [DotFun.CausalMerge.CollectionModel.retainEntries, diverged]

theorem retain_following_failure {F K V : Type}
    (callback : core.ops.function.FnMut_MutArgs_21 F K V Bool) (state next : F)
    (key : K) (value updated : V) (selected : Bool) (rest : List (K × V)) (error : Error)
    (called : callback.call_mut state (key, value) = ok (selected, next, updated))
    (failed : DotFun.CausalMerge.CollectionModel.retainEntries callback next rest = fail error) :
    DotFun.CausalMerge.CollectionModel.retainEntries callback state ((key, value) :: rest) = fail error := by
  simp [DotFun.CausalMerge.CollectionModel.retainEntries, called, failed]

theorem retain_following_divergence {F K V : Type}
    (callback : core.ops.function.FnMut_MutArgs_21 F K V Bool) (state next : F)
    (key : K) (value updated : V) (selected : Bool) (rest : List (K × V))
    (called : callback.call_mut state (key, value) = ok (selected, next, updated))
    (diverged : DotFun.CausalMerge.CollectionModel.retainEntries callback next rest = div) :
    DotFun.CausalMerge.CollectionModel.retainEntries callback state ((key, value) :: rest) = div := by
  simp [DotFun.CausalMerge.CollectionModel.retainEntries, called, diverged]

end Minerva.Verification.DotFunCausalMergePrimitives

/-- info: 'Minerva.Verification.DotFunCausalMergePrimitives.occupied_lazy' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergePrimitives.occupied_lazy
/-- info: 'Minerva.Verification.DotFunCausalMergePrimitives.occupied_writeback' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergePrimitives.occupied_writeback
/-- info: 'Minerva.Verification.DotFunCausalMergePrimitives.vacant_writeback' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergePrimitives.vacant_writeback
/-- info: 'Minerva.Verification.DotFunCausalMergePrimitives.vacant_failure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergePrimitives.vacant_failure
/-- info: 'Minerva.Verification.DotFunCausalMergePrimitives.vacant_divergence' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergePrimitives.vacant_divergence
/-- info: 'Minerva.Verification.DotFunCausalMergePrimitives.retain_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergePrimitives.retain_empty
/-- info: 'Minerva.Verification.DotFunCausalMergePrimitives.retain_step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergePrimitives.retain_step
/-- info: 'Minerva.Verification.DotFunCausalMergePrimitives.retain_changed_state_and_values' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergePrimitives.retain_changed_state_and_values
/-- info: 'Minerva.Verification.DotFunCausalMergePrimitives.retain_failure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergePrimitives.retain_failure
/-- info: 'Minerva.Verification.DotFunCausalMergePrimitives.retain_divergence' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergePrimitives.retain_divergence
/-- info: 'Minerva.Verification.DotFunCausalMergePrimitives.retain_following_failure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergePrimitives.retain_following_failure
/-- info: 'Minerva.Verification.DotFunCausalMergePrimitives.retain_following_divergence' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergePrimitives.retain_following_divergence

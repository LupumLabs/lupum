import Minerva.Verification.DotFunCausalMerge

open Aeneas Aeneas.Std Result
open minerva metis.dot_fun.store.ExcludedTraitImpl_0
open Minerva.Verification.DotFunCausalMerge
open Minerva.Verification.DotFunCausalMergeEntries

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Minerva.Verification.DotFunCausalMergeExamples

local instance : LinearOrder Dot := dotOrder

def one : Dot := { station := 1#u32, counter := ⟨1#u64, by decide⟩ }
def two : Dot := { station := 1#u32, counter := ⟨2#u64, by decide⟩ }
def remote : Dot := { station := 2#u32, counter := ⟨1#u64, by decide⟩ }
def empty : Store Std.U8 := { entries := { entries := [] } }
def first : Store Std.U8 := { entries := { entries := [(one, 7#u8)] } }
def conflict : Store Std.U8 := { entries := { entries := [(one, 99#u8)] } }
def fresh : Store Std.U8 := { entries := { entries := [(two, 11#u8), (remote, 13#u8)] } }
def combined : Store Std.U8 :=
  { entries := { entries := [(one, 7#u8), (two, 11#u8), (remote, 13#u8)] } }
def noContext : metis.dot_set.DotSet := { stations := { entries := [] } }
def removed : metis.dot_set.DotSet :=
  { stations := { entries := [(1#u32, { floor := 1#u64, above := { entries := [] } })] } }

theorem one_before_two : one < two := by decide
theorem two_before_remote : two < remote := by decide
theorem one_before_remote : one < remote := lt_trans one_before_two two_before_remote

theorem empty_canonical : Canonical empty := by simp [Canonical, Ordered, empty]
theorem first_canonical : Canonical first := by simp [Canonical, Ordered, first]
theorem conflict_canonical : Canonical conflict := by simp [Canonical, Ordered, conflict]
theorem fresh_canonical : Canonical fresh := by
  norm_num [Canonical, Ordered, fresh, dotOrder, key, one, two, remote, dot_lt_iff]

theorem no_context (dot : Dot) : contextRead noContext dot = false := rfl
theorem removed_one : contextRead removed one = true := rfl

private theorem both_return (left right expected : Store Std.U8)
    (left_context right_context : metis.dot_set.DotSet)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (pureReturned : causal_merge core.clone.CloneU8 left left_context right right_context = ok expected) :
    merge_contact.dot_fun_inplace left left_context right right_context = ok expected ∧
      merge_contact.dot_fun_pure left left_context right right_context = ok expected :=
  ⟨(merge_from_eq_pure core.clone.CloneU8 clone_u8_normal left right left_context right_context
      leftCanonical rightCanonical).trans pureReturned, pureReturned⟩

/-- Equal keys with deliberately conflicting payloads keep the left value. -/
theorem conflicting_payloads_keep_left :
    merge_contact.dot_fun_inplace first noContext conflict noContext = ok first ∧
      merge_contact.dot_fun_pure first noContext conflict noContext = ok first := by
  apply both_return first conflict first noContext noContext first_canonical conflict_canonical
  rw [pure_retain_then_incoming core.clone.CloneU8 clone_u8_normal _ _ _ _ first_canonical]
  simp [first, conflict, keep, DotFunCausalMergeEntries.read, no_context, pure_loop1_step _ clone_u8_normal,
    pure_loop1_done]

/-- An empty incoming store still carries removal context. -/
theorem context_only_removal :
    merge_contact.dot_fun_inplace first noContext empty removed = ok empty ∧
      merge_contact.dot_fun_pure first noContext empty removed = ok empty := by
  apply both_return first empty empty noContext removed first_canonical empty_canonical
  rw [pure_retain_then_incoming core.clone.CloneU8 clone_u8_normal _ _ _ _ first_canonical]
  simp [first, empty, keep, DotFunCausalMergeEntries.read, removed_one, pure_loop1_done]

/-- The original receiver context suppresses stale replay into an empty map. -/
theorem stale_replay_does_not_resurrect :
    merge_contact.dot_fun_inplace empty removed first noContext = ok empty ∧
      merge_contact.dot_fun_pure empty removed first noContext = ok empty := by
  apply both_return empty first empty removed noContext empty_canonical first_canonical
  rw [pure_retain_then_incoming core.clone.CloneU8 clone_u8_normal _ _ _ _ empty_canonical]
  simp [first, empty, DotFunCausalMergeEntries.read, removed_one, pure_loop1_step _ clone_u8_normal,
    pure_loop1_done]

/-- Fresh incoming payloads are inserted in the existing native key order. -/
theorem fresh_incoming_payloads :
    merge_contact.dot_fun_inplace first noContext fresh noContext = ok combined ∧
      merge_contact.dot_fun_pure first noContext fresh noContext = ok combined := by
  apply both_return first fresh combined noContext noContext first_canonical fresh_canonical
  rw [pure_retain_then_incoming core.clone.CloneU8 clone_u8_normal _ _ _ _ first_canonical]
  simp [first, fresh, combined, keep, DotFunCausalMergeEntries.read, no_context, write,
    ne_of_gt one_before_two, ne_of_gt one_before_remote, ne_of_gt two_before_remote,
    not_lt_of_gt one_before_two, not_lt_of_gt one_before_remote, not_lt_of_gt two_before_remote,
    pure_loop1_step _ clone_u8_normal, pure_loop1_done]

def failThunk : core.ops.function.FnOnce Unit Unit Std.U8 where
  call_once := fun _ _ => fail .panic

def occupied : alloc.collections.btree.map.entry.OccupiedEntry Dot Std.U8 Global :=
  { before := [], key := one, value := 7#u8, after := [] }

/-- An occupied entry does not execute a failing default thunk. -/
theorem occupied_skips_failure :
    alloc.collections.btree.map.entry.Entry.or_insert_with metis.dot.Dot.Insts.CoreCmpOrd
      core.core.clone.CloneGlobal failThunk (.Occupied occupied) () =
      ok (7#u8, fun replacement => .Occupied { occupied with value := replacement }) := rfl

/-- Returning the old map after a backward replacement would violate the
primitive contract; this closed control checks the consumed loan result. -/
theorem faulty_occupied_writeback_is_detected :
    (do
      let (_, back) ← alloc.collections.btree.map.entry.Entry.or_insert_with
        metis.dot.Dot.Insts.CoreCmpOrd core.core.clone.CloneGlobal failThunk (.Occupied occupied) ()
      ok (VersionVector.CollectionModel.rebuild (back 9#u8))) ≠
      ok ({ entries := [(one, 7#u8)] } : Map Std.U8) := by
  change ok ({ entries := [(one, 9#u8)] } : Map Std.U8) ≠ ok ({ entries := [(one, 7#u8)] } : Map Std.U8)
  intro same
  have rows := congrArg (fun result : Result (Map Std.U8) =>
    match result with
    | ok map => map.entries.map (fun row : Dot × Std.U8 => row.2.val)
    | _ => []) same
  norm_num at rows

end Minerva.Verification.DotFunCausalMergeExamples

/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.one_before_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.one_before_two
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.two_before_remote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.two_before_remote
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.one_before_remote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.one_before_remote
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.empty_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.empty_canonical
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.first_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.first_canonical
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.conflict_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.conflict_canonical
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.fresh_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.fresh_canonical
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.no_context' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.no_context
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.removed_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.removed_one
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.conflicting_payloads_keep_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.conflicting_payloads_keep_left
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.context_only_removal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.context_only_removal
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.stale_replay_does_not_resurrect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.stale_replay_does_not_resurrect
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.fresh_incoming_payloads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.fresh_incoming_payloads
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.occupied_skips_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.occupied_skips_failure
/-- info: 'Minerva.Verification.DotFunCausalMergeExamples.faulty_occupied_writeback_is_detected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMergeExamples.faulty_occupied_writeback_is_detected

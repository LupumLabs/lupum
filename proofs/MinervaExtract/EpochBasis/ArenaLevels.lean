/- Internal levels preserve the ordered unfolding and consume one arena slot per group. -/
import EpochBasis.ArenaMeasures

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.ArenaLevels

abbrev Thread := SlotFold.Thread
abbrev Tree := SlotTraversal.Tree

/-- Only the final group may be short; child order and branch effects remain explicit. -/
inductive BuiltLevel (before : Thread) : Thread → List Tree → List Tree → Prop where
  | nil : BuiltLevel before before [] []
  | snoc {middle after : Thread} {forest processed group : List Tree}
      {id : Std.U32} {children : alloc.vec.Vec Std.U32} {nodes : List SlotTraversal.Node}
      (previous : BuiltLevel before middle forest processed)
      (aligned : processed.length = 8 * forest.length)
      (built : ArenaBranches.BuiltBranch middle after id children nodes)
      (order : children.val = group.map SlotTraversal.Tree.id)
      (measured : ∀ tree ∈ group, ArenaMeasures.Measured middle tree) :
      BuiltLevel before after (forest ++ [SlotTraversal.Tree.branch id group]) (processed ++ group)

def branchCount (length : Nat) : Nat := (length + 7) / 8

private theorem count_drop (length : Nat) (nonempty : 0 < length) :
    branchCount length = branchCount (length - 8) + 1 := by
  unfold branchCount
  omega

/-- One level reserves enough space for itself and all subsequent levels. -/
theorem count_budget (length : Nat) (multiple : 1 < length) :
    0 < branchCount length ∧ branchCount length < length ∧ 2 * branchCount length ≤ length := by
  unfold branchCount
  omega

theorem BuiltLevel.frame {before after : Thread} {forest input : List Tree}
    (built : BuiltLevel before after forest input) :
    after.nodes.val.length = before.nodes.val.length + forest.length ∧
      after.free = before.free ∧ ArenaAllocation.RetainsMetadata before after := by
  induction built with
  | nil => exact ⟨by simp, rfl, rfl, rfl, rfl⟩
  | snoc previous aligned step order measured ih =>
      obtain ⟨size, free, root, index, regions⟩ := ih
      obtain ⟨keptRoot, keptIndex, keptRegions⟩ := step.metadata
      exact ⟨by simp [step.size, size, Nat.add_assoc], step.free.trans free,
        keptRoot.trans root, keptIndex.trans index, keptRegions.trans regions⟩

theorem BuiltLevel.preserves {before after : Thread} {forest input : List Tree}
    (built : BuiltLevel before after forest input) (tree : Tree)
    (measured : ArenaMeasures.Measured before tree) : ArenaMeasures.Measured after tree := by
  induction built with
  | nil => exact measured
  | snoc previous aligned step order groupMeasured ih => exact ArenaMeasures.branch_preserves step tree ih

theorem BuiltLevel.measured {before after : Thread} {forest input : List Tree}
    (built : BuiltLevel before after forest input) : ∀ tree ∈ forest, ArenaMeasures.Measured after tree := by
  induction built with
  | nil => simp
  | snoc previous aligned step order groupMeasured ih =>
      intro tree present
      rcases List.mem_append.mp present with old | added
      · exact ArenaMeasures.branch_preserves step tree (ih tree old)
      · simp only [List.mem_singleton] at added
        subst tree
        exact ArenaMeasures.branch_measured step _ order groupMeasured

theorem BuiltLevel.entries {before after : Thread} {forest input : List Tree}
    (built : BuiltLevel before after forest input) : SlotTraversal.entries forest = SlotTraversal.entries input := by
  induction built with
  | nil => rfl
  | snoc previous aligned step order measured ih =>
      simpa [SlotTraversal.entries, SlotTraversal.Tree.entries, List.flatMap_append] using ih

theorem BuiltLevel.measures {before after : Thread} {forest input : List Tree}
    (built : BuiltLevel before after forest input) :
    (forest.map ArenaMeasures.slots).sum = (input.map ArenaMeasures.slots).sum ∧
      (forest.map ArenaMeasures.visible).sum = (input.map ArenaMeasures.visible).sum := by
  induction built with
  | nil => exact ⟨rfl, rfl⟩
  | snoc previous aligned step order measured ih =>
      simpa [List.map_append, List.sum_append, ArenaMeasures.slots, ArenaMeasures.visible] using ih

theorem BuiltLevel.work {before after : Thread} {forest input : List Tree}
    (built : BuiltLevel before after forest input) :
    SlotTraversal.work forest = SlotTraversal.work input + forest.length := by
  induction built with
  | nil => rfl
  | snoc previous aligned step order measured ih =>
      simp only [SlotTraversal.work, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, SlotTraversal.Tree.work, List.length_append, List.length_singleton] at *
      omega

theorem BuiltLevel.ids {before after : Thread} {forest input : List Tree}
    (built : BuiltLevel before after forest input) :
    forest.map (fun tree => tree.id.val) = List.range' before.nodes.val.length forest.length := by
  induction built with
  | nil => simp
  | snoc previous aligned step order measured ih =>
      have position := step.identifier.trans previous.frame.1
      simpa [List.map_append, SlotTraversal.Tree.id, position, List.range'_concat] using ih

theorem BuiltLevel.live {before after : Thread} {forest input : List Tree}
    (built : BuiltLevel before after forest input) : ∀ tree ∈ forest, tree.id ≠ metis.rhapsody.thread.NIL := by
  induction built with
  | nil => simp
  | snoc previous aligned step order measured ih =>
      intro tree present
      rcases List.mem_append.mp present with old | added
      · exact ih tree old
      · simp only [List.mem_singleton] at added
        subst tree
        exact step.live

theorem BuiltLevel.nonempty {before after : Thread} {forest input : List Tree}
    (built : BuiltLevel before after forest input) : forest = [] ↔ input = [] := by
  cases built with
  | nil => simp
  | @snoc middle after forest processed group id children nodes previous aligned step order measured =>
      have nonempty : group ≠ [] := by
        intro absent
        exact step.nonempty (by simp [order, absent])
      simp [nonempty]

private theorem drop_sum_le (forest : List Tree) (f : Tree → Nat) :
    ((forest.drop 8).map f).sum ≤ (forest.map f).sum := by
  have partition := congrArg (fun list => (list.map f).sum) (List.take_append_drop 8 forest)
  simp only [List.map_append, List.sum_append] at partition
  omega

/-- The source loop groups the complete measured forest with capacity for every remaining branch. -/
theorem level_pass_spec (iter : core.slice.iter.Chunks Std.U32) (thread : Thread)
    (above : alloc.vec.Vec Std.U32) (input : List Tree)
    (order : iter.remaining.val = input.map SlotTraversal.Tree.id) (width : iter.width.val = 8)
    (free : thread.free.val = [])
    (arenaCapacity : thread.nodes.val.length + branchCount input.length ≤ Std.U32.max)
    (levelCapacity : above.val.length + branchCount input.length ≤ Std.Usize.max)
    (measured : ∀ tree ∈ input, ArenaMeasures.Measured thread tree)
    (slotsFit : (input.map ArenaMeasures.slots).sum ≤ Std.Usize.max)
    (visibleFit : (input.map ArenaMeasures.visible).sum ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0 iter thread above
      ⦃ result => ∃ forest, BuiltLevel thread result.1 forest input ∧
        result.2.val = above.val ++ forest.map SlotTraversal.Tree.id ∧
        forest.length = branchCount input.length ⦄ := by
  unfold metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun state : core.slice.iter.Chunks Std.U32 × Thread × alloc.vec.Vec Std.U32 =>
      state.1.remaining.val.length)
    (inv := fun state => state.1.width.val = 8 ∧ state.2.1.free.val = [] ∧
      ∃ forest processed remaining, BuiltLevel thread state.2.1 forest processed ∧
        processed ++ remaining = input ∧ state.1.remaining.val = remaining.map SlotTraversal.Tree.id ∧
        state.2.2.val = above.val ++ forest.map SlotTraversal.Tree.id ∧
        forest.length + branchCount remaining.length = branchCount input.length ∧
        (remaining ≠ [] → processed.length = 8 * forest.length) ∧
        state.2.1.nodes.val.length + branchCount remaining.length ≤ Std.U32.max ∧
        state.2.2.val.length + branchCount remaining.length ≤ Std.Usize.max ∧
        (∀ tree ∈ remaining, ArenaMeasures.Measured state.2.1 tree) ∧
        (remaining.map ArenaMeasures.slots).sum ≤ Std.Usize.max ∧
        (remaining.map ArenaMeasures.visible).sum ≤ Std.Usize.max)
  · rintro ⟨current, arena, higher⟩ ⟨chunkWidth, emptyFree, forest, processed, remaining,
      built, partition, remainingOrder, ordered, counted, aligned, arenaFits, levelFits,
      remainingMeasured, remainingSlots, remainingVisible⟩
    dsimp only at chunkWidth emptyFree built partition remainingOrder ordered counted aligned arenaFits levelFits remainingMeasured remainingSlots remainingVisible
    dsimp! only
    by_cases empty : remaining = []
    · have done : metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0.body current arena higher =
          ok (.done (arena, higher)) := by
        simp [metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0.body,
          core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next, remainingOrder, empty]
      rw [done]
      have all : processed = input := by simpa [empty] using partition
      exact ⟨forest, all ▸ built, ordered, by simpa [empty, branchCount] using counted⟩
    · have positive : 0 < remaining.length := List.length_pos_iff.mpr empty
      have chunks := count_drop remaining.length positive
      obtain ⟨result, executed, next, after, output, id, children, nodes, outcome, nextWidth,
        nextRemaining, taken, appended, step, branchMeasured, keptMeasured⟩ := WP.spec_imp_exists
        (ArenaMeasures.measured_step_spec current arena higher remaining remainingOrder chunkWidth empty emptyFree
          (by omega) (by omega) remainingMeasured remainingSlots remainingVisible)
      have extended := BuiltLevel.snoc built (aligned empty) step taken
        (fun tree present => remainingMeasured tree (List.mem_of_mem_take present))
      rw [executed, outcome]
      refine ⟨⟨?_, ?_, forest ++ [SlotTraversal.Tree.branch id (remaining.take 8)],
        processed ++ remaining.take 8, remaining.drop 8, extended, ?_, nextRemaining, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [nextWidth] using chunkWidth
      · simpa [step.free] using emptyFree
      · simpa [List.append_assoc] using partition
      · simp [appended, ordered, List.map_append, SlotTraversal.Tree.id, List.append_assoc]
      · simp only [List.length_append, List.length_singleton, List.length_drop]
        omega
      · intro restNonempty
        have restPositive := List.length_pos_iff.mpr restNonempty
        have prior := aligned empty
        simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop] at *
        omega
      · change after.nodes.val.length + branchCount (remaining.drop 8).length ≤ Std.U32.max
        simp only [step.size, List.length_drop]
        omega
      · change output.val.length + branchCount (remaining.drop 8).length ≤ Std.Usize.max
        simp only [appended, List.length_append, List.length_singleton, List.length_drop]
        omega
      · exact fun tree present => keptMeasured tree (List.mem_of_mem_drop present)
      · exact le_trans (drop_sum_le remaining ArenaMeasures.slots) remainingSlots
      · exact le_trans (drop_sum_le remaining ArenaMeasures.visible) remainingVisible
      · change next.remaining.val.length < current.remaining.val.length
        simp only [nextRemaining, remainingOrder, List.length_map, List.length_drop]
        omega
  · exact ⟨width, free, [], [], input, .nil, by simp, order, by simp, by simp,
      by simp, arenaCapacity, levelCapacity, measured, slotsFit, visibleFit⟩

/-- The borrowed level and empty output vector establish the source loop's setup invariants. -/
theorem initialize_spec (thread : Thread) (level : alloc.vec.Vec Std.U32) (input : List Tree)
    (order : level.val = input.map SlotTraversal.Tree.id) (free : thread.free.val = [])
    (arenaCapacity : thread.nodes.val.length + branchCount input.length ≤ Std.U32.max)
    (measured : ∀ tree ∈ input, ArenaMeasures.Measured thread tree)
    (slotsFit : (input.map ArenaMeasures.slots).sum ≤ Std.Usize.max)
    (visibleFit : (input.map ArenaMeasures.visible).sum ≤ Std.Usize.max) :
    (do
      let iter ← core.slice.Slice.chunks (alloc.vec.Vec.deref level) metis.rhapsody.thread.arena.model.BRANCH
      metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0 iter thread (alloc.vec.Vec.new Std.U32))
      ⦃ result => ∃ forest, BuiltLevel thread result.1 forest input ∧
        result.2.val = forest.map SlotTraversal.Tree.id ∧ forest.length = branchCount input.length ⦄ := by
  obtain ⟨iter, created, remaining, width⟩ := WP.spec_imp_exists
    (ChunksModel.create_spec (alloc.vec.Vec.deref level) metis.rhapsody.thread.arena.model.BRANCH
      (by simp [metis.rhapsody.thread.arena.model.BRANCH]))
  rw [created, bind_tc_ok]
  have small : branchCount input.length ≤ input.length := by unfold branchCount; omega
  have bound : input.length ≤ Std.Usize.max := by simpa [order] using level.property
  simpa [alloc.vec.Vec.new] using level_pass_spec iter thread (alloc.vec.Vec.new Std.U32) input
    (by simpa [alloc.vec.Vec.deref, order] using congrArg (fun slice : Slice Std.U32 => slice.val) remaining)
    (by simp [width, metis.rhapsody.thread.arena.model.BRANCH]) free arenaCapacity
    (by simpa [alloc.vec.Vec.new] using le_trans small bound) measured slotsFit visibleFit

/-- The complete outer body produces a strictly smaller, nonempty measured level. -/
theorem step_spec (thread : Thread) (level : alloc.vec.Vec Std.U32) (input : List Tree)
    (order : level.val = input.map SlotTraversal.Tree.id) (multiple : 1 < input.length)
    (free : thread.free.val = [])
    (arenaCapacity : thread.nodes.val.length + branchCount input.length ≤ Std.U32.max)
    (measured : ∀ tree ∈ input, ArenaMeasures.Measured thread tree)
    (slotsFit : (input.map ArenaMeasures.slots).sum ≤ Std.Usize.max)
    (visibleFit : (input.map ArenaMeasures.visible).sum ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1.body thread level
      ⦃ result => ∃ after higher forest, result = .cont (after, higher) ∧
        BuiltLevel thread after forest input ∧ higher.val = forest.map SlotTraversal.Tree.id ∧
        forest.length = branchCount input.length ∧ 0 < forest.length ∧ forest.length < input.length ⦄ := by
  obtain ⟨result, executed, forest, built, ordered, counted⟩ := WP.spec_imp_exists
    (initialize_spec thread level input order free arenaCapacity measured slotsFit visibleFit)
  have condition : alloc.vec.Vec.len level > 1#usize := by scalar_tac
  unfold metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1.body
  simp only [if_pos condition]
  rw [← bind_assoc_eq, executed]
  have budget := count_budget input.length multiple
  exact ⟨result.1, result.2, forest, rfl, built, ordered, counted, by omega, by omega⟩

end EpochBasis.ArenaLevels

/-- info: 'EpochBasis.ArenaLevels.count_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLevels.count_budget

/-- info: 'EpochBasis.ArenaLevels.BuiltLevel.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLevels.BuiltLevel.frame

/-- info: 'EpochBasis.ArenaLevels.BuiltLevel.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLevels.BuiltLevel.preserves

/-- info: 'EpochBasis.ArenaLevels.BuiltLevel.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLevels.BuiltLevel.measured

/-- info: 'EpochBasis.ArenaLevels.BuiltLevel.entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLevels.BuiltLevel.entries

/-- info: 'EpochBasis.ArenaLevels.BuiltLevel.measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLevels.BuiltLevel.measures

/-- info: 'EpochBasis.ArenaLevels.BuiltLevel.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLevels.BuiltLevel.work

/-- info: 'EpochBasis.ArenaLevels.BuiltLevel.ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLevels.BuiltLevel.ids

/-- info: 'EpochBasis.ArenaLevels.BuiltLevel.live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLevels.BuiltLevel.live

/-- info: 'EpochBasis.ArenaLevels.BuiltLevel.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLevels.BuiltLevel.nonempty

/-- info: 'EpochBasis.ArenaLevels.level_pass_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLevels.level_pass_spec

/-- info: 'EpochBasis.ArenaLevels.initialize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLevels.initialize_spec

/-- info: 'EpochBasis.ArenaLevels.step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLevels.step_spec

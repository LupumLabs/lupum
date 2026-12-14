/- Constructor validity composes leaf effects, bounded assembly, and the source root assignment. -/
import EpochBasis.ArenaAssembly

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.ArenaBuilder

abbrev Thread := SlotFold.Thread
abbrev Tree := SlotTraversal.Tree
abbrev Fragment := SlotBuffers.Fragment

def nodeBudget (length : Nat) : Nat := 2 * ArenaLeaves.leafCount length - 1

theorem nodeBudget_mono {left right : Nat} (ordered : left ≤ right) :
    nodeBudget left ≤ nodeBudget right := by
  unfold nodeBudget ArenaLeaves.leafCount
  omega

private theorem leaf_measures {before after : Thread} {forest : List Tree} {frags : List Fragment}
    (built : ArenaLeaves.BuiltLeaves before after forest frags) :
    (forest.map ArenaMeasures.slots).sum = ArenaRefresh.leafSlots frags ∧
      (forest.map ArenaMeasures.visible).sum = ArenaRefresh.leafVisible frags := by
  induction built with
  | nil => exact ⟨rfl, rfl⟩
  | snoc previous step nonempty count widths ih =>
      simpa [List.map_append, List.sum_append, ArenaMeasures.slots, ArenaMeasures.visible,
        ArenaRefresh.leafSlots, ArenaRefresh.leafVisible] using ih

/-- Root assignment changes no node, so the complete measured interpretation survives. -/
private theorem assigned_measured (thread : Thread) (tree : Tree)
    (measured : ArenaMeasures.Measured thread tree) :
    ArenaMeasures.Measured {thread with root := tree.id} tree :=
  ArenaMeasures.Measured.transport thread {thread with root := tree.id} (fun _ node read => ⟨node, read, rfl, rfl, rfl⟩) tree measured

/-- The nonempty generated constructor establishes a live measured root and exact slot order. -/
theorem nonempty_spec (thread : Thread) (frags : Slice Fragment)
    (root : thread.root = metis.rhapsody.thread.NIL) (nonempty : frags.val ≠ [])
    (free : thread.free.val = [])
    (capacity : thread.nodes.val.length + nodeBudget frags.val.length ≤ Std.U32.max)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64)
    (slotsFit : ArenaRefresh.leafSlots frags.val ≤ Std.Usize.max)
    (visibleFit : ArenaRefresh.leafVisible frags.val ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.OrderThread.build_from_fragments thread frags
      ⦃ after => ∃ tree, SlotTraversal.RepresentsRoot after [tree] ∧ ArenaMeasures.Measured after tree ∧
        SlotTraversal.entries [tree] = frags.val.flatMap SlotBuffers.fragmentSlots ∧
        ArenaMeasures.slots tree = ArenaRefresh.leafSlots frags.val ∧
        ArenaMeasures.visible tree = ArenaRefresh.leafVisible frags.val ∧
        after.nodes.val.length ≤ thread.nodes.val.length + nodeBudget frags.val.length ∧
        after.free = thread.free ∧ after.regions = thread.regions ⦄ := by
  have positive : 0 < ArenaLeaves.leafCount frags.val.length := by
    have length := List.length_pos_iff.mpr nonempty
    unfold ArenaLeaves.leafCount
    omega
  have leafCapacity : thread.nodes.val.length + ArenaLeaves.leafCount frags.val.length ≤ Std.U32.max := by
    unfold nodeBudget at capacity
    omega
  obtain ⟨initial, initialized, forest, leaves, ordered, counted⟩ := WP.spec_imp_exists
    (ArenaLeaves.initialize_spec frags thread free leafCapacity widths)
  obtain ⟨nodes, appended, size, keptFree, keptRoot, keptRegions⟩ := leaves.frame
  have leafSize : initial.1.nodes.val.length = thread.nodes.val.length + forest.length := by simp [appended, size]
  have forestNonempty : forest ≠ [] := by intro absent; exact nonempty (leaves.nonempty.mp absent)
  have forestSlots := (leaf_measures leaves).1
  have forestVisible := (leaf_measures leaves).2
  have assemblyCapacity : initial.1.nodes.val.length + (forest.length - 1) ≤ Std.U32.max := by
    unfold nodeBudget at capacity
    omega
  have workCapacity : SlotTraversal.work forest + (forest.length - 1) ≤ Std.Usize.max := by
    have bound : nodeBudget frags.val.length ≤ Std.Usize.max := by scalar_tac
    rw [leaves.work, counted]
    unfold nodeBudget at bound
    omega
  obtain ⟨assembled, executed, tree, levels, singleton, workFits⟩ := WP.spec_imp_exists
    (ArenaAssembly.assemble_spec initial.1 initial.2 forest ordered forestNonempty
      (by simpa [keptFree] using free) assemblyCapacity workCapacity (ArenaMeasures.leaves_measured leaves)
      (forestSlots ▸ slotsFit) (forestVisible ▸ visibleFit))
  obtain ⟨id, indexed, selected⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.index_usize_spec assembled.2 0#usize (by simp [singleton]))
  have rootId : id = tree.id := by simpa [singleton] using selected
  have live := levels.live leaves.live tree (by simp)
  have measured := assigned_measured assembled.1 tree
    (levels.measured (ArenaMeasures.leaves_measured leaves) tree (by simp))
  have exactEntries := levels.entries.trans leaves.entries
  have exactSlots := levels.measures.1.trans forestSlots
  have exactVisible := levels.measures.2.trans forestVisible
  obtain ⟨allocated, finalSize, finalWork, bound⟩ := levels.budget
  obtain ⟨finalFree, _, _, finalRegions⟩ := levels.frame
  have sourceNonempty : frags.length ≠ 0 := by
    change frags.val.length ≠ 0
    exact Nat.ne_of_gt (List.length_pos_iff.mpr nonempty)
  unfold metis.rhapsody.thread.arena.OrderThread.build_from_fragments
  simp only [if_pos root, core.slice.Slice.is_empty, sourceNonempty, decide_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
  rw [← bind_assoc_eq, initialized, bind_tc_ok]
  dsimp! only
  rw [executed, bind_tc_ok]
  dsimp! only
  simp only [alloc.vec.Vec.index_slice_index, indexed, bind_tc_ok, rootId]
  refine ⟨tree, .tree tree live rfl measured.represents workFits, measured, exactEntries,
    by simpa using exactSlots, by simpa using exactVisible, ?_, finalFree.trans keptFree,
    finalRegions.trans keptRegions⟩
  change assembled.1.nodes.val.length ≤ thread.nodes.val.length + nodeBudget frags.val.length
  simp only [List.length_singleton] at bound
  unfold nodeBudget
  omega

/-- The concrete extraction root constructs an empty or singleton forest with exact source denotation. -/
theorem construct_spec (frags : alloc.vec.Vec Fragment)
    (capacity : nodeBudget frags.val.length ≤ Std.U32.max)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64)
    (slotsFit : ArenaRefresh.leafSlots frags.val ≤ Std.Usize.max)
    (visibleFit : ArenaRefresh.leafVisible frags.val ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.thread_construction_extraction_root frags
      ⦃ thread => ∃ forest, SlotTraversal.RepresentsRoot thread forest ∧
        (∀ tree ∈ forest, ArenaMeasures.Measured thread tree) ∧
        SlotTraversal.entries forest = frags.val.flatMap SlotBuffers.fragmentSlots ∧
        (forest.map ArenaMeasures.slots).sum = ArenaRefresh.leafSlots frags.val ∧
        (forest.map ArenaMeasures.visible).sum = ArenaRefresh.leafVisible frags.val ∧
        thread.nodes.val.length ≤ nodeBudget frags.val.length ∧ thread.free.val = [] ⦄ := by
  obtain ⟨initial, created, nodes, free, valid⟩ := WP.spec_imp_exists ArenaAllocation.new_spec
  have root : initial.root = metis.rhapsody.thread.NIL := by cases valid with | empty root => exact root
  unfold metis.rhapsody.thread.arena.thread_construction_extraction_root
  rw [created, bind_tc_ok]
  by_cases empty : frags.val = []
  · simp only [metis.rhapsody.thread.arena.OrderThread.build_from_fragments, root, ↓reduceIte,
      core.slice.Slice.is_empty, alloc.vec.Vec.deref, empty, bind_tc_ok]
    exact ⟨[], valid, by simp, rfl, rfl, rfl, by simp [nodes], free⟩
  · obtain ⟨after, built, tree, represented, measured, entries, slots, visible, size, keptFree, _⟩ := WP.spec_imp_exists
      (nonempty_spec initial (alloc.vec.Vec.deref frags) root empty free
        (by simpa [alloc.vec.Vec.deref, nodes] using capacity) widths slotsFit visibleFit)
    rw [built]
    exact ⟨[tree], represented, by simpa using measured, entries,
      by simpa [alloc.vec.Vec.deref] using slots, by simpa [alloc.vec.Vec.deref] using visible, by simpa [alloc.vec.Vec.deref, nodes] using size, by simpa [keptFree] using free⟩

/-- Constructor validity supplies the finite trace consumed by source materialization proofs. -/
theorem construct_trace (frags : alloc.vec.Vec Fragment)
    (capacity : nodeBudget frags.val.length ≤ Std.U32.max)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64)
    (slotsFit : ArenaRefresh.leafSlots frags.val ≤ Std.Usize.max)
    (visibleFit : ArenaRefresh.leafVisible frags.val ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.thread_construction_extraction_root frags
      ⦃ thread => SlotFold.Trace (SlotFold.initialSlots thread)
        (frags.val.flatMap SlotBuffers.fragmentSlots) ⦄ := by
  obtain ⟨thread, built, forest, represented, _, entries, _⟩ := WP.spec_imp_exists
    (construct_spec frags capacity widths slotsFit visibleFit)
  rw [built]
  change SlotFold.Trace (SlotFold.initialSlots thread) _
  rw [← entries]
  exact SlotTraversal.root_trace thread forest represented

end EpochBasis.ArenaBuilder

/-- info: 'EpochBasis.ArenaBuilder.nonempty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaBuilder.nonempty_spec

/-- info: 'EpochBasis.ArenaBuilder.construct_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaBuilder.construct_spec

/-- info: 'EpochBasis.ArenaBuilder.construct_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaBuilder.construct_trace

/-- info: 'EpochBasis.ArenaBuilder.nodeBudget_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaBuilder.nodeBudget_mono

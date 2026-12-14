/- One complete source internal-node iteration preserves its ordered child forest. -/
import EpochBasis.ArenaParents
import EpochBasis.ArenaLeaves

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.ArenaBranches

abbrev Thread := SlotFold.Thread
abbrev Node := SlotTraversal.Node
abbrev Tree := SlotTraversal.Tree

/-- The new branch and every old node retain their exact source-visible fields. -/
structure BuiltBranch (before after : Thread) (id : Std.U32) (children : alloc.vec.Vec Std.U32)
    (nodes : List Node) : Prop where
  reads : ArenaRefresh.Reads before.nodes children.val nodes
  nonempty : children.val ≠ []
  width : children.val.length ≤ 8
  identifier : id.val = before.nodes.val.length
  live : id ≠ metis.rhapsody.thread.NIL
  size : after.nodes.val.length = before.nodes.val.length + 1
  free : after.free = before.free
  metadata : ArenaAllocation.RetainsMetadata before after
  previous : ∀ (other : Std.U32) (node : Node), before.nodes.val[other.val]? = some node →
    after.nodes.val[other.val]? = some { node with
      parent := if other ∈ children.val then id else node.parent }
  branch : ∃ node, after.nodes.val[id.val]? = some node ∧
    node.parent = metis.rhapsody.thread.NIL ∧ node.kind = .Internal children ∧
    node.slots.val = ArenaRefresh.nodeSlots nodes ∧ node.visible.val = ArenaRefresh.nodeVisible nodes

theorem BuiltBranch.preserves {before after : Thread} {id : Std.U32}
    {children : alloc.vec.Vec Std.U32} {nodes : List Node}
    (built : BuiltBranch before after id children nodes) (tree : Tree)
    (represented : SlotTraversal.Represents before tree) : SlotTraversal.Represents after tree := by
  apply ArenaAllocation.preserves_interpretation before after _ tree represented
  intro other node read
  exact ⟨_, built.previous other node read, rfl⟩

theorem BuiltBranch.represents {before after : Thread} {id : Std.U32}
    {children : alloc.vec.Vec Std.U32} {nodes : List Node}
    (built : BuiltBranch before after id children nodes) (forest : List Tree)
    (order : children.val = forest.map SlotTraversal.Tree.id)
    (represented : SlotTraversal.RepresentsForest before forest) :
    SlotTraversal.Represents after (.branch id forest) := by
  obtain ⟨node, read, _, kind, _⟩ := built.branch
  exact .branch id forest node children read kind order
    (fun tree present => built.preserves tree (represented tree present))

private theorem reads_bounds {arena : alloc.vec.Vec Node} {ids : List Std.U32} {nodes : List Node}
    (reads : ArenaRefresh.Reads arena ids nodes) : ∀ id ∈ ids, id.val < arena.val.length := by
  induction reads with
  | nil => simp
  | cons read rest ih =>
      intro id present
      rcases List.mem_cons.mp present with rfl | later
      · exact (List.getElem?_eq_some_iff.mp read).choose
      · exact ih id later

private theorem reads_map {before after : alloc.vec.Vec Node} {ids : List Std.U32} {nodes : List Node}
    (f : Node → Node) (reads : ArenaRefresh.Reads before ids nodes) :
    (∀ id ∈ ids, ∀ node, before.val[id.val]? = some node → after.val[id.val]? = some (f node)) →
    ArenaRefresh.Reads after ids (nodes.map f) := by
  induction reads with
  | nil => intro _; exact .nil
  | cons read rest ih =>
      intro lookup
      exact .cons (lookup _ (by simp) _ read)
        (ih (fun id present node read => lookup id (by simp [present]) node read))

/-- The generated body clones one child group, allocates, reparents, refreshes, and appends. -/
theorem branch_step_spec (iter : core.slice.iter.Chunks Std.U32) (thread : Thread)
    (above : alloc.vec.Vec Std.U32) (nodes : List Node) (width : iter.width.val = 8)
    (nonempty : iter.remaining.val ≠ []) (free : thread.free.val = [])
    (arenaCapacity : thread.nodes.val.length < Std.U32.max)
    (levelCapacity : above.val.length < Std.Usize.max)
    (reads : ArenaRefresh.Reads thread.nodes (iter.remaining.val.take 8) nodes)
    (slotsFit : ArenaRefresh.nodeSlots nodes ≤ Std.Usize.max)
    (visibleFit : ArenaRefresh.nodeVisible nodes ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0.body iter thread above
      ⦃ result => ∃ next after higher id children,
        result = .cont (next, after, higher) ∧ next.width = iter.width ∧
        next.remaining.val = iter.remaining.val.drop 8 ∧ children.val = iter.remaining.val.take 8 ∧
        higher.val = above.val ++ [id] ∧ BuiltBranch thread after id children nodes ⦄ := by
  let part : Slice Std.U32 := ⟨iter.remaining.val.take iter.width.val, by
    have bound := iter.remaining.property
    simp only [List.length_take]
    omega⟩
  let next := { iter with remaining := (⟨iter.remaining.val.drop iter.width.val, by
    have bound := iter.remaining.property
    simp only [List.length_drop]
    omega⟩ : Slice Std.U32) }
  have nextResult : core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next iter =
      ok (some part, next) := by
    simp [core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
      List.isEmpty_eq_false_iff.mpr nonempty, part, next]
  obtain ⟨children, cloned, childValue⟩ := WP.spec_imp_exists
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 part (by intro child _; rfl))
  have childValues : children.val = iter.remaining.val.take 8 := by
    simpa [part, width] using congrArg Subtype.val childValue.symm
  have childReads : ArenaRefresh.Reads thread.nodes children.val nodes := by simpa [childValues] using reads
  have bounds := reads_bounds childReads
  let initial : Node := {
    parent := metis.rhapsody.thread.NIL
    slots := 0#usize
    visible := 0#usize
    kind := .Internal children }
  obtain ⟨allocation, allocated, identifier, allocatedNodes, allocatedFree, metadata⟩ := WP.spec_imp_exists
    (ArenaAllocation.append_spec thread initial free arenaCapacity)
  rcases allocation with ⟨id, allocatedThread⟩
  dsimp only at identifier allocatedNodes allocatedFree metadata
  have live : id ≠ metis.rhapsody.thread.NIL := by
    intro equal
    have below : id.val < Std.U32.max := by simpa [identifier] using arenaCapacity
    simp [equal, metis.rhapsody.thread.NIL, core.num.U32.MAX,
      Std.U32.max, Std.U32.rMax, Std.U32.numBits] at below
  have fresh : id ∉ children.val := by
    intro present
    have below := bounds id present
    omega
  have oldRead (other : Std.U32) (node : Node) (read : thread.nodes.val[other.val]? = some node) :
      allocatedThread.nodes.val[other.val]? = some node := by
    rw [allocatedNodes, List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
    exact read
  have allocatedRead : allocatedThread.nodes.val[id.val]? = some initial := by simp [allocatedNodes, identifier]
  let childIter : core.slice.iter.Iter Std.U32 := ⟨part, 0⟩
  have iterValues : childIter.slice.val.drop childIter.i = children.val := by simp [childIter, part, width, childValues]
  obtain ⟨parented, parentResult, writes⟩ := WP.spec_imp_exists
    (ArenaParents.parent_pass_spec childIter allocatedThread id (by
      intro child present
      rw [iterValues] at present
      have below := bounds child present
      simp only [allocatedNodes, List.length_append, List.length_singleton]
      omega))
  simp only [childIter] at parentResult
  have parentWrites : ArenaParents.ParentWrites allocatedThread parented id children.val := by
    simpa [iterValues] using writes
  have parentRead : parented.nodes.val[id.val]? = some initial := by
    simpa [fresh] using parentWrites.read id initial allocatedRead
  let updated := nodes.map (fun node => { node with parent := id })
  have updatedReads : ArenaRefresh.Reads parented.nodes children.val updated := by
    apply reads_map (fun node => { node with parent := id }) childReads
    intro child present node read
    simpa [present] using parentWrites.read child node (oldRead child node read)
  have updatedSlots : ArenaRefresh.nodeSlots updated = ArenaRefresh.nodeSlots nodes := by
    simp [updated, ArenaRefresh.nodeSlots, List.map_map, Function.comp_def]
  have updatedVisible : ArenaRefresh.nodeVisible updated = ArenaRefresh.nodeVisible nodes := by
    simp [updated, ArenaRefresh.nodeVisible, List.map_map, Function.comp_def]
  obtain ⟨refreshed, refreshedResult, changed⟩ := WP.spec_imp_exists
    (ArenaRefresh.internal_spec parented id initial children updated parentRead rfl updatedReads
      (by simpa [updatedSlots] using slotsFit) (by simpa [updatedVisible] using visibleFit))
  obtain ⟨higher, pushed, higherValue⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.push_spec above id levelCapacity)
  unfold metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0.body
  simp only [nextResult, bind_tc_ok]
  dsimp! only
  rw [cloned]
  simp only [bind_tc_ok]
  change (do
    let (id, thread) ← metis.rhapsody.thread.arena.OrderThread.alloc thread initial
    let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter part
    let thread ← metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0_loop0 iter thread id
    let thread ← metis.rhapsody.thread.arena.OrderThread.refresh thread id
    let higher ← alloc.vec.Vec.push above id
    ok (cont (next, thread, higher))) ⦃ _ ⦄
  rw [allocated]
  simp only [bind_tc_ok]
  dsimp! only
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_tc_ok, parentResult, refreshedResult, pushed]
  refine ⟨next, refreshed, higher, id, children, rfl, rfl, ?_, childValues, higherValue, ?_⟩
  · simp [next, width]
  · obtain ⟨_, slots, visible, slotCount, visibleCount, changed⟩ := changed
    have parentFrame := parentWrites.frame
    refine {
      reads := childReads
      nonempty := ?_
      width := by simp [childValues]
      identifier := identifier
      live := live
      size := ?_
      free := ?_
      metadata := ?_
      previous := ?_
      branch := ?_ }
    · rw [childValues]
      intro empty
      have length := congrArg List.length empty
      have positive := List.length_pos_iff.mpr nonempty
      simp only [List.length_take, List.length_nil] at length
      omega
    · simp [changed, alloc.vec.Vec.set, parentFrame.1, allocatedNodes]
    · have kept : allocatedThread.free = thread.free := Subtype.ext (allocatedFree.trans free.symm)
      simpa [changed] using parentFrame.2.1.trans kept
    · exact ⟨by simpa [changed] using parentFrame.2.2.1.trans metadata.1,
        by simpa [changed] using parentFrame.2.2.2.1.trans metadata.2.1,
        by simpa [changed] using parentFrame.2.2.2.2.trans metadata.2.2⟩
    · intro other node read
      have below := (List.getElem?_eq_some_iff.mp read).choose
      have distinct : id.val ≠ other.val := by omega
      simpa [changed, alloc.vec.Vec.set, List.getElem?_set_ne distinct] using
        parentWrites.read other node (oldRead other node read)
    · refine ⟨{ initial with slots, visible }, ?_, rfl, rfl, ?_, ?_⟩
      · have within := (List.getElem?_eq_some_iff.mp parentRead).choose
        simp [changed, alloc.vec.Vec.set, within]
      · simpa [updatedSlots] using slotCount
      · simpa [updatedVisible] using visibleCount

end EpochBasis.ArenaBranches

/-- info: 'EpochBasis.ArenaBranches.BuiltBranch.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaBranches.BuiltBranch.preserves
/-- info: 'EpochBasis.ArenaBranches.BuiltBranch.represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaBranches.BuiltBranch.represents
/-- info: 'EpochBasis.ArenaBranches.branch_step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaBranches.branch_step_spec

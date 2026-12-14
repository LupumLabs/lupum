/- Exact arena allocation is independent of passive indexing and region metadata. -/
import EpochBasis.SlotTraversal

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.ArenaAllocation

abbrev Thread := SlotFold.Thread
abbrev Node := SlotTraversal.Node

/-- Allocation changes only the arena and retired-ID stack. -/
def RetainsMetadata (before after : Thread) : Prop :=
  after.root = before.root ∧ after.index = before.index ∧ after.regions = before.regions

theorem append_spec (thread : Thread) (node : Node) (empty : thread.free.val = [])
    (capacity : thread.nodes.val.length < Std.U32.max) :
    metis.rhapsody.thread.arena.OrderThread.alloc thread node
      ⦃ result => result.1.val = thread.nodes.val.length ∧
        result.2.nodes.val = thread.nodes.val ++ [node] ∧
        result.2.free.val = [] ∧ RetainsMetadata thread result.2 ⦄ := by
  obtain ⟨converted, conversion, within, _⟩ := WP.spec_imp_exists
    (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec
      (alloc.vec.Vec.len thread.nodes))
  obtain ⟨id, rfl, identifier⟩ := within (by simpa using le_of_lt capacity)
  simp only [alloc.vec.Vec.len_val] at identifier
  have live : id.val ≠ metis.rhapsody.thread.NIL.val := by
    have bound : id.val < Std.U32.max := by simpa [identifier] using capacity
    simpa [metis.rhapsody.thread.NIL, core.num.U32.MAX, Std.U32.max,
      Std.U32.rMax, Std.U32.numBits]
      using ne_of_lt bound
  obtain ⟨nodes, pushed, exact⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.push_spec thread.nodes node (by scalar_tac))
  unfold metis.rhapsody.thread.arena.OrderThread.alloc
  simp only [alloc.vec.Vec.pop, empty, List.getLast?_nil, List.dropLast_nil,
    bind_tc_ok, conversion, core.result.Result.ok]
  simp only [bind_tc_ok, core.option.Option.filter,
    metis.rhapsody.thread.arena.OrderThread.alloc.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU32Bool.call_once,
    core.option.Option.expect]
  rw [pushed]
  simpa [RetainsMetadata, live] using And.intro identifier exact

theorem reuse_spec (thread : Thread) (node : Node) (id : Std.U32) (retired : List Std.U32)
    (free : thread.free.val = retired ++ [id]) (within : id.val < thread.nodes.val.length) :
    metis.rhapsody.thread.arena.OrderThread.alloc thread node
      ⦃ result => result.1 = id ∧ result.2.nodes.val = thread.nodes.val.set id.val node ∧
        result.2.free.val = retired ∧ RetainsMetadata thread result.2 ⦄ := by
  obtain ⟨result, indexed, _, replacement⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.index_mut_usize_spec thread.nodes (UScalar.cast .Usize id)
      (by simpa using within))
  rcases result with ⟨old, replace⟩
  change replace = thread.nodes.set (UScalar.cast .Usize id) at replacement
  unfold metis.rhapsody.thread.arena.OrderThread.alloc
  simp only [alloc.vec.Vec.pop, free, List.getLast?_concat, List.dropLast_concat,
    bind_tc_ok, lift, alloc.vec.Vec.index_mut_slice_index]
  dsimp! only
  rw [indexed]
  simp [replacement, alloc.vec.Vec.set, RetainsMetadata]

/-- Node reads depend only on the looked-up kind, not cached aggregates or parent links. -/
theorem preserves_interpretation (before after : Thread)
    (preserved : ∀ (id : Std.U32) (node : Node), before.nodes.val[id.val]? = some node →
      ∃ next, after.nodes.val[id.val]? = some next ∧ next.kind = node.kind)
    (tree : SlotTraversal.Tree) (represented : SlotTraversal.Represents before tree) :
    SlotTraversal.Represents after tree := by
  induction represented with
  | leaf id frags node read kind widths capacity =>
      obtain ⟨next, readNext, kindNext⟩ := preserved id node read
      exact .leaf id frags next readNext (kindNext.trans kind) widths capacity
  | branch id children node ids read kind order subtrees ih =>
      obtain ⟨next, readNext, kindNext⟩ := preserved id node read
      exact .branch id children next ids readNext (kindNext.trans kind) order ih

theorem append_preserves (thread : Thread) (node : Node) (tree : SlotTraversal.Tree)
    (represented : SlotTraversal.Represents thread tree) (empty : thread.free.val = [])
    (capacity : thread.nodes.val.length < Std.U32.max) :
    metis.rhapsody.thread.arena.OrderThread.alloc thread node
      ⦃ result => SlotTraversal.Represents result.2 tree ∧
        result.2.nodes.val[result.1.val]? = some node ∧ RetainsMetadata thread result.2 ⦄ := by
  obtain ⟨result, allocated, identifier, nodes, _, metadata⟩ :=
    WP.spec_imp_exists (append_spec thread node empty capacity)
  rw [allocated]
  refine ⟨preserves_interpretation thread result.2 ?_ tree represented, ?_, metadata⟩
  · intro id old read
    refine ⟨old, ?_, rfl⟩
    rw [nodes, List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
    exact read
  · simp [nodes, identifier]

theorem sentinel_refuses (thread : Thread) (node : Node) (empty : thread.free.val = [])
    (limit : thread.nodes.val.length = Std.U32.max) :
    metis.rhapsody.thread.arena.OrderThread.alloc thread node = fail .panic := by
  obtain ⟨converted, conversion, within, _⟩ := WP.spec_imp_exists
    (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec
      (alloc.vec.Vec.len thread.nodes))
  obtain ⟨id, rfl, identifier⟩ := within (by simp [limit])
  simp only [alloc.vec.Vec.len_val] at identifier
  have sentinel : id = metis.rhapsody.thread.NIL := by
    apply UScalar.eq_of_val_eq
    simpa [metis.rhapsody.thread.NIL, core.num.U32.MAX, Std.U32.max,
      Std.U32.rMax, Std.U32.numBits] using identifier.trans limit
  subst id
  simp [metis.rhapsody.thread.arena.OrderThread.alloc, alloc.vec.Vec.pop, empty,
    conversion, core.result.Result.ok, core.option.Option.filter,
    metis.rhapsody.thread.arena.OrderThread.alloc.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU32Bool.call_once,
    core.option.Option.expect]

theorem new_spec : metis.rhapsody.thread.arena.OrderThread.new
    ⦃ thread => thread.nodes.val = [] ∧ thread.free.val = [] ∧
      SlotTraversal.RepresentsRoot thread [] ⦄ := by
  simp [metis.rhapsody.thread.arena.OrderThread.new,
    metis.rhapsody.thread.region.RegionEnds.new,
    metis.rhapsody.thread.region.sparse.SparseForest.new,
    metis.rhapsody.thread.region.segment.SegmentPlane.new,
    metis.rhapsody.thread.region.forest.EndpointForest.new,
    alloc.collections.btree.map.BTreeMapKVGlobal.new,
    alloc.collections.btree.set.BTreeSetTGlobal.new]
  exact SlotTraversal.RepresentsRoot.empty rfl

theorem empty_build_spec :
    metis.rhapsody.thread.arena.thread_construction_extraction_root
      (alloc.vec.Vec.new SlotBuffers.Fragment)
      ⦃ thread => thread.nodes.val = [] ∧ thread.free.val = [] ∧
        SlotTraversal.RepresentsRoot thread [] ⦄ := by
  obtain ⟨thread, built, nodes, free, root⟩ := WP.spec_imp_exists new_spec
  have emptyRoot : thread.root = metis.rhapsody.thread.NIL := by
    cases root with
    | empty empty => exact empty
  unfold metis.rhapsody.thread.arena.thread_construction_extraction_root
  rw [built]
  simpa [metis.rhapsody.thread.arena.OrderThread.build_from_fragments,
    emptyRoot, core.slice.Slice.is_empty, alloc.vec.Vec.deref]
    using And.intro nodes (And.intro free root)

end EpochBasis.ArenaAllocation

/-- info: 'EpochBasis.ArenaAllocation.append_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAllocation.append_spec

/-- info: 'EpochBasis.ArenaAllocation.reuse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAllocation.reuse_spec

/-- info: 'EpochBasis.ArenaAllocation.preserves_interpretation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAllocation.preserves_interpretation

/-- info: 'EpochBasis.ArenaAllocation.append_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAllocation.append_preserves

/-- info: 'EpochBasis.ArenaAllocation.sentinel_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAllocation.sentinel_refuses

/-- info: 'EpochBasis.ArenaAllocation.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAllocation.new_spec

/-- info: 'EpochBasis.ArenaAllocation.empty_build_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAllocation.empty_build_spec

/-- info: 'minerva.metis.rhapsody.thread.arena.thread_construction_extraction_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms minerva.metis.rhapsody.thread.arena.thread_construction_extraction_root

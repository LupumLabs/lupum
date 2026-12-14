/- Cached counts refine the finite arena interpretation through every constructor level. -/
import EpochBasis.ArenaBranches

open Aeneas Aeneas.Std Result
open minerva

namespace EpochBasis.ArenaMeasures

abbrev Thread := SlotFold.Thread
abbrev Node := SlotTraversal.Node
abbrev Tree := SlotTraversal.Tree
abbrev Fragment := SlotBuffers.Fragment

def slots : Tree → Nat
  | .leaf _ frags => ArenaRefresh.leafSlots frags.val
  | .branch _ children => (children.map slots).sum

/-- Cached visibility includes every mask bit, independently of traversal width. -/
def visible : Tree → Nat
  | .leaf _ frags => ArenaRefresh.leafVisible frags.val
  | .branch _ children => (children.map visible).sum

def Counts (thread : Thread) (tree : Tree) : Prop :=
  ∃ node, thread.nodes.val[tree.id.val]? = some node ∧
    node.slots.val = slots tree ∧ node.visible.val = visible tree

/-- Every node in the finite unfolding has exact cached counts, including descendants. -/
inductive Measured (thread : Thread) : Tree → Prop where
  | leaf (id : Std.U32) (frags : alloc.vec.Vec Fragment)
      (represented : SlotTraversal.Represents thread (.leaf id frags))
      (counts : Counts thread (.leaf id frags)) : Measured thread (.leaf id frags)
  | branch (id : Std.U32) (children : List Tree)
      (represented : SlotTraversal.Represents thread (.branch id children))
      (counts : Counts thread (.branch id children))
      (subtrees : ∀ tree ∈ children, Measured thread tree) : Measured thread (.branch id children)

theorem Measured.represents {thread : Thread} {tree : Tree} (measured : Measured thread tree) :
    SlotTraversal.Represents thread tree := by
  cases measured with
  | leaf _ _ represented _ => exact represented
  | branch _ _ represented _ _ => exact represented

theorem Measured.counts {thread : Thread} {tree : Tree} (measured : Measured thread tree) :
    Counts thread tree := by
  cases measured with
  | leaf _ _ _ counts => exact counts
  | branch _ _ _ counts _ => exact counts

/-- Parent-only updates and allocation frames transport the complete measured unfolding. -/
theorem Measured.transport (before after : Thread)
    (preserved : ∀ (id : Std.U32) (node : Node), before.nodes.val[id.val]? = some node →
      ∃ next, after.nodes.val[id.val]? = some next ∧ next.kind = node.kind ∧
        next.slots = node.slots ∧ next.visible = node.visible)
    (tree : Tree) (measured : Measured before tree) : Measured after tree := by
  have representation := ArenaAllocation.preserves_interpretation before after
    (fun id node read => let ⟨next, readNext, kind, _⟩ := preserved id node read; ⟨next, readNext, kind⟩)
  have counts (tree : Tree) (original : Counts before tree) : Counts after tree := by
    obtain ⟨node, read, slotCount, visibleCount⟩ := original
    obtain ⟨next, readNext, _, sameSlots, sameVisible⟩ := preserved tree.id node read
    exact ⟨next, readNext, sameSlots ▸ slotCount, sameVisible ▸ visibleCount⟩
  induction measured with
  | leaf id frags represented cached => exact .leaf id frags (representation _ represented) (counts _ cached)
  | branch id children represented cached subtrees ih =>
      exact .branch id children (representation _ represented) (counts _ cached) ih

/-- Ordered root reads recover both exact sums, preserving repeated tree occurrences. -/
theorem forest_reads (thread : Thread) (forest : List Tree)
    (measured : ∀ tree ∈ forest, Measured thread tree) :
    ∃ nodes, ArenaRefresh.Reads thread.nodes (forest.map SlotTraversal.Tree.id) nodes ∧
      ArenaRefresh.nodeSlots nodes = (forest.map slots).sum ∧
      ArenaRefresh.nodeVisible nodes = (forest.map visible).sum := by
  induction forest with
  | nil => exact ⟨[], .nil, rfl, rfl⟩
  | cons tree rest ih =>
      obtain ⟨node, read, slotCount, visibleCount⟩ := (measured tree (by simp)).counts
      obtain ⟨nodes, reads, slotSum, visibleSum⟩ := ih (fun child present => measured child (by simp [present]))
      exact ⟨node :: nodes, .cons read reads,
        by simpa [ArenaRefresh.nodeSlots, slotCount] using congrArg (Nat.add (slots tree)) slotSum,
        by simpa [ArenaRefresh.nodeVisible, visibleCount] using congrArg (Nat.add (visible tree)) visibleSum⟩

private theorem reads_unique {arena : alloc.vec.Vec Node} {ids : List Std.U32} {left : List Node}
    (reads : ArenaRefresh.Reads arena ids left) :
    ∀ right, ArenaRefresh.Reads arena ids right → left = right := by
  induction reads with
  | nil => intro right other; cases other; rfl
  | cons read rest ih =>
      intro right other
      cases other with
      | cons readOther restOther =>
          have equal := Option.some.inj (read.symm.trans readOther)
          simp [equal, ih _ restOther]

private theorem leaf_transport {before after : Thread} {id : Std.U32} {frags : alloc.vec.Vec Fragment}
    (built : ArenaConstruction.BuiltLeaf before after id frags) (tree : Tree)
    (measured : Measured before tree) : Measured after tree := by
  rcases built with ⟨node, _, _, _, _, _, _, nodes, _⟩
  apply Measured.transport before after _ tree measured
  intro other old read
  refine ⟨old, ?_, rfl, rfl, rfl⟩
  rw [nodes, List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

theorem leaf_measured {before after : Thread} {id : Std.U32} {frags : alloc.vec.Vec Fragment}
    (built : ArenaConstruction.BuiltLeaf before after id frags) (count : frags.val.length ≤ 8)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64) : Measured after (.leaf id frags) := by
  refine .leaf id frags (ArenaConstruction.BuiltLeaf.represents _ _ _ _ built count widths) ?_
  rcases built with ⟨node, _, _, slotCount, visibleCount, identifier, _, nodes, _⟩
  exact ⟨node, by simp [SlotTraversal.Tree.id, nodes, identifier],
    by simpa [slots] using slotCount, by simpa [visible] using visibleCount⟩

theorem leaves_measured {before after : Thread} {forest : List Tree} {frags : List Fragment}
    (built : ArenaLeaves.BuiltLeaves before after forest frags) :
    ∀ tree ∈ forest, Measured after tree := by
  induction built with
  | nil => simp
  | snoc previous step nonempty count widths ih =>
      intro tree present
      rcases List.mem_append.mp present with old | added
      · exact leaf_transport step tree (ih tree old)
      · simp only [List.mem_singleton] at added
        subst tree
        exact leaf_measured step count widths

theorem branch_preserves {before after : Thread} {id : Std.U32}
    {children : alloc.vec.Vec Std.U32} {nodes : List Node}
    (built : ArenaBranches.BuiltBranch before after id children nodes) (tree : Tree)
    (measured : Measured before tree) : Measured after tree := by
  apply Measured.transport before after _ tree measured
  intro other node read
  exact ⟨_, built.previous other node read, rfl, rfl, rfl⟩

/-- A certified branch over measured children establishes every cached count in the new tree. -/
theorem branch_measured {before after : Thread} {id : Std.U32}
    {children : alloc.vec.Vec Std.U32} {nodes : List Node}
    (built : ArenaBranches.BuiltBranch before after id children nodes) (forest : List Tree)
    (order : children.val = forest.map SlotTraversal.Tree.id)
    (measured : ∀ tree ∈ forest, Measured before tree) : Measured after (.branch id forest) := by
  obtain ⟨observed, reads, slotSum, visibleSum⟩ := forest_reads before forest measured
  have exact : nodes = observed := reads_unique (order ▸ built.reads) observed reads
  rw [← exact] at slotSum visibleSum
  obtain ⟨node, read, _, _, slotCount, visibleCount⟩ := built.branch
  refine .branch id forest
    (built.represents forest order (fun tree present => (measured tree present).represents)) ?_
    (fun tree present => branch_preserves built tree (measured tree present))
  exact ⟨node, read, by simpa [slots] using slotCount.trans slotSum,
    by simpa [visible] using visibleCount.trans visibleSum⟩

private theorem take_sum_le {T : Type} (values : List T) (f : T → Nat) (count : Nat) :
    ((values.take count).map f).sum ≤ (values.map f).sum := by
  have partition := congrArg (fun list => (list.map f).sum) (List.take_append_drop count values)
  simp only [List.map_append, List.sum_append] at partition
  omega

/-- Measured children supply the source reads and cached sums for the next internal group. -/
theorem measured_step_spec (iter : core.slice.iter.Chunks Std.U32) (thread : Thread)
    (above : alloc.vec.Vec Std.U32) (forest : List Tree)
    (order : iter.remaining.val = forest.map SlotTraversal.Tree.id)
    (width : iter.width.val = 8) (nonempty : forest ≠ []) (free : thread.free.val = [])
    (arenaCapacity : thread.nodes.val.length < Std.U32.max)
    (levelCapacity : above.val.length < Std.Usize.max)
    (measured : ∀ tree ∈ forest, Measured thread tree)
    (slotsFit : (forest.map slots).sum ≤ Std.Usize.max)
    (visibleFit : (forest.map visible).sum ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0.body iter thread above
      ⦃ result => ∃ next after higher id children nodes,
        result = .cont (next, after, higher) ∧ next.width = iter.width ∧
        next.remaining.val = (forest.drop 8).map SlotTraversal.Tree.id ∧
        children.val = (forest.take 8).map SlotTraversal.Tree.id ∧ higher.val = above.val ++ [id] ∧
        ArenaBranches.BuiltBranch thread after id children nodes ∧
        Measured after (.branch id (forest.take 8)) ∧
        (∀ tree ∈ forest, Measured after tree) ⦄ := by
  have taken : (forest.take 8).map SlotTraversal.Tree.id = iter.remaining.val.take 8 := by
    simp [order, List.map_take]
  have chunkMeasured : ∀ tree ∈ forest.take 8, Measured thread tree :=
    fun tree present => measured tree (List.mem_of_mem_take present)
  obtain ⟨nodes, reads, slotSum, visibleSum⟩ := forest_reads thread (forest.take 8) chunkMeasured
  obtain ⟨result, returned, next, after, higher, id, children, outcome, widthKept,
    remaining, cloned, appended, built⟩ := WP.spec_imp_exists
    (ArenaBranches.branch_step_spec iter thread above nodes width
      (by simpa [order] using nonempty) free arenaCapacity levelCapacity
      (by simpa [taken] using reads)
      (by rw [slotSum]; exact le_trans (take_sum_le forest slots 8) slotsFit)
      (by rw [visibleSum]; exact le_trans (take_sum_le forest visible 8) visibleFit))
  rw [returned]
  have childOrder : children.val = (forest.take 8).map SlotTraversal.Tree.id := cloned.trans taken.symm
  exact ⟨next, after, higher, id, children, nodes, outcome, widthKept,
    by simpa [order, List.map_drop] using remaining, childOrder, appended, built,
    branch_measured built _ childOrder chunkMeasured,
    fun tree present => branch_preserves built tree (measured tree present)⟩

end EpochBasis.ArenaMeasures

/-- info: 'EpochBasis.ArenaMeasures.Measured.represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaMeasures.Measured.represents
/-- info: 'EpochBasis.ArenaMeasures.Measured.counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaMeasures.Measured.counts
/-- info: 'EpochBasis.ArenaMeasures.Measured.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaMeasures.Measured.transport
/-- info: 'EpochBasis.ArenaMeasures.forest_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaMeasures.forest_reads
/-- info: 'EpochBasis.ArenaMeasures.leaf_measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaMeasures.leaf_measured
/-- info: 'EpochBasis.ArenaMeasures.leaves_measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaMeasures.leaves_measured
/-- info: 'EpochBasis.ArenaMeasures.branch_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaMeasures.branch_preserves
/-- info: 'EpochBasis.ArenaMeasures.branch_measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaMeasures.branch_measured

/-- info: 'EpochBasis.ArenaMeasures.measured_step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaMeasures.measured_step_spec

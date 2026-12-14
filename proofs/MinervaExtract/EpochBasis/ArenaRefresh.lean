/- Source aggregate refresh preserves node kinds and passive arena state. -/
import EpochBasis.ArenaAllocation

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.ArenaRefresh

abbrev Thread := SlotFold.Thread
abbrev Node := SlotTraversal.Node
abbrev Fragment := SlotBuffers.Fragment

def leafSlots (frags : List Fragment) : Nat := (frags.map (fun frag => frag.len.val)).sum

def leafVisible (frags : List Fragment) : Nat :=
  (frags.map (fun frag => frag.visible.bv.cpop.toNat)).sum

private theorem leaf_drop (frags : List Fragment) (index : Nat)
    (within : index < frags.length) :
    leafSlots (frags.drop index) = frags[index].len.val + leafSlots (frags.drop (index + 1)) ∧
    leafVisible (frags.drop index) = frags[index].visible.bv.cpop.toNat +
      leafVisible (frags.drop (index + 1)) := by
  rw [List.drop_eq_getElem_cons within]
  simp only [leafSlots, leafVisible, List.map_cons, List.sum_cons, and_self]

private theorem leaf_loop_spec (frags : alloc.vec.Vec Fragment) (slots visible index : Std.Usize)
    (within : index.val ≤ frags.val.length)
    (slotsFit : slots.val + leafSlots (frags.val.drop index.val) ≤ Std.Usize.max)
    (visibleFit : visible.val + leafVisible (frags.val.drop index.val) ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.OrderThread.refresh_loop1 slots visible frags index
      ⦃ result => result.1.val = slots.val + leafSlots (frags.val.drop index.val) ∧
        result.2.val = visible.val + leafVisible (frags.val.drop index.val) ⦄ := by
  unfold metis.rhapsody.thread.arena.OrderThread.refresh_loop1
  let totalSlots := slots.val + leafSlots (frags.val.drop index.val)
  let totalVisible := visible.val + leafVisible (frags.val.drop index.val)
  apply loop.spec_decr_nat
    (measure := fun state : Std.Usize × Std.Usize × Std.Usize => frags.val.length - state.2.2.val)
    (inv := fun state => state.2.2.val ≤ frags.val.length ∧
      state.1.val + leafSlots (frags.val.drop state.2.2.val) = totalSlots ∧
      state.2.1.val + leafVisible (frags.val.drop state.2.2.val) = totalVisible)
    (post := fun result : Std.Usize × Std.Usize => result.1.val = totalSlots ∧ result.2.val = totalVisible)
  · rintro ⟨currentSlots, currentVisible, currentIndex⟩ ⟨inBounds, exactSlots, exactVisible⟩
    dsimp only at inBounds exactSlots exactVisible
    unfold metis.rhapsody.thread.arena.OrderThread.refresh_loop1.body
    by_cases more : currentIndex.val < frags.val.length
    · obtain ⟨frag, read, value⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.index_usize_spec frags currentIndex more)
      have counts := leaf_drop frags.val currentIndex.val more
      rw [← value] at counts
      let width := UScalar.cast .Usize frag.len
      have widthValue : width.val = frag.len.val := by simp [width]
      obtain ⟨count, counted, countValue, _⟩ := WP.spec_imp_exists (EpochBasis.count_ones_spec frag.visible)
      let bits := UScalar.cast .Usize count
      have bitsValue : bits.val = frag.visible.bv.cpop.toNat := by simpa [bits] using countValue
      obtain ⟨nextSlots, addedSlots, nextSlotsValue⟩ := WP.spec_imp_exists
        (Std.Usize.add_spec (x := currentSlots) (y := width) (by dsimp [totalSlots] at exactSlots; omega))
      obtain ⟨nextVisible, addedVisible, nextVisibleValue⟩ := WP.spec_imp_exists
        (Std.Usize.add_spec (x := currentVisible) (y := bits) (by dsimp [totalVisible] at exactVisible; omega))
      obtain ⟨nextIndex, advanced, nextIndexValue⟩ := WP.spec_imp_exists
        (Std.Usize.add_spec (x := currentIndex) (y := 1#usize) (by have bound := frags.property; scalar_tac))
      simp only [show (1#usize).val = 1 from rfl] at nextIndexValue
      have condition : (currentIndex < alloc.vec.Vec.len frags) = true := by simpa using more
      simp only [condition, ↓reduceIte, alloc.vec.Vec.index_slice_index, read, bind_tc_ok,
        metis.rhapsody.thread.arena.model.Fragment.slots,
        metis.rhapsody.thread.arena.model.Fragment.visible_count, counted]
      change (do
        let slots ← currentSlots + width
        let visible ← currentVisible + bits
        let index ← currentIndex + 1#usize
        ok (cont (slots, visible, index))) ⦃ _ ⦄
      rw [addedSlots, bind_tc_ok, addedVisible, bind_tc_ok, advanced]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · change nextIndex.val ≤ frags.val.length
        omega
      · change nextSlots.val + leafSlots (frags.val.drop nextIndex.val) = totalSlots
        rw [nextIndexValue]
        omega
      · change nextVisible.val + leafVisible (frags.val.drop nextIndex.val) = totalVisible
        rw [nextIndexValue]
        omega
      · change frags.val.length - nextIndex.val < frags.val.length - currentIndex.val
        omega
    · have endIndex : currentIndex.val = frags.val.length := by omega
      have condition : (currentIndex < alloc.vec.Vec.len frags) = false := by simpa using more
      simp only [condition]
      simpa [endIndex, leafSlots, leafVisible] using And.intro exactSlots exactVisible
  · exact ⟨within, rfl, rfl⟩

def nodeSlots (nodes : List Node) : Nat := (nodes.map (fun node => node.slots.val)).sum

def nodeVisible (nodes : List Node) : Nat := (nodes.map (fun node => node.visible.val)).sum

/-- Each child ID resolves to the corresponding node, preserving order and repetition. -/
def Reads (arena : alloc.vec.Vec Node) (ids : List Std.U32) (nodes : List Node) : Prop :=
  List.Forall₂ (fun id node => arena.val[id.val]? = some node) ids nodes

private theorem node_drop (nodes : List Node) (index : Nat)
    (within : index < nodes.length) :
    nodeSlots (nodes.drop index) = nodes[index].slots.val + nodeSlots (nodes.drop (index + 1)) ∧
    nodeVisible (nodes.drop index) = nodes[index].visible.val + nodeVisible (nodes.drop (index + 1)) := by
  rw [List.drop_eq_getElem_cons within]
  simp only [nodeSlots, nodeVisible, List.map_cons, List.sum_cons, and_self]

private theorem internal_loop_spec (arena : alloc.vec.Vec Node) (children : alloc.vec.Vec Std.U32)
    (nodes : List Node) (reads : Reads arena children.val nodes) (slots visible index : Std.Usize)
    (within : index.val ≤ children.val.length)
    (slotsFit : slots.val + nodeSlots (nodes.drop index.val) ≤ Std.Usize.max)
    (visibleFit : visible.val + nodeVisible (nodes.drop index.val) ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.OrderThread.refresh_loop0 arena slots visible children index
      ⦃ result => result.1.val = slots.val + nodeSlots (nodes.drop index.val) ∧
        result.2.val = visible.val + nodeVisible (nodes.drop index.val) ⦄ := by
  have lengths := reads.length_eq
  unfold metis.rhapsody.thread.arena.OrderThread.refresh_loop0
  let totalSlots := slots.val + nodeSlots (nodes.drop index.val)
  let totalVisible := visible.val + nodeVisible (nodes.drop index.val)
  apply loop.spec_decr_nat
    (measure := fun state : Std.Usize × Std.Usize × Std.Usize => children.val.length - state.2.2.val)
    (inv := fun state => state.2.2.val ≤ children.val.length ∧
      state.1.val + nodeSlots (nodes.drop state.2.2.val) = totalSlots ∧
      state.2.1.val + nodeVisible (nodes.drop state.2.2.val) = totalVisible)
    (post := fun result : Std.Usize × Std.Usize => result.1.val = totalSlots ∧ result.2.val = totalVisible)
  · rintro ⟨currentSlots, currentVisible, currentIndex⟩ ⟨inBounds, exactSlots, exactVisible⟩
    dsimp only at inBounds exactSlots exactVisible
    unfold metis.rhapsody.thread.arena.OrderThread.refresh_loop0.body
    by_cases more : currentIndex.val < children.val.length
    · obtain ⟨child, read, value⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.index_usize_spec children currentIndex more)
      have nodeWithin : currentIndex.val < nodes.length := by omega
      let node := nodes[currentIndex.val]
      have nodeRead : arena.val[child.val]? = some node := by
        simpa [value, node] using reads.get more nodeWithin
      have indexed : alloc.vec.Vec.index_usize arena (UScalar.cast .Usize child) = ok node := by
        simp [alloc.vec.Vec.index_usize, nodeRead]
      have counts := node_drop nodes currentIndex.val nodeWithin
      change nodeSlots (nodes.drop currentIndex.val) = node.slots.val + _ ∧
        nodeVisible (nodes.drop currentIndex.val) = node.visible.val + _ at counts
      obtain ⟨nextSlots, addedSlots, nextSlotsValue⟩ := WP.spec_imp_exists
        (Std.Usize.add_spec (x := currentSlots) (y := node.slots) (by dsimp [totalSlots] at exactSlots; omega))
      obtain ⟨nextVisible, addedVisible, nextVisibleValue⟩ := WP.spec_imp_exists
        (Std.Usize.add_spec (x := currentVisible) (y := node.visible) (by dsimp [totalVisible] at exactVisible; omega))
      obtain ⟨nextIndex, advanced, nextIndexValue⟩ := WP.spec_imp_exists
        (Std.Usize.add_spec (x := currentIndex) (y := 1#usize) (by have bound := children.property; scalar_tac))
      simp only [show (1#usize).val = 1 from rfl] at nextIndexValue
      have condition : (currentIndex < alloc.vec.Vec.len children) = true := by simpa using more
      simp only [condition, ↓reduceIte, alloc.vec.Vec.index_slice_index, read, bind_tc_ok,
        lift, indexed, addedSlots, addedVisible, advanced]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · change nextIndex.val ≤ children.val.length
        omega
      · change nextSlots.val + nodeSlots (nodes.drop nextIndex.val) = totalSlots
        rw [nextIndexValue]
        omega
      · change nextVisible.val + nodeVisible (nodes.drop nextIndex.val) = totalVisible
        rw [nextIndexValue]
        omega
      · change children.val.length - nextIndex.val < children.val.length - currentIndex.val
        omega
    · have endIndex : currentIndex.val = nodes.length := by omega
      have condition : (currentIndex < alloc.vec.Vec.len children) = false := by simpa using more
      simp only [condition]
      simpa [endIndex, nodeSlots, nodeVisible] using And.intro exactSlots exactVisible
  · exact ⟨within, rfl, rfl⟩

/-- Exactly the selected node's two counters change. -/
def Refreshed (before after : Thread) (id : Std.U32) (old : Node) (slots visible : Nat) : Prop :=
  before.nodes.val[id.val]? = some old ∧
  ∃ slotCount visibleCount : Std.Usize,
    slotCount.val = slots ∧ visibleCount.val = visible ∧
    after = { before with
      nodes := before.nodes.set (UScalar.cast .Usize id) { old with slots := slotCount, visible := visibleCount } }

/-- Leaf refresh counts all mask bits; mask hygiene is a separate invariant. -/
theorem leaf_spec (thread : Thread) (id : Std.U32) (node : Node) (frags : alloc.vec.Vec Fragment)
    (read : thread.nodes.val[id.val]? = some node) (kind : node.kind = .Leaf frags)
    (slotsFit : leafSlots frags.val ≤ Std.Usize.max)
    (visibleFit : leafVisible frags.val ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.OrderThread.refresh thread id
      ⦃ after => Refreshed thread after id node (leafSlots frags.val) (leafVisible frags.val) ⦄ := by
  obtain ⟨counts, counted, slotCount, visibleCount⟩ := WP.spec_imp_exists
    (leaf_loop_spec frags 0#usize 0#usize 0#usize (by simp) (by simpa using slotsFit)
      (by simpa using visibleFit))
  obtain ⟨within, nodeValue⟩ := List.getElem?_eq_some_iff.mp read
  have indexed : alloc.vec.Vec.index_usize thread.nodes (UScalar.cast .Usize id) = ok node := by
    simp [alloc.vec.Vec.index_usize, read]
  unfold metis.rhapsody.thread.arena.OrderThread.refresh
  simp only [lift, alloc.vec.Vec.index_slice_index, indexed, bind_tc_ok, kind, counted]
  simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
    alloc.vec.Vec.index_usize, alloc.vec.Vec.set, within, nodeValue, List.set_set, Refreshed]
  exact ⟨counts.1, by simpa using slotCount, counts.2, by simpa using visibleCount, rfl⟩

/-- Child counters are read from the original arena, including repeated IDs. -/
theorem internal_spec (thread : Thread) (id : Std.U32) (node : Node)
    (children : alloc.vec.Vec Std.U32) (nodes : List Node)
    (read : thread.nodes.val[id.val]? = some node) (kind : node.kind = .Internal children)
    (reads : Reads thread.nodes children.val nodes)
    (slotsFit : nodeSlots nodes ≤ Std.Usize.max) (visibleFit : nodeVisible nodes ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.OrderThread.refresh thread id
      ⦃ after => Refreshed thread after id node (nodeSlots nodes) (nodeVisible nodes) ⦄ := by
  obtain ⟨counts, counted, slotCount, visibleCount⟩ := WP.spec_imp_exists
    (internal_loop_spec thread.nodes children nodes reads 0#usize 0#usize 0#usize
      (by simp) (by simpa using slotsFit) (by simpa using visibleFit))
  obtain ⟨within, nodeValue⟩ := List.getElem?_eq_some_iff.mp read
  have indexed : alloc.vec.Vec.index_usize thread.nodes (UScalar.cast .Usize id) = ok node := by
    simp [alloc.vec.Vec.index_usize, read]
  unfold metis.rhapsody.thread.arena.OrderThread.refresh
  simp only [lift, alloc.vec.Vec.index_slice_index, indexed, bind_tc_ok, kind, counted]
  simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
    alloc.vec.Vec.index_usize, alloc.vec.Vec.set, within, nodeValue, List.set_set, Refreshed]
  exact ⟨counts.1, by simpa using slotCount, counts.2, by simpa using visibleCount, rfl⟩

theorem Refreshed.retains_metadata (before after : Thread) (id : Std.U32) (old : Node)
    (slots visible : Nat) (changed : Refreshed before after id old slots visible) :
    after.free = before.free ∧ ArenaAllocation.RetainsMetadata before after := by
  rcases changed with ⟨_, slotCount, visibleCount, _, _, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem Refreshed.preserves (before after : Thread) (id : Std.U32) (old : Node)
    (slots visible : Nat) (changed : Refreshed before after id old slots visible)
    (tree : SlotTraversal.Tree) (represented : SlotTraversal.Represents before tree) :
    SlotTraversal.Represents after tree := by
  rcases changed with ⟨read, slotCount, visibleCount, _, _, rfl⟩
  apply ArenaAllocation.preserves_interpretation before _ _ tree represented
  intro other node lookup
  by_cases same : other.val = id.val
  · have equal : node = old := by rw [same, read] at lookup; exact Option.some.inj lookup.symm
    subst node
    refine ⟨{ old with slots := slotCount, visible := visibleCount }, ?_, rfl⟩
    have within := (List.getElem?_eq_some_iff.mp read).choose
    simp [alloc.vec.Vec.set, same, within]
  · exact ⟨node, by simpa [alloc.vec.Vec.set, List.getElem?_set_ne (Ne.symm same)] using lookup, rfl⟩

end EpochBasis.ArenaRefresh

/-- info: 'EpochBasis.ArenaRefresh.leaf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaRefresh.leaf_spec

/-- info: 'EpochBasis.ArenaRefresh.internal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaRefresh.internal_spec

/-- info: 'EpochBasis.ArenaRefresh.Refreshed.retains_metadata' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EpochBasis.ArenaRefresh.Refreshed.retains_metadata

/-- info: 'EpochBasis.ArenaRefresh.Refreshed.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaRefresh.Refreshed.preserves

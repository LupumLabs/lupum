/- Exact preparation and metadata effects of the source arena constructor. -/
import EpochBasis.ArenaRefresh

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.ArenaConstruction

abbrev Thread := SlotFold.Thread
abbrev Node := SlotTraversal.Node
abbrev Fragment := SlotBuffers.Fragment
abbrev Dot := metis.dot.Dot

def baseDot (frag : Fragment) : Dot := { station := frag.station, counter := frag.base }

/-- Base collection retains the caller's prefix and visits each remaining fragment once. -/
theorem bases_spec (frags : alloc.vec.Vec Fragment) (bases : alloc.vec.Vec Dot) (index : Std.Usize)
    (within : index.val ≤ frags.val.length)
    (capacity : bases.val.length + (frags.val.length - index.val) ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0_loop0 frags bases index
      ⦃ out => out.val = bases.val ++ (frags.val.drop index.val).map baseDot ⦄ := by
  unfold metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0_loop0
  let target := bases.val ++ (frags.val.drop index.val).map baseDot
  apply loop.spec_decr_nat
    (measure := fun state : alloc.vec.Vec Dot × Std.Usize => frags.val.length - state.2.val)
    (inv := fun state => state.2.val ≤ frags.val.length ∧
      state.1.val.length + (frags.val.length - state.2.val) ≤ Std.Usize.max ∧
      state.1.val ++ (frags.val.drop state.2.val).map baseDot = target)
    (post := fun out : alloc.vec.Vec Dot => out.val = target)
  · rintro ⟨current, position⟩ ⟨inBounds, fits, meaning⟩
    dsimp only at inBounds fits meaning
    unfold metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0_loop0.body
    by_cases more : position.val < frags.val.length
    · obtain ⟨frag, read, value⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.index_usize_spec frags position more)
      obtain ⟨pushed, push, pushedValue⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.push_spec current (baseDot frag) (by omega))
      obtain ⟨next, advanced, nextValue⟩ := WP.spec_imp_exists
        (Std.Usize.add_spec (x := position) (y := 1#usize) (by have bound := frags.property; scalar_tac))
      simp only [show (1#usize).val = 1 from rfl] at nextValue
      have suffix := List.drop_eq_getElem_cons more
      rw [← value] at suffix
      have condition : (position < alloc.vec.Vec.len frags) = true := by simpa using more
      simp only [condition, ↓reduceIte, alloc.vec.Vec.index_slice_index, read, bind_tc_ok,
        metis.rhapsody.thread.arena.model.Fragment.base_dot, metis.dot.Dot.new]
      change (do
        let out ← alloc.vec.Vec.push current (baseDot frag)
        let index ← position + 1#usize
        ok (cont (out, index))) ⦃ _ ⦄
      rw [push, bind_tc_ok, advanced]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · change next.val ≤ frags.val.length
        omega
      · change pushed.val.length + (frags.val.length - next.val) ≤ Std.Usize.max
        simp only [pushedValue, List.length_append, List.length_singleton]
        omega
      · change pushed.val ++ (frags.val.drop next.val).map baseDot = target
        rw [pushedValue, nextValue]
        rw [suffix, List.map_cons] at meaning
        simpa [List.append_assoc] using meaning
      · change frags.val.length - next.val < frags.val.length - position.val
        omega
    · have endIndex : position.val = frags.val.length := by omega
      have condition : (position < alloc.vec.Vec.len frags) = false := by simpa using more
      simp only [condition]
      simpa [endIndex] using meaning
  · exact ⟨within, capacity, rfl⟩

def indexEntries (leaf : Std.U32) (entries : List (Dot × Std.U32)) (bases : List Dot) :
    List (Dot × Std.U32) :=
  bases.foldl (fun entries dot => Refound.insertDot dot leaf entries) entries

/-- The actual index loop preserves every other field and its ordered replacement semantics. -/
theorem index_spec (iter : alloc.vec.into_iter.IntoIter Dot) (thread : Thread) (leaf : Std.U32) :
    metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0_loop1 iter thread leaf
      ⦃ after => after = { thread with
        index := { entries := indexEntries leaf thread.index.entries iter.val } } ⦄ := by
  unfold metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0_loop1
  let target : Thread := { thread with
    index := { entries := indexEntries leaf thread.index.entries iter.val } }
  apply loop.spec_decr_nat
    (measure := fun state : alloc.vec.into_iter.IntoIter Dot × Thread => state.1.val.length)
    (inv := fun state => { state.2 with
      index := { entries := indexEntries leaf state.2.index.entries state.1.val } } = target)
    (post := fun after : Thread => after = target)
  · rintro ⟨⟨remaining, bound⟩, current⟩ meaning
    cases remaining with
    | nil =>
        simpa [metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0_loop1.body,
          alloc.vec.into_iter.IteratorIntoIter.next, indexEntries] using meaning
    | cons dot rest =>
        simp only [metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0_loop1.body,
          alloc.vec.into_iter.IteratorIntoIter.next, bind_tc_ok, Refound.insert_exact]
        exact ⟨by simpa [indexEntries] using meaning, by simp⟩
  · rfl

/-- One fresh leaf extends the arena and updates only its base-dot index entries. -/
def BuiltLeaf (before after : Thread) (id : Std.U32) (frags : alloc.vec.Vec Fragment) : Prop :=
  ∃ node : Node, node.parent = metis.rhapsody.thread.NIL ∧ node.kind = .Leaf frags ∧
    node.slots.val = ArenaRefresh.leafSlots frags.val ∧
    node.visible.val = ArenaRefresh.leafVisible frags.val ∧
    id.val = before.nodes.val.length ∧ id ≠ metis.rhapsody.thread.NIL ∧
    after.nodes.val = before.nodes.val ++ [node] ∧
    after.free = before.free ∧ after.root = before.root ∧ after.regions = before.regions ∧
    after.index.entries = indexEntries id before.index.entries (frags.val.map baseDot)

theorem BuiltLeaf.preserves (before after : Thread) (id : Std.U32) (frags : alloc.vec.Vec Fragment)
    (built : BuiltLeaf before after id frags) (tree : SlotTraversal.Tree)
    (represented : SlotTraversal.Represents before tree) : SlotTraversal.Represents after tree := by
  rcases built with ⟨node, _, _, _, _, _, _, nodes, _⟩
  apply ArenaAllocation.preserves_interpretation before after _ tree represented
  intro oldId old read
  refine ⟨old, ?_, rfl⟩
  rw [nodes, List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

theorem BuiltLeaf.represents (before after : Thread) (id : Std.U32) (frags : alloc.vec.Vec Fragment)
    (built : BuiltLeaf before after id frags) (count : frags.val.length ≤ 8)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64) :
    SlotTraversal.Represents after (.leaf id frags) := by
  rcases built with ⟨node, _, kind, _, _, identifier, _, nodes, _⟩
  apply SlotTraversal.represents_leaf after id frags node _ kind count widths
  simp [nodes, identifier]

private theorem sum_bound {T : Type} (values : List T) (count : T → Nat) (limit : Nat)
    (bounded : ∀ value ∈ values, count value ≤ limit) :
    (values.map count).sum ≤ values.length * limit := by
  induction values with
  | nil => simp
  | cons value rest ih =>
      have first := bounded value (by simp)
      have tail := ih (fun value present => bounded value (by simp [present]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem leaf_bounds (frags : alloc.vec.Vec Fragment) (count : frags.val.length ≤ 8)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64) :
    ArenaRefresh.leafSlots frags.val ≤ Std.Usize.max ∧
      ArenaRefresh.leafVisible frags.val ≤ Std.Usize.max := by
  have slots := sum_bound frags.val (fun frag => frag.len.val) 64 widths
  have visible := sum_bound frags.val (fun frag => frag.visible.bv.cpop.toNat) 64 (by
    intro frag _
    obtain ⟨_, _, exact, bound⟩ := WP.spec_imp_exists (EpochBasis.count_ones_spec frag.visible)
    omega)
  have max : 512 ≤ Std.Usize.max := by scalar_tac
  change (frags.val.map (fun frag => frag.len.val)).sum ≤ Std.Usize.max ∧
    (frags.val.map (fun frag => frag.visible.bv.cpop.toNat)).sum ≤ Std.Usize.max
  constructor <;> omega

/-- The source leaf iteration performs cloning, allocation, indexing, refresh, and level append. -/
theorem leaf_step_spec (iter : core.slice.iter.Chunks Fragment) (thread : Thread)
    (level : alloc.vec.Vec Std.U32) (width : iter.width.val = 8)
    (nonempty : iter.remaining.val ≠ []) (free : thread.free.val = [])
    (arenaCapacity : thread.nodes.val.length < Std.U32.max)
    (levelCapacity : level.val.length < Std.Usize.max)
    (widths : ∀ frag ∈ iter.remaining.val.take 8, frag.len.val ≤ 64) :
    metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0.body iter thread level
      ⦃ result => ∃ next after above id frags,
        result = .cont (next, after, above) ∧ next.width = iter.width ∧
        next.remaining.val = iter.remaining.val.drop 8 ∧ frags.val = iter.remaining.val.take 8 ∧
        above.val = level.val ++ [id] ∧ BuiltLeaf thread after id frags ∧
        SlotTraversal.Represents after (.leaf id frags) ⦄ := by
  let part : Slice Fragment := ⟨iter.remaining.val.take iter.width.val, by
    have bound := iter.remaining.property
    simp only [List.length_take]
    omega⟩
  let next := { iter with remaining := (⟨iter.remaining.val.drop iter.width.val, by
    have bound := iter.remaining.property
    simp only [List.length_drop]
    omega⟩ : Slice Fragment) }
  have nextResult : core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next iter =
      ok (some part, next) := by
    simp [core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
      List.isEmpty_eq_false_iff.mpr nonempty, part, next]
  obtain ⟨taken, cloned, takenValue⟩ := WP.spec_imp_exists
    (alloc.slice.Slice.to_vec_spec metis.rhapsody.thread.arena.model.Fragment.Insts.CoreCloneClone
      part (by intro frag _; rfl))
  have takenValues : taken.val = iter.remaining.val.take 8 := by
    simpa [part, width] using congrArg Subtype.val takenValue.symm
  let bases := alloc.vec.Vec.with_capacity Dot (alloc.vec.Vec.len taken)
  obtain ⟨collected, collectedResult, collectedValue⟩ := WP.spec_imp_exists
    (bases_spec taken bases 0#usize (by simp) (by have bound := taken.property; simpa [bases, alloc.vec.Vec.with_capacity] using bound))
  have collectedValues : collected.val = taken.val.map baseDot := by simpa [bases, alloc.vec.Vec.with_capacity] using collectedValue
  let initial : Node := {
    parent := metis.rhapsody.thread.NIL
    slots := 0#usize
    visible := 0#usize
    kind := .Leaf taken }
  obtain ⟨allocation, allocated, identifier, nodes, allocatedFree, metadata⟩ := WP.spec_imp_exists
    (ArenaAllocation.append_spec thread initial free arenaCapacity)
  rcases allocation with ⟨id, allocatedThread⟩
  dsimp only at identifier nodes allocatedFree metadata
  have live : id ≠ metis.rhapsody.thread.NIL := by
    intro equal
    have below : id.val < Std.U32.max := by simpa [identifier] using arenaCapacity
    simp [equal, metis.rhapsody.thread.NIL, core.num.U32.MAX,
      Std.U32.max, Std.U32.rMax, Std.U32.numBits] at below
  have allocatedRead : allocatedThread.nodes.val[id.val]? = some initial := by simp [nodes, identifier]
  obtain ⟨indexed, indexedResult, indexedValue⟩ := WP.spec_imp_exists
    (index_spec collected allocatedThread id)
  have indexedRead : indexed.nodes.val[id.val]? = some initial := by simpa [indexedValue] using allocatedRead
  have small : taken.val.length ≤ 8 := by simp [takenValues]
  have validWidths : ∀ frag ∈ taken.val, frag.len.val ≤ 64 := by simpa [takenValues] using widths
  have fits := leaf_bounds taken small validWidths
  obtain ⟨refreshed, refreshedResult, changed⟩ := WP.spec_imp_exists
    (ArenaRefresh.leaf_spec indexed id initial taken indexedRead rfl fits.1 fits.2)
  obtain ⟨above, pushed, aboveValue⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec level id levelCapacity)
  unfold metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0.body
  simp only [nextResult, bind_tc_ok]
  dsimp! only
  rw [cloned]
  simp only [bind_tc_ok]
  change (do
    let collected ← metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0_loop0 taken bases 0#usize
    let (id, after) ← metis.rhapsody.thread.arena.OrderThread.alloc thread initial
    let iter ← alloc.vec.IntoIteratorVec.into_iter collected
    let after ← metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0_loop1 iter after id
    let after ← metis.rhapsody.thread.arena.OrderThread.refresh after id
    let above ← alloc.vec.Vec.push level id
    ok (cont (next, after, above))) ⦃ _ ⦄
  rw [collectedResult, bind_tc_ok, allocated]
  simp only [bind_tc_ok]
  dsimp! only
  simp only [bind_tc_ok, alloc.vec.IntoIteratorVec.into_iter, indexedResult, refreshedResult, pushed]
  refine ⟨next, refreshed, above, id, taken, rfl, rfl, ?_, takenValues, aboveValue, ?_⟩
  · simp [next, width]
  · have built : BuiltLeaf thread refreshed id taken := by
      rcases changed with ⟨_, slots, visible, slotCount, visibleCount, changed⟩
      refine ⟨{ initial with slots, visible }, rfl, rfl, slotCount, visibleCount, identifier, live, ?_, ?_, ?_, ?_, ?_⟩
      · simp [changed, indexedValue, alloc.vec.Vec.set, nodes, identifier]
      · have freeKept : allocatedThread.free = thread.free := by
          apply Subtype.ext
          exact allocatedFree.trans free.symm
        simpa [changed, indexedValue] using freeKept
      · simpa [changed, indexedValue] using metadata.1
      · simpa [changed, indexedValue] using metadata.2.2
      · simpa [changed, indexedValue, collectedValues] using congrArg
          (fun index => indexEntries id index.entries (taken.val.map baseDot)) metadata.2.1
    exact ⟨built, BuiltLeaf.represents thread refreshed id taken built small validWidths⟩

end EpochBasis.ArenaConstruction

/-- info: 'EpochBasis.ArenaConstruction.bases_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaConstruction.bases_spec

/-- info: 'EpochBasis.ArenaConstruction.index_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaConstruction.index_spec

/-- info: 'EpochBasis.ArenaConstruction.BuiltLeaf.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaConstruction.BuiltLeaf.preserves

/-- info: 'EpochBasis.ArenaConstruction.BuiltLeaf.represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaConstruction.BuiltLeaf.represents

/-- info: 'EpochBasis.ArenaConstruction.leaf_step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaConstruction.leaf_step_spec

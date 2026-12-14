/- The complete source leaf pass constructs an ordered, fresh arena forest. -/
import EpochBasis.ArenaConstruction

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.ArenaLeaves

abbrev Thread := SlotFold.Thread
abbrev Fragment := SlotBuffers.Fragment
abbrev Tree := SlotTraversal.Tree

/-- A source-ordered chain of exact leaf effects; every appended leaf is nonempty. -/
inductive BuiltLeaves (before : Thread) : Thread → List Tree → List Fragment → Prop where
  | nil : BuiltLeaves before before [] []
  | snoc {middle after : Thread} {forest : List Tree} {processed : List Fragment}
      {id : Std.U32} {frags : alloc.vec.Vec Fragment}
      (previous : BuiltLeaves before middle forest processed)
      (built : ArenaConstruction.BuiltLeaf middle after id frags)
      (nonempty : frags.val ≠ []) (count : frags.val.length ≤ 8)
      (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64) :
      BuiltLeaves before after (forest ++ [SlotTraversal.Tree.leaf id frags]) (processed ++ frags.val)

def leafCount (length : Nat) : Nat := (length + 7) / 8

private theorem count_drop (length : Nat) (nonempty : 0 < length) :
    leafCount length = leafCount (length - 8) + 1 := by
  unfold leafCount
  omega

/-- The original nodes remain an exact prefix, and each leaf consumes one arena slot. -/
theorem BuiltLeaves.frame {before after : Thread} {forest : List Tree} {frags : List Fragment}
    (built : BuiltLeaves before after forest frags) :
    ∃ nodes, after.nodes.val = before.nodes.val ++ nodes ∧ nodes.length = forest.length ∧
      after.free = before.free ∧ after.root = before.root ∧ after.regions = before.regions := by
  induction built with
  | nil => exact ⟨[], by simp, rfl, rfl, rfl, rfl⟩
  | snoc previous step nonempty count widths ih =>
      rcases ih with ⟨nodes, old, size, free, root, regions⟩
      rcases step with ⟨node, _, _, _, _, _, _, added, keptFree, keptRoot, keptRegions, _⟩
      exact ⟨nodes ++ [node], by simpa [old, List.append_assoc] using added,
        by simpa using size, keptFree.trans free, keptRoot.trans root, keptRegions.trans regions⟩

theorem BuiltLeaves.preserves {before after : Thread} {forest : List Tree} {frags : List Fragment}
    (built : BuiltLeaves before after forest frags) (tree : Tree)
    (represented : SlotTraversal.Represents before tree) : SlotTraversal.Represents after tree := by
  induction built with
  | nil => exact represented
  | snoc previous step nonempty count widths ih =>
      exact ArenaConstruction.BuiltLeaf.preserves _ _ _ _ step tree ih

theorem BuiltLeaves.represents {before after : Thread} {forest : List Tree} {frags : List Fragment}
    (built : BuiltLeaves before after forest frags) : SlotTraversal.RepresentsForest after forest := by
  induction built with
  | nil => simp [SlotTraversal.RepresentsForest]
  | snoc previous step nonempty count widths ih =>
      intro tree present
      rcases List.mem_append.mp present with old | added
      · exact ArenaConstruction.BuiltLeaf.preserves _ _ _ _ step tree (ih tree old)
      · simp only [List.mem_singleton] at added
        subst tree
        exact ArenaConstruction.BuiltLeaf.represents _ _ _ _ step count widths

theorem BuiltLeaves.entries {before after : Thread} {forest : List Tree} {frags : List Fragment}
    (built : BuiltLeaves before after forest frags) :
    SlotTraversal.entries forest = frags.flatMap SlotBuffers.fragmentSlots := by
  induction built with
  | nil => rfl
  | snoc previous step nonempty count widths ih =>
      simpa [SlotTraversal.entries, SlotTraversal.Tree.entries, List.flatMap_append] using ih

/-- Fresh IDs are consecutive in allocation order, independently of fragment identities. -/
theorem BuiltLeaves.ids {before after : Thread} {forest : List Tree} {frags : List Fragment}
    (built : BuiltLeaves before after forest frags) :
    forest.map (fun tree => tree.id.val) = List.range' before.nodes.val.length forest.length := by
  induction built with
  | nil => simp
  | @snoc middle after forest processed id frags previous step nonempty count widths ih =>
      obtain ⟨nodes, old, size, _⟩ := previous.frame
      rcases step with ⟨node, _, _, _, _, identifier, _⟩
      have position : id.val = before.nodes.val.length + forest.length := by
        simp [identifier, old, size]
      simpa [List.map_append, SlotTraversal.Tree.id, ih, position, List.range'_concat]

theorem BuiltLeaves.live {before after : Thread} {forest : List Tree} {frags : List Fragment}
    (built : BuiltLeaves before after forest frags) :
    ∀ tree ∈ forest, tree.id ≠ metis.rhapsody.thread.NIL := by
  induction built with
  | nil => simp
  | snoc previous step nonempty count widths ih =>
      intro tree present
      rcases List.mem_append.mp present with old | added
      · exact ih tree old
      · simp only [List.mem_singleton] at added
        subst tree
        rcases step with ⟨_, _, _, _, _, _, live, _⟩
        exact live

theorem BuiltLeaves.work {before after : Thread} {forest : List Tree} {frags : List Fragment}
    (built : BuiltLeaves before after forest frags) : SlotTraversal.work forest = forest.length := by
  induction built with
  | nil => rfl
  | snoc previous step nonempty count widths ih =>
      simpa [SlotTraversal.work, SlotTraversal.Tree.work, List.map_append, List.sum_append] using ih

theorem BuiltLeaves.nonempty {before after : Thread} {forest : List Tree} {frags : List Fragment}
    (built : BuiltLeaves before after forest frags) : forest = [] ↔ frags = [] := by
  cases built with
  | nil => simp
  | snoc previous step nonempty count widths => simp [nonempty]

/-- The entire generated leaf loop terminates under a budget for every remaining chunk. -/
theorem leaf_pass_spec (iter : core.slice.iter.Chunks Fragment) (thread : Thread)
    (level : alloc.vec.Vec Std.U32) (width : iter.width.val = 8)
    (free : thread.free.val = [])
    (arenaCapacity : thread.nodes.val.length + leafCount iter.remaining.val.length ≤ Std.U32.max)
    (levelCapacity : level.val.length + leafCount iter.remaining.val.length ≤ Std.Usize.max)
    (widths : ∀ frag ∈ iter.remaining.val, frag.len.val ≤ 64) :
    metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0 iter thread level
      ⦃ result => ∃ forest, BuiltLeaves thread result.1 forest iter.remaining.val ∧
        result.2.val = level.val ++ forest.map SlotTraversal.Tree.id ∧
        forest.length = leafCount iter.remaining.val.length ⦄ := by
  unfold metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0
  apply loop.spec_decr_nat
    (measure := fun state : core.slice.iter.Chunks Fragment × Thread × alloc.vec.Vec Std.U32 =>
      state.1.remaining.val.length)
    (inv := fun state => state.1.width.val = 8 ∧ state.2.1.free.val = [] ∧
      state.2.1.nodes.val.length + leafCount state.1.remaining.val.length ≤ Std.U32.max ∧
      state.2.2.val.length + leafCount state.1.remaining.val.length ≤ Std.Usize.max ∧
      (∀ frag ∈ state.1.remaining.val, frag.len.val ≤ 64) ∧
      ∃ forest processed, BuiltLeaves thread state.2.1 forest processed ∧
        processed ++ state.1.remaining.val = iter.remaining.val ∧
        state.2.2.val = level.val ++ forest.map SlotTraversal.Tree.id ∧
        forest.length + leafCount state.1.remaining.val.length = leafCount iter.remaining.val.length)
  · rintro ⟨current, arena, above⟩ ⟨chunkWidth, emptyFree, arenaFits, levelFits, validWidths,
      forest, processed, built, partition, ordered, counted⟩
    dsimp only at chunkWidth emptyFree arenaFits levelFits validWidths partition ordered counted built
    dsimp! only
    by_cases empty : current.remaining.val = []
    · have done : metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0.body current arena above =
          ok (.done (arena, above)) := by
        simp [metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0.body,
          core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next, empty]
      rw [done]
      have all : processed = iter.remaining.val := by simpa [empty] using partition
      exact ⟨forest, all ▸ built, ordered, by simpa [empty, leafCount] using counted⟩
    · have positive : 0 < current.remaining.val.length := List.length_pos_iff.mpr empty
      have chunks := count_drop current.remaining.val.length positive
      obtain ⟨result, executed, next, after, higher, id, frags, outcome, nextWidth,
        remaining, taken, appended, step, represented⟩ := WP.spec_imp_exists
        (ArenaConstruction.leaf_step_spec current arena above chunkWidth empty emptyFree
          (by omega) (by omega) (fun frag present => validWidths frag (List.mem_of_mem_take present)))
      have leafNonempty : frags.val ≠ [] := by
        rw [taken]
        intro absent
        have lengths := congrArg List.length absent
        simp only [List.length_take, List.length_nil] at lengths
        omega
      have leafSmall : frags.val.length ≤ 8 := by simp [taken]
      have leafWidths : ∀ frag ∈ frags.val, frag.len.val ≤ 64 := by
        intro frag present
        rw [taken] at present
        exact validWidths frag (List.mem_of_mem_take present)
      have extended := BuiltLeaves.snoc built step leafNonempty leafSmall leafWidths
      obtain ⟨node, _, _, _, _, _, _, added, keptFree, _⟩ := step
      rw [executed, outcome]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, forest ++ [SlotTraversal.Tree.leaf id frags], processed ++ frags.val,
        extended, ?_, ?_, ?_⟩, ?_⟩
      · simpa [nextWidth] using chunkWidth
      · simpa [keptFree] using emptyFree
      · change after.nodes.val.length + leafCount next.remaining.val.length ≤ Std.U32.max
        simp only [added, List.length_append, List.length_singleton, remaining, List.length_drop]
        omega
      · change higher.val.length + leafCount next.remaining.val.length ≤ Std.Usize.max
        simp only [appended, List.length_append, List.length_singleton, remaining, List.length_drop]
        omega
      · intro frag present
        rw [remaining] at present
        exact validWidths frag (List.mem_of_mem_drop present)
      · change (processed ++ frags.val) ++ next.remaining.val = iter.remaining.val
        simpa [taken, remaining, List.append_assoc] using partition
      · change higher.val = level.val ++ (forest ++ [SlotTraversal.Tree.leaf id frags]).map SlotTraversal.Tree.id
        simp [appended, ordered, List.map_append, SlotTraversal.Tree.id, List.append_assoc]
      · change (forest ++ [SlotTraversal.Tree.leaf id frags]).length + leafCount next.remaining.val.length = _
        simp only [List.length_append, List.length_singleton, remaining, List.length_drop]
        omega
      · change next.remaining.val.length < current.remaining.val.length
        simp only [remaining, List.length_drop]
        omega
  · exact ⟨width, free, arenaCapacity, levelCapacity, widths, [], [], .nil,
      by simp, by simp, by simp⟩

/-- Chunk creation and the empty initial level discharge the leaf pass's setup obligations. -/
theorem initialize_spec (frags : Slice Fragment) (thread : Thread)
    (free : thread.free.val = [])
    (arenaCapacity : thread.nodes.val.length + leafCount frags.val.length ≤ Std.U32.max)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64) :
    (do
      let iter ← core.slice.Slice.chunks frags metis.rhapsody.thread.arena.model.LEAF_FRAGS
      metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop0 iter thread
        (alloc.vec.Vec.new Std.U32))
      ⦃ result => ∃ forest, BuiltLeaves thread result.1 forest frags.val ∧
        result.2.val = forest.map SlotTraversal.Tree.id ∧
        forest.length = leafCount frags.val.length ⦄ := by
  obtain ⟨iter, created, remaining, width⟩ := WP.spec_imp_exists
    (ChunksModel.create_spec frags metis.rhapsody.thread.arena.model.LEAF_FRAGS (by simp [metis.rhapsody.thread.arena.model.LEAF_FRAGS]))
  rw [created, bind_tc_ok]
  have small : leafCount frags.val.length ≤ frags.val.length := by unfold leafCount; omega
  simpa [remaining, alloc.vec.Vec.new] using
    leaf_pass_spec iter thread (alloc.vec.Vec.new Std.U32)
      (by simp [width, metis.rhapsody.thread.arena.model.LEAF_FRAGS]) free
      (by simpa [remaining] using arenaCapacity)
      (by have bound := frags.property; simpa [remaining, alloc.vec.Vec.new] using le_trans small bound)
      (by simpa [remaining] using widths)

end EpochBasis.ArenaLeaves

/-- info: 'EpochBasis.ArenaLeaves.BuiltLeaves.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLeaves.BuiltLeaves.frame

/-- info: 'EpochBasis.ArenaLeaves.BuiltLeaves.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLeaves.BuiltLeaves.preserves

/-- info: 'EpochBasis.ArenaLeaves.BuiltLeaves.represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLeaves.BuiltLeaves.represents

/-- info: 'EpochBasis.ArenaLeaves.BuiltLeaves.entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLeaves.BuiltLeaves.entries

/-- info: 'EpochBasis.ArenaLeaves.BuiltLeaves.ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLeaves.BuiltLeaves.ids

/-- info: 'EpochBasis.ArenaLeaves.BuiltLeaves.live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLeaves.BuiltLeaves.live

/-- info: 'EpochBasis.ArenaLeaves.BuiltLeaves.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLeaves.BuiltLeaves.work

/-- info: 'EpochBasis.ArenaLeaves.BuiltLeaves.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLeaves.BuiltLeaves.nonempty

/-- info: 'EpochBasis.ArenaLeaves.leaf_pass_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLeaves.leaf_pass_spec

/-- info: 'EpochBasis.ArenaLeaves.initialize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaLeaves.initialize_spec

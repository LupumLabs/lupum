/- A finite measured forest collapses to one tree under a cumulative allocation budget. -/
import EpochBasis.ArenaLevels

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.ArenaAssembly

abbrev Thread := SlotFold.Thread
abbrev Tree := SlotTraversal.Tree

inductive BuiltLevels (before : Thread) (input : List Tree) : Thread → List Tree → Prop where
  | nil : BuiltLevels before input before input
  | snoc {middle after : Thread} {forest output : List Tree}
      (previous : BuiltLevels before input middle forest)
      (level : ArenaLevels.BuiltLevel middle after output forest)
      (multiple : 1 < forest.length)
      (counted : output.length = ArenaLevels.branchCount forest.length) :
      BuiltLevels before input after output

/-- New nodes account for exactly the additional unfolding work. -/
theorem BuiltLevels.budget {before after : Thread} {input forest : List Tree}
    (built : BuiltLevels before input after forest) :
    ∃ allocated, after.nodes.val.length = before.nodes.val.length + allocated ∧
      SlotTraversal.work forest = SlotTraversal.work input + allocated ∧
      allocated + forest.length ≤ input.length := by
  induction built with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | @snoc middle after forest output previous level multiple counted ih =>
      obtain ⟨allocated, size, work, bound⟩ := ih
      have nextSize := level.frame.1
      have nextWork := level.work
      have shrink := (ArenaLevels.count_budget _ multiple).2.2
      refine ⟨allocated + output.length, ?_, ?_, ?_⟩ <;> omega

theorem BuiltLevels.frame {before after : Thread} {input forest : List Tree}
    (built : BuiltLevels before input after forest) :
    after.free = before.free ∧ ArenaAllocation.RetainsMetadata before after := by
  induction built with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | snoc previous level multiple counted ih =>
      obtain ⟨_, keptFree, keptRoot, keptIndex, keptRegions⟩ := level.frame
      obtain ⟨free, root, index, regions⟩ := ih
      exact ⟨keptFree.trans free, keptRoot.trans root, keptIndex.trans index, keptRegions.trans regions⟩

theorem BuiltLevels.measured {before after : Thread} {input forest : List Tree}
    (built : BuiltLevels before input after forest)
    (measured : ∀ tree ∈ input, ArenaMeasures.Measured before tree) :
    ∀ tree ∈ forest, ArenaMeasures.Measured after tree := by
  cases built with
  | nil => exact measured
  | snoc previous level multiple counted => exact level.measured

theorem BuiltLevels.live {before after : Thread} {input forest : List Tree}
    (built : BuiltLevels before input after forest)
    (live : ∀ tree ∈ input, tree.id ≠ metis.rhapsody.thread.NIL) :
    ∀ tree ∈ forest, tree.id ≠ metis.rhapsody.thread.NIL := by
  cases built with
  | nil => exact live
  | snoc previous level multiple counted => exact level.live

theorem BuiltLevels.entries {before after : Thread} {input forest : List Tree}
    (built : BuiltLevels before input after forest) : SlotTraversal.entries forest = SlotTraversal.entries input := by
  induction built with
  | nil => rfl
  | snoc previous level multiple counted ih => exact level.entries.trans ih

theorem BuiltLevels.measures {before after : Thread} {input forest : List Tree}
    (built : BuiltLevels before input after forest) :
    (forest.map ArenaMeasures.slots).sum = (input.map ArenaMeasures.slots).sum ∧
      (forest.map ArenaMeasures.visible).sum = (input.map ArenaMeasures.visible).sum := by
  induction built with
  | nil => exact ⟨rfl, rfl⟩
  | snoc previous level multiple counted ih =>
      exact ⟨level.measures.1.trans ih.1, level.measures.2.trans ih.2⟩

/-- The complete generated outer loop terminates at a singleton with bounded traversal work. -/
theorem assemble_spec (thread : Thread) (level : alloc.vec.Vec Std.U32) (input : List Tree)
    (order : level.val = input.map SlotTraversal.Tree.id) (nonempty : input ≠ [])
    (free : thread.free.val = [])
    (arenaCapacity : thread.nodes.val.length + (input.length - 1) ≤ Std.U32.max)
    (workCapacity : SlotTraversal.work input + (input.length - 1) ≤ Std.Usize.max)
    (measured : ∀ tree ∈ input, ArenaMeasures.Measured thread tree)
    (slotsFit : (input.map ArenaMeasures.slots).sum ≤ Std.Usize.max)
    (visibleFit : (input.map ArenaMeasures.visible).sum ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1 thread level
      ⦃ result => ∃ tree, BuiltLevels thread input result.1 [tree] ∧
        result.2.val = [tree.id] ∧ tree.work ≤ Std.Usize.max ⦄ := by
  unfold metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1
  apply loop.spec_decr_nat
    (measure := fun state : Thread × alloc.vec.Vec Std.U32 => state.2.val.length)
    (inv := fun state => ∃ forest, BuiltLevels thread input state.1 forest ∧
      state.2.val = forest.map SlotTraversal.Tree.id ∧ forest ≠ [] ∧ state.1.free.val = [] ∧
      state.1.nodes.val.length + (forest.length - 1) ≤ Std.U32.max ∧
      SlotTraversal.work forest + (forest.length - 1) ≤ Std.Usize.max ∧
      (∀ tree ∈ forest, ArenaMeasures.Measured state.1 tree) ∧
      (forest.map ArenaMeasures.slots).sum ≤ Std.Usize.max ∧
      (forest.map ArenaMeasures.visible).sum ≤ Std.Usize.max)
  · rintro ⟨arena, current⟩ ⟨forest, built, ordered, present, emptyFree, arenaFits, workFits,
      forestMeasured, forestSlots, forestVisible⟩
    dsimp only at built ordered emptyFree arenaFits forestMeasured
    dsimp! only
    by_cases multiple : 1 < forest.length
    · have budget := ArenaLevels.count_budget forest.length multiple
      obtain ⟨result, executed, after, higher, output, outcome, nextLevel, nextOrder,
        counted, positive, smaller⟩ := WP.spec_imp_exists
        (ArenaLevels.step_spec arena current forest ordered multiple emptyFree (by omega)
          forestMeasured forestSlots forestVisible)
      rw [executed, outcome]
      have nextSize := nextLevel.frame.1
      have nextWork := nextLevel.work
      refine ⟨⟨output, .snoc built nextLevel multiple counted, nextOrder,
        List.length_pos_iff.mp positive, by simpa [nextLevel.frame.2.1] using emptyFree, ?_, ?_,
        nextLevel.measured, ?_, ?_⟩, ?_⟩
      · change after.nodes.val.length + (output.length - 1) ≤ Std.U32.max
        omega
      · omega
      · simpa only [nextLevel.measures.1] using forestSlots
      · simpa only [nextLevel.measures.2] using forestVisible
      · change higher.val.length < current.val.length
        simpa [nextOrder, ordered] using smaller
    · have condition : ¬alloc.vec.Vec.len current > 1#usize := by scalar_tac
      have done : metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1.body arena current =
          ok (.done (arena, current)) := by
        simp [metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1.body, condition]
      rw [done]
      have singleton : forest.length = 1 := by
        have positive := List.length_pos_iff.mpr present
        omega
      obtain ⟨tree, exact⟩ := List.length_eq_one_iff.mp singleton
      subst forest
      exact ⟨tree, built, by simpa using ordered, by simpa [SlotTraversal.work] using workFits⟩
  · exact ⟨input, .nil, order, nonempty, free, arenaCapacity, workCapacity, measured, slotsFit, visibleFit⟩

end EpochBasis.ArenaAssembly

/-- info: 'EpochBasis.ArenaAssembly.BuiltLevels.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAssembly.BuiltLevels.budget

/-- info: 'EpochBasis.ArenaAssembly.BuiltLevels.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAssembly.BuiltLevels.frame

/-- info: 'EpochBasis.ArenaAssembly.BuiltLevels.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAssembly.BuiltLevels.measured

/-- info: 'EpochBasis.ArenaAssembly.BuiltLevels.live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAssembly.BuiltLevels.live

/-- info: 'EpochBasis.ArenaAssembly.BuiltLevels.entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAssembly.BuiltLevels.entries

/-- info: 'EpochBasis.ArenaAssembly.BuiltLevels.measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAssembly.BuiltLevels.measures

/-- info: 'EpochBasis.ArenaAssembly.assemble_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaAssembly.assemble_spec

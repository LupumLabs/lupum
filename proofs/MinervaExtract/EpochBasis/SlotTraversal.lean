/- Finite source traversal from a bounded structural arena interpretation. -/
import EpochBasis.SlotBuffers

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.SlotTraversal

abbrev Slot := SlotFold.Slot
abbrev Slots := SlotFold.Slots
abbrev Thread := SlotFold.Thread
abbrev Fragment := SlotBuffers.Fragment
abbrev Node := metis.rhapsody.thread.arena.model.Node

/-- A finite unfolding of the reachable ordered nodes; sharing may repeat subtrees. -/
inductive Tree where
  | leaf (id : Std.U32) (frags : alloc.vec.Vec Fragment)
  | branch (id : Std.U32) (children : List Tree)

def Tree.id : Tree → Std.U32
  | .leaf id _ | .branch id _ => id

def Tree.entries : Tree → List Slot
  | .leaf _ frags => frags.val.flatMap SlotBuffers.fragmentSlots
  | .branch _ children => children.flatMap Tree.entries

def Tree.work : Tree → Nat
  | .leaf _ _ => 1
  | .branch _ children => 1 + (children.map Tree.work).sum

def entries (forest : List Tree) : List Slot := forest.flatMap Tree.entries

def work (forest : List Tree) : Nat := (forest.map Tree.work).sum

/-- Only the source reads are constrained; parent links, indices, and regions are passive. -/
inductive Represents (thread : Thread) : Tree → Prop
  | leaf (id : Std.U32) (frags : alloc.vec.Vec Fragment) (node : Node)
      (read : thread.nodes.val[id.val]? = some node)
      (kind : node.kind = .Leaf frags)
      (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64)
      (capacity : (frags.val.flatMap SlotBuffers.fragmentSlots).length ≤ Std.Usize.max) :
      Represents thread (.leaf id frags)
  | branch (id : Std.U32) (children : List Tree) (node : Node)
      (ids : alloc.vec.Vec Std.U32)
      (read : thread.nodes.val[id.val]? = some node)
      (kind : node.kind = .Internal ids)
      (order : ids.val = children.map Tree.id)
      (subtrees : ∀ tree ∈ children, Represents thread tree) :
      Represents thread (.branch id children)

/-- Native leaf width/count limits discharge the model's pending-buffer capacity premise. -/
theorem represents_leaf (thread : Thread) (id : Std.U32) (frags : alloc.vec.Vec Fragment)
    (node : Node) (read : thread.nodes.val[id.val]? = some node) (kind : node.kind = .Leaf frags)
    (count : frags.val.length ≤ 8) (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64) :
    Represents thread (.leaf id frags) :=
  Represents.leaf id frags node read kind widths
    (le_trans (SlotBuffers.leaf_slots_bound frags count widths) (by scalar_tac))

def RepresentsForest (thread : Thread) (forest : List Tree) : Prop :=
  ∀ tree ∈ forest, Represents thread tree

def RepresentsCursor (slots : Slots) (forest : List Tree) : Prop :=
  slots.stack.val = (forest.map Tree.id).reverse ∧
    RepresentsForest slots.thread forest ∧ work forest ≤ Std.Usize.max

def remaining (slots : Slots) (forest : List Tree) : List Slot :=
  slots.pending.val.reverse ++ entries forest

private theorem work_positive (tree : Tree) : 0 < tree.work := by
  cases tree <;> simp [Tree.work]

private theorem length_le_work (forest : List Tree) : forest.length ≤ work forest := by
  induction forest with
  | nil => simp [work]
  | cons tree rest ih =>
      have positive := work_positive tree
      simp only [List.length_cons, work, List.map_cons, List.sum_cons] at *
      omega

private abbrev LoopResult := Option Slot × Thread × alloc.vec.Vec Std.U32 × alloc.vec.Vec Slot

private def LoopPost (thread : Thread) (expected : List Slot) (result : LoopResult) : Prop :=
  ∃ forest, result.2.1 = thread ∧
    result.2.2.1.val = (forest.map Tree.id).reverse ∧ RepresentsForest thread forest ∧
    work forest ≤ Std.Usize.max ∧ result.1 = expected.head? ∧
    result.2.2.2.val.reverse ++ entries forest = expected.tail

private theorem node_read (thread : Thread) (id : Std.U32) (node : Node)
    (read : thread.nodes.val[id.val]? = some node) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Node)
        thread.nodes (UScalar.cast .Usize id) = ok node := by
  change alloc.vec.Vec.index_usize thread.nodes (UScalar.cast .Usize id) = ok node
  simp [alloc.vec.Vec.index_usize, read]

private theorem loop_spec (thread : Thread) (count : Nat) :
    ∀ (forest : List Tree) (pending : alloc.vec.Vec Slot) (stack : alloc.vec.Vec Std.U32),
      work forest = count → RepresentsForest thread forest →
      stack.val = (forest.map Tree.id).reverse → work forest ≤ Std.Usize.max →
      metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0 pending thread stack
        ⦃ LoopPost thread (pending.val.reverse ++ entries forest) ⦄ := by
  induction count using Nat.strong_induction_on with
  | h count ih =>
      intro forest pending stack measured represented stacked capacity
      rcases List.eq_nil_or_concat pending.val with empty | ⟨bufferedTail, slot, snoc⟩
      · have popPending : alloc.vec.Vec.pop Global pending =
            ok (none, alloc.vec.Vec.new Slot) := by simp [alloc.vec.Vec.pop, empty]
        cases forest with
        | nil =>
            unfold metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0
            rw [loop]
            simp [metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0.body,
              alloc.vec.Vec.pop, empty, stacked,
              core.option.Option.Insts.CoreOpsTry_traitTry.branch,
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
              LoopPost]
            simp [RepresentsForest, work, entries]
        | cons tree rest =>
            have treeRep := represented tree (by simp)
            have restRep : RepresentsForest thread rest := fun member present =>
              represented member (by simp [present])
            have stackShape : stack.val = (rest.map Tree.id).reverse ++ [tree.id] := by
              simpa using stacked
            let tail : alloc.vec.Vec Std.U32 :=
              ⟨(rest.map Tree.id).reverse, by
                have oldBound := stack.property
                rw [stackShape] at oldBound
                simp only [List.length_append, List.length_singleton] at oldBound
                omega⟩
            have popStack : alloc.vec.Vec.pop Global stack = ok (some tree.id, tail) := by
              simp [alloc.vec.Vec.pop, stackShape, tail]
            cases treeRep with
            | leaf id frags node read kind widths leafCapacity =>
                obtain ⟨buffer, buffered, bufferValue⟩ := WP.spec_imp_exists
                  (SlotBuffers.leaf_spec (alloc.vec.Vec.new Slot) frags (alloc.vec.Vec.len frags)
                    (by simp) widths (by simpa using leafCapacity))
                have bufferShape : buffer.val = (frags.val.flatMap SlotBuffers.fragmentSlots).reverse := by
                  simpa using bufferValue
                have smaller : work rest < count := by
                  simp only [work, List.map_cons, List.sum_cons, Tree.work] at measured ⊢
                  omega
                have later := ih (work rest) smaller rest buffer tail rfl restRep rfl (by omega)
                unfold metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0
                rw [loop]
                simp only [metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0.body,
                  popPending, bind_tc_ok]
                rw [popStack]
                simp only [bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                  lift, Tree.id]
                dsimp! only
                simp only [node_read thread id node read, kind, bind_tc_ok]
                rw [buffered]
                simpa [metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0,
                  metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0.body,
                  core.option.Option.Insts.CoreOpsTry_traitTry.branch, lift,
                  LoopPost, empty, bufferShape, entries, Tree.entries] using later
            | branch id children node ids read kind order subtrees =>
                have childCapacity : tail.val.length + ids.val.length ≤ Std.Usize.max := by
                  have small := length_le_work (children ++ rest)
                  simp only [tail, List.length_reverse, List.length_map, order,
                    List.length_map]
                  simp only [work, List.map_cons, List.sum_cons, Tree.work,
                    List.map_append, List.sum_append, List.length_append] at capacity small
                  omega
                obtain ⟨pushed, pushedResult, pushedValue⟩ := WP.spec_imp_exists
                  (SlotBuffers.children_spec tail ids (alloc.vec.Vec.len ids)
                    (by simp) childCapacity)
                have pushedShape : pushed.val = ((children ++ rest).map Tree.id).reverse := by
                  have pushedAll : pushed.val = tail.val ++ ids.val.reverse := by
                    simpa only [alloc.vec.Vec.len_val, List.take_length] using pushedValue
                  simpa [tail, order, List.map_append, List.reverse_append] using pushedAll
                have nextRep : RepresentsForest thread (children ++ rest) := by
                  intro member present
                  rcases List.mem_append.mp present with left | right
                  · exact subtrees member left
                  · exact restRep member right
                have smaller : work (children ++ rest) < count := by
                  simp only [work, List.map_cons, List.sum_cons, Tree.work,
                    List.map_append, List.sum_append] at measured ⊢
                  omega
                have later := ih (work (children ++ rest)) smaller (children ++ rest)
                  (alloc.vec.Vec.new Slot) pushed rfl nextRep pushedShape (by omega)
                unfold metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0
                rw [loop]
                simp only [metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0.body,
                  popPending, bind_tc_ok]
                rw [popStack]
                simp only [bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                  lift, Tree.id]
                dsimp! only
                simp only [node_read thread id node read, kind, bind_tc_ok]
                rw [pushedResult]
                simpa [metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0,
                  metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0.body,
                  core.option.Option.Insts.CoreOpsTry_traitTry.branch, lift,
                  LoopPost, empty, entries, Tree.entries, List.flatMap_append] using later
      · unfold metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0
        rw [loop]
        simp [metis.rhapsody.thread.arena.reads.Slots.next_slot_loop0.body,
          alloc.vec.Vec.pop, snoc, LoopPost]
        exact ⟨forest, stacked, represented, capacity, rfl⟩

/-- A bounded structural interpretation determines the exact next read and remaining slots. -/
theorem next_spec (slots : Slots) (forest : List Tree) (valid : RepresentsCursor slots forest) :
    metis.rhapsody.thread.arena.reads.Slots.next_slot slots
      ⦃ result => ∃ rest, result.2.thread = slots.thread ∧ RepresentsCursor result.2 rest ∧
        result.1 = (remaining slots forest).head? ∧
        remaining result.2 rest = (remaining slots forest).tail ⦄ := by
  obtain ⟨result, returned, rest, kept, stacked, represented, capacity, first, tail⟩ :=
    WP.spec_imp_exists (loop_spec slots.thread (work forest) forest slots.pending slots.stack
      rfl valid.2.1 valid.1 valid.2.2)
  rcases result with ⟨value, thread, stack, pending⟩
  dsimp only at kept stacked represented capacity first tail
  subst thread
  unfold metis.rhapsody.thread.arena.reads.Slots.next_slot
  rw [returned]
  exact ⟨rest, rfl, ⟨stacked, represented, capacity⟩, first, tail⟩

private theorem trace_of_remaining (sequence : List Slot) :
    ∀ (slots : Slots) (forest : List Tree), RepresentsCursor slots forest →
      remaining slots forest = sequence → SlotFold.Trace slots sequence := by
  induction sequence with
  | nil =>
      intro slots forest valid empty
      obtain ⟨result, returned, rest, _, preserved, first, _⟩ :=
        WP.spec_imp_exists (next_spec slots forest valid)
      rcases result with ⟨value, after⟩
      have ended : value = none := by simpa [empty] using first
      exact SlotFold.Trace.done (ended ▸ returned)
  | cons slot rest ih =>
      intro slots forest valid sequence
      obtain ⟨result, returned, nextForest, _, preserved, first, tail⟩ :=
        WP.spec_imp_exists (next_spec slots forest valid)
      rcases result with ⟨value, after⟩
      have emitted : value = some slot := by simpa [sequence] using first
      have suffix : remaining after nextForest = rest := by simpa [sequence] using tail
      exact SlotFold.Trace.next (emitted ▸ returned) (ih after nextForest preserved suffix)

/-- The structural predicate supplies the finite successful Trace required by the fold. -/
theorem trace_spec (slots : Slots) (forest : List Tree) (valid : RepresentsCursor slots forest) :
    SlotFold.Trace slots (remaining slots forest) :=
  trace_of_remaining _ slots forest valid rfl

/-- The sentinel root denotes an empty source; live roots retain their exact node interpretation. -/
inductive RepresentsRoot (thread : Thread) : List Tree → Prop
  | empty (root : thread.root = metis.rhapsody.thread.NIL) : RepresentsRoot thread []
  | tree (tree : Tree) (live : thread.root ≠ metis.rhapsody.thread.NIL)
      (root : tree.id = thread.root) (represented : Represents thread tree)
      (capacity : tree.work ≤ Std.Usize.max) : RepresentsRoot thread [tree]

private theorem initial_spec (thread : Thread) (forest : List Tree)
    (valid : RepresentsRoot thread forest) :
    RepresentsCursor (SlotFold.initialSlots thread) forest := by
  cases valid with
  | empty root =>
      simp [RepresentsCursor, SlotFold.initialSlots, root, RepresentsForest, work]
  | tree tree live root represented capacity =>
      simp [RepresentsCursor, SlotFold.initialSlots, live, root, RepresentsForest, work,
        represented, capacity]

/-- A represented source root has the actual finite trace of its recursive slot denotation. -/
theorem root_trace (thread : Thread) (forest : List Tree) (valid : RepresentsRoot thread forest) :
    SlotFold.Trace (SlotFold.initialSlots thread) (entries forest) := by
  simpa [remaining, SlotFold.initialSlots] using
    trace_spec (SlotFold.initialSlots thread) forest (initial_spec thread forest valid)

/-- Structural traversal discharges the execution premise of exact source materialization. -/
theorem consignment_exact (thread : Thread) (forest : List Tree)
    (valid : RepresentsRoot thread forest) (map : SlotFold.Map) :
    metis.rhapsody.refound.consignment.consignment_parts_extraction_root thread map =
      (do
        let (skeleton, visible) ← SlotFold.materialize map SlotFold.initialState (entries forest)
        ok ({ skeleton, visible } : SlotFold.Parts)) :=
  SlotFold.root_exact thread map (entries forest) (root_trace thread forest valid)

/-- Bounded source structure and per-visited-station map bounds make materialization total. -/
theorem consignment_spec (thread : Thread) (forest : List Tree)
    (valid : RepresentsRoot thread forest) (map : SlotFold.Map)
    (bounded : ∀ slot ∈ entries forest,
      (Refound.live map slot.1).val ≤ (Refound.ceiling map slot.1).val) :
    metis.rhapsody.refound.consignment.consignment_parts_extraction_root thread map
      ⦃ parts => Station.WholeCanonical parts.visible ∧
        SlotFold.materialize map SlotFold.initialState (entries forest) =
          ok (parts.skeleton, parts.visible) ⦄ :=
  SlotFold.root_spec thread map (entries forest) (root_trace thread forest valid) bounded

end EpochBasis.SlotTraversal

/-- info: 'EpochBasis.SlotTraversal.represents_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotTraversal.represents_leaf

/-- info: 'EpochBasis.SlotTraversal.next_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotTraversal.next_spec

/-- info: 'EpochBasis.SlotTraversal.trace_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotTraversal.trace_spec

/-- info: 'EpochBasis.SlotTraversal.root_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotTraversal.root_trace

/-- info: 'EpochBasis.SlotTraversal.consignment_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotTraversal.consignment_exact

/-- info: 'EpochBasis.SlotTraversal.consignment_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.SlotTraversal.consignment_spec

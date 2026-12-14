/- Exact source parent writes retain every node kind and cached aggregate. -/
import EpochBasis.ArenaRefresh

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.ArenaParents

abbrev Thread := SlotFold.Thread
abbrev Node := SlotTraversal.Node

/-- Each write carries its successful original lookup, including repeated child IDs. -/
inductive ParentWrites : Thread → Thread → Std.U32 → List Std.U32 → Prop where
  | nil (thread : Thread) (parent : Std.U32) : ParentWrites thread thread parent []
  | cons {before after : Thread} {parent child : Std.U32} {children : List Std.U32} {node : Node}
      (read : before.nodes.val[child.val]? = some node)
      (rest : ParentWrites { before with
        nodes := before.nodes.set (UScalar.cast .Usize child) { node with parent } } after parent children) :
      ParentWrites before after parent (child :: children)

theorem ParentWrites.frame {before after : Thread} {parent : Std.U32} {children : List Std.U32}
    (writes : ParentWrites before after parent children) :
    after.nodes.val.length = before.nodes.val.length ∧ after.free = before.free ∧
      ArenaAllocation.RetainsMetadata before after := by
  induction writes with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons read rest ih => simpa [alloc.vec.Vec.set, ArenaAllocation.RetainsMetadata] using ih

private theorem update_read (thread : Thread) (child parent id : Std.U32) (old node : Node)
    (selected : thread.nodes.val[child.val]? = some old)
    (read : thread.nodes.val[id.val]? = some node) :
    (thread.nodes.set (UScalar.cast .Usize child) { old with parent }).val[id.val]? =
      some { node with parent := if id = child then parent else node.parent } := by
  by_cases same : id = child
  · subst id
    have equal : old = node := Option.some.inj (selected.symm.trans read)
    subst old
    have within := (List.getElem?_eq_some_iff.mp read).choose
    simp [alloc.vec.Vec.set, within]
  · have distinct : child.val ≠ id.val := by
      intro equal
      exact same (UScalar.eq_of_val_eq equal.symm)
    simpa [alloc.vec.Vec.set, List.getElem?_set_ne distinct, same] using read

/-- Exactly the selected parent fields change; kinds, counters, and all other parents remain exact. -/
theorem ParentWrites.read {before after : Thread} {parent : Std.U32} {children : List Std.U32}
    (writes : ParentWrites before after parent children) (id : Std.U32) (node : Node)
    (read : before.nodes.val[id.val]? = some node) :
    after.nodes.val[id.val]? = some { node with parent := if id ∈ children then parent else node.parent } := by
  induction writes generalizing node with
  | nil => simpa using read
  | @cons before after parent child children old selected rest ih =>
      have next := update_read before child parent id old node selected read
      have later := ih _ next
      by_cases same : id = child <;> by_cases present : id ∈ children <;>
        simpa [List.mem_cons, same, present] using later

theorem ParentWrites.preserves {before after : Thread} {parent : Std.U32} {children : List Std.U32}
    (writes : ParentWrites before after parent children) (tree : SlotTraversal.Tree)
    (represented : SlotTraversal.Represents before tree) : SlotTraversal.Represents after tree := by
  apply ArenaAllocation.preserves_interpretation before after _ tree represented
  intro id node read
  exact ⟨_, writes.read id node read, rfl⟩

private theorem loop_spec (count : Nat) :
    ∀ (iter : core.slice.iter.Iter Std.U32) (thread : Thread) (parent : Std.U32),
      (iter.slice.val.drop iter.i).length = count →
      (∀ id ∈ iter.slice.val.drop iter.i, id.val < thread.nodes.val.length) →
      metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0_loop0 iter thread parent
        ⦃ after => ParentWrites thread after parent (iter.slice.val.drop iter.i) ⦄ := by
  induction count using Nat.strong_induction_on with
  | h count ih =>
      intro iter thread parent measured bounds
      by_cases more : iter.i < iter.slice.val.length
      · let child := iter.slice.val[iter.i]
        have suffix := List.drop_eq_getElem_cons more
        have within : child.val < thread.nodes.val.length := bounds child (by rw [suffix]; exact List.mem_cons_self)
        let node := thread.nodes.val[child.val]
        have read : thread.nodes.val[child.val]? = some node := by simp [node, within]
        let next := { iter with i := iter.i + 1 }
        let changed : Thread := { thread with
          nodes := thread.nodes.set (UScalar.cast .Usize child) { node with parent } }
        have smaller : (next.slice.val.drop next.i).length < count := by
          simp only [next, List.length_drop] at measured ⊢
          omega
        have valid : ∀ id ∈ next.slice.val.drop next.i, id.val < changed.nodes.val.length := by
          intro id present
          have bound := bounds id (by rw [suffix]; exact List.mem_cons_of_mem child present)
          simpa [changed, alloc.vec.Vec.set] using bound
        obtain ⟨after, completed, writes⟩ := WP.spec_imp_exists
          (ih _ smaller next changed parent rfl valid)
        have indexed : alloc.vec.Vec.index_mut_usize thread.nodes (UScalar.cast .Usize child) =
            ok (node, thread.nodes.set (UScalar.cast .Usize child)) := by
          simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, within, node]
        have advanced : core.slice.iter.IteratorSliceIter.next iter = ok (some child, next) := by
          simp only [core.slice.iter.IteratorSliceIter.next, show iter.i < iter.slice.len by simpa using more,
            ↓reduceDIte, next, Result.ok.injEq, Prod.mk.injEq, Option.some.injEq, and_true]
          exact Slice.getElem_Nat_eq iter.slice iter.i more
        have body : metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0_loop0.body
            parent iter thread = ok (.cont (next, changed)) := by
          unfold metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0_loop0.body
          simp only [advanced, bind_tc_ok]
          dsimp! only
          simp only [lift, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index, indexed]
          rfl
        unfold metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0_loop0
        rw [loop]
        dsimp! only
        rw [body]
        change metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0_loop0 next changed parent ⦃ _ ⦄
        rw [completed]
        rw [suffix]
        exact ParentWrites.cons read writes
      · have ended : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_of_le (by omega)
        unfold metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0_loop0
        rw [loop]
        simpa [metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0_loop0.body,
          core.slice.iter.IteratorSliceIter.next, Slice.len, more, ended] using ParentWrites.nil thread parent

/-- Parent assignment follows the complete borrowed suffix and needs only in-bounds child IDs. -/
theorem parent_pass_spec (iter : core.slice.iter.Iter Std.U32) (thread : Thread) (parent : Std.U32)
    (bounds : ∀ id ∈ iter.slice.val.drop iter.i, id.val < thread.nodes.val.length) :
    metis.rhapsody.thread.arena.OrderThread.build_from_fragments_loop1_loop0_loop0 iter thread parent
      ⦃ after => ParentWrites thread after parent (iter.slice.val.drop iter.i) ⦄ :=
  loop_spec _ iter thread parent rfl bounds

end EpochBasis.ArenaParents

/-- info: 'EpochBasis.ArenaParents.ParentWrites.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaParents.ParentWrites.frame

/-- info: 'EpochBasis.ArenaParents.ParentWrites.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaParents.ParentWrites.read
/-- info: 'EpochBasis.ArenaParents.ParentWrites.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaParents.ParentWrites.preserves

/-- info: 'EpochBasis.ArenaParents.parent_pass_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.ArenaParents.parent_pass_spec

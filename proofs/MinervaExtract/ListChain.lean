/- Constructive transport for adjacency invariants. -/
import Aeneas

namespace MinervaExtract.ListChain

/-- Mapping a relation-preserving function preserves adjacent pairs. -/
theorem map {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (preserves : ∀ a b, R a b → S (f a) (f b))
    {xs : List α} (chain : xs.IsChain R) :
    (xs.map f).IsChain S := by
  induction xs with
  | nil => exact .nil
  | cons a rest ih =>
      cases rest with
      | nil => exact .singleton _
      | cons b tail =>
          rcases List.isChain_cons_cons.mp chain with ⟨head, restChain⟩
          exact List.IsChain.cons_cons (preserves a b head) (ih restChain)

/-- Dependent mapping preserves adjacent pairs when every witness does. -/
theorem pmap {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {P : α → Prop} {f : (a : α) → P a → β}
    (preserves : ∀ a b (ha : P a) (hb : P b),
      R a b → S (f a ha) (f b hb))
    {xs : List α} (chain : xs.IsChain R) (holds : ∀ a ∈ xs, P a) :
    (xs.pmap f holds).IsChain S := by
  induction xs with
  | nil => exact .nil
  | cons a rest ih =>
      cases rest with
      | nil => exact .singleton _
      | cons b tail =>
          rcases List.isChain_cons_cons.mp chain with ⟨head, restChain⟩
          apply List.IsChain.cons_cons
          · exact preserves a b (holds a (by simp)) (holds b (by simp)) head
          · exact ih restChain (fun member membership =>
              holds member (List.mem_cons_of_mem a membership))

/-- A transitive adjacency invariant relates every ordered pair. -/
theorem pairwise {α : Type} {R : α → α → Prop} [Trans R R R]
    {xs : List α} (chain : xs.IsChain R) : xs.Pairwise R := by
  induction xs with
  | nil => exact .nil
  | cons a rest ih =>
      cases rest with
      | nil => exact List.Pairwise.cons (by simp) .nil
      | cons b tail =>
          rcases List.isChain_cons_cons.mp chain with ⟨head, restChain⟩
          have restPairwise := ih restChain
          apply List.Pairwise.cons
          · intro member membership
            rcases List.mem_cons.mp membership with rfl | inTail
            · exact head
            · exact Trans.trans head
                (List.rel_of_pairwise_cons restPairwise inTail)
          · exact restPairwise

/-- A pairwise invariant supplies every adjacent pair. -/
theorem ofPairwise {α : Type} {R : α → α → Prop}
    {xs : List α} (pairwise : xs.Pairwise R) : xs.IsChain R := by
  induction xs with
  | nil => exact .nil
  | cons a rest ih =>
      cases rest with
      | nil => exact .singleton _
      | cons b tail =>
          rcases List.pairwise_cons.mp pairwise with ⟨head, restPairwise⟩
          exact List.IsChain.cons_cons (head b (by simp)) (ih restPairwise)

/-- Adjacency over mapped values reflects to the source list. -/
theorem ofMap {α β : Type} {R : β → β → Prop}
    (f : α → β) {xs : List α} (chain : (xs.map f).IsChain R) :
    xs.IsChain (fun a b => R (f a) (f b)) := by
  induction xs with
  | nil => exact .nil
  | cons a rest ih =>
      cases rest with
      | nil => exact .singleton _
      | cons b tail =>
          rcases List.isChain_cons_cons.mp chain with ⟨head, restChain⟩
          exact List.IsChain.cons_cons head (ih restChain)

/-- Removing the head preserves adjacency. -/
theorem tail {α : Type} {R : α → α → Prop} {xs : List α}
    (chain : xs.IsChain R) : xs.tail.IsChain R := by
  cases xs with
  | nil => exact .nil
  | cons head rest =>
      cases rest with
      | nil => exact .nil
      | cons next tail => exact (List.isChain_cons_cons.mp chain).2

/-- A transitive adjacency invariant relates the head to every tail member. -/
theorem relCons {α : Type} {R : α → α → Prop} [Trans R R R]
    {head : α} {tail : List α} (chain : (head :: tail).IsChain R)
    {member : α} (membership : member ∈ tail) : R head member := by
  induction tail generalizing head with
  | nil => contradiction
  | cons next rest ih =>
      rcases List.isChain_cons_cons.mp chain with ⟨headNext, restChain⟩
      rcases List.mem_cons.mp membership with rfl | inRest
      · exact headNext
      · exact Trans.trans headNext (ih restChain inRest)

end MinervaExtract.ListChain

/-! These helpers avoid the stronger footprint of the generic library route. -/

/-- info: 'MinervaExtract.ListChain.map' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.ListChain.map

/-- info: 'MinervaExtract.ListChain.pmap' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.ListChain.pmap

/-- info: 'MinervaExtract.ListChain.pairwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.ListChain.pairwise

/-- info: 'MinervaExtract.ListChain.ofPairwise' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.ListChain.ofPairwise

/-- info: 'MinervaExtract.ListChain.ofMap' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.ListChain.ofMap

/-- info: 'MinervaExtract.ListChain.tail' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.ListChain.tail

/-- info: 'MinervaExtract.ListChain.relCons' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.ListChain.relCons

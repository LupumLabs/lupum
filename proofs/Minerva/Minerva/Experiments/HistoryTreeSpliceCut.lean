import Minerva.Experiments.HistoryTreeSplice

/-!
Composition of two represented consistency cuts. The shared-tree merge supplies
atoms before the shared cut. The later trace supplies opaque suffix atoms. The
exact prefix frontiers allow all four endpoint traces to be evaluated over this
one atom family while preserving their interval names and digest values.
-/

namespace Minerva.Experiments.HistoryTreeSplice

universe u

variable {α : Type u} {node : α → α → α}
variable {a b c : ℕ} {early middle middleRight late : α}

/-- Use the merged shared-tree atoms followed by the later trace's suffix atoms. -/
def spliceAtoms (shared : PartialTree node 0 b middle) (later : PartialTree node 0 c late) :
    Seeds α :=
  fun i j value => shared.Frontier i j value ∨ (b ≤ i ∧ later.Frontier i j value)

private theorem frontier_bounds {lo hi i j : ℕ} {root value : α}
    {tree : PartialTree node lo hi root} (atom : tree.Frontier i j value) :
    lo ≤ i ∧ i < j ∧ j ≤ hi := by
  obtain ⟨_, inside⟩ := atom
  exact inside.bounds

/-- Every prefix atom ends by the cut and every suffix atom starts at or after it. -/
theorem spliceAtoms_disjoint (shared : PartialTree node 0 b middle)
    (later : PartialTree node 0 c late) : DisjointAtoms (spliceAtoms shared later) := by
  intro i j k l x y first second overlapsLeft overlapsRight
  rcases first with prefixAtom | ⟨suffixStart, suffix⟩
  · rcases second with otherPrefix | ⟨otherStart, _⟩
    · exact shared.frontier_disjoint _ _ _ _ _ _ prefixAtom otherPrefix overlapsLeft overlapsRight
    · have prefixEnd := (frontier_bounds prefixAtom).2.2
      omega
  · rcases second with otherPrefix | ⟨_, otherSuffix⟩
    · have otherEnd := (frontier_bounds otherPrefix).2.2
      omega
    · exact later.frontier_disjoint _ _ _ _ _ _ suffix otherSuffix overlapsLeft overlapsRight

/-- A disjoint atom family supporting every represented interval in the four
old and new endpoint evaluations, with their original digests. -/
structure CutSupport (atoms : Seeds α)
    (before : PartialTree node 0 a early) (firstShared : PartialTree node 0 b middle)
    (secondShared : PartialTree node 0 b middleRight)
    (after : PartialTree node 0 c late) : Prop where
  disjoint : DisjointAtoms atoms
  firstBefore : ∀ ⦃i j value⦄, before.Represents i j value → Derives node atoms i j value
  firstAfter : ∀ ⦃i j value⦄, firstShared.Represents i j value → Derives node atoms i j value
  secondBefore : ∀ ⦃i j value⦄, secondShared.Represents i j value → Derives node atoms i j value
  secondAfter : ∀ ⦃i j value⦄, after.Represents i j value → Derives node atoms i j value

/-- The verified cut frontiers let the shared merge supply all prefix atoms,
while every opaque suffix atom stays available at its original interval. -/
theorem cutSupport {firstBefore : PartialTree node 0 a early}
    {firstAfter : PartialTree node 0 b middle} {secondBefore : PartialTree node 0 b middleRight}
    {secondAfter : PartialTree node 0 c late}
    (merge : PartialTree.CommonRefinement firstAfter secondBefore)
    (firstFrontier : ∀ i j value,
      firstBefore.Frontier i j value ↔ firstAfter.Frontier i j value ∧ j ≤ a)
    (secondFrontier : ∀ i j value,
      secondBefore.Frontier i j value ↔ secondAfter.Frontier i j value ∧ j ≤ b)
    (secondNoStraddling : ∀ i j value, secondAfter.Frontier i j value → j ≤ b ∨ b ≤ i) :
    CutSupport (spliceAtoms merge.tree secondAfter) firstBefore firstAfter secondBefore secondAfter := by
  let atoms := spliceAtoms merge.tree secondAfter
  have fromMerge : ∀ ⦃i j value⦄, merge.tree.Represents i j value → Derives node atoms i j value := by
    intro i j value represented
    exact represented.derives_from_frontier.substitute fun _ _ _ atom =>
      .seed (frontier_bounds atom).2.1 (Or.inl atom)
  have firstShared : ∀ ⦃i j value⦄, firstAfter.Represents i j value → Derives node atoms i j value := by
    intro i j value represented
    exact fromMerge (merge.first.represents represented)
  have secondShared : ∀ ⦃i j value⦄, secondBefore.Represents i j value → Derives node atoms i j value := by
    intro i j value represented
    exact fromMerge (merge.second.represents represented)
  refine ⟨spliceAtoms_disjoint _ _, ?_, @firstShared, @secondShared, ?_⟩
  · intro i j value represented
    exact represented.derives_from_frontier.substitute fun lo hi digest atom =>
      firstShared ((firstFrontier lo hi digest).mp atom).1.represents
  · intro i j value represented
    refine represented.derives_from_frontier.substitute ?_
    intro lo hi digest atom
    rcases secondNoStraddling lo hi digest atom with beforeCut | afterCut
    · exact secondShared ((secondFrontier lo hi digest).mpr ⟨atom, beforeCut⟩).represents
    · exact .seed (frontier_bounds atom).2.1 (Or.inr ⟨afterCut, atom⟩)

end Minerva.Experiments.HistoryTreeSplice

/-- info: 'Minerva.Experiments.HistoryTreeSplice.spliceAtoms_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.spliceAtoms_disjoint

/-- info: 'Minerva.Experiments.HistoryTreeSplice.cutSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.cutSupport

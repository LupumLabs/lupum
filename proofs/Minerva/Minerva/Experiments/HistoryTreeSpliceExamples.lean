import Minerva.Experiments.HistoryTreeSpliceHistory
import Minerva.Experiments.HistoryTreeSpliceShapeExamples

/-!
Arbitrary-constructor controls. Both Boolean pairs pass adjacent
verification and disagree at a represented interval. The direct verdict differs.
The free-term transcripts are coherent with an opaque size-two atom in the suffix.
-/

namespace Minerva.Experiments.HistoryTreeSplice.Examples

open MinervaOrder.HistoryTree (head head_split splitCount subproofShape runWalk trailingOnes trailingOnes_even
  trailingOnes_pred_pow verify)

private def boolNode (left right : Bool) : Bool := left && !right

private def boolFirst : PartialTree boolNode 0 3 false :=
  .branch (by decide) false
    (.branch (by decide) false (.opaque (by decide) false) (.opaque (by decide) false) rfl)
    (.opaque (by decide) true) rfl

private def boolSecond : PartialTree boolNode 0 3 false :=
  .branch (by decide) false (.opaque (by decide) true) (.opaque (by decide) true) rfl

private abbrev boolSeeds : Seeds Bool :=
  AdjacentTranscriptSeeds 1 3 4 false false false [false, true] [true, false, true]

/-- Both adjacent inputs pass the ordinary verifier at the same middle head. -/
theorem boolean_adjacent_accepts :
    verify boolNode 1 3 false false [false, true] ∧
      verify boolNode 3 4 false false [true, false, true] := by
  constructor
  · rw [verify, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    exact ⟨false, false, 0, by
      rw [show trailingOnes (1 - 1) = 0 from trailingOnes_even (by decide)]
      decide, rfl, rfl⟩
  · rw [verify, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    exact ⟨false, false, 0, by
      rw [show trailingOnes (3 - 1) = 0 from trailingOnes_even (by decide)]
      decide, rfl, rfl⟩

private def boolCollision : Option ((ℕ × ℕ) × (Bool × Bool) × (Bool × Bool)) :=
  match PartialTree.checkShared boolFirst boolSecond with
  | .inl observed => some ((observed.lo, observed.hi), observed.first, observed.second)
  | .inr _ => none

/-- At `[0,3)` the traces represent the ordered pairs `(false,true)` and
`(true,true)`, with the conflict at their common left child `[0,2)`. -/
theorem boolean_checker_reports_collision :
    boolCollision = some ((0, 3), (false, true), (true, true)) := by
  decide

/-- The seed closure is inconsistent, including all supplied words and the heads. -/
theorem boolean_joint_closure_inconsistent : ¬ ClosureConsistent boolNode boolSeeds := by
  intro consistent
  have computed : Derives boolNode boolSeeds 0 2 false :=
    .join (x := false) (y := false) (by decide) (.seed (by decide) .earlierHead)
      (.seed (by decide) (.wire (.inl (by rw [WireSeeds, layouts_134.1]; decide +kernel))))
  have supplied : Derives boolNode boolSeeds 0 2 true :=
    .seed (by decide) (.wire (.inr (by rw [WireSeeds, layouts_134.2.1]; decide +kernel)))
  cases consistent 0 2 false true computed supplied

/-- The actual wire traces expose the conflict under their common shared root. -/
theorem boolean_verified_traces_reject :
    (PartialTree.check
      (trace_of_verified (by decide) (by decide) boolean_adjacent_accepts.1).val.newTree
      (trace_of_verified (by decide) (by decide) boolean_adjacent_accepts.2).val.oldTree).isRight = false := by
  apply Bool.eq_false_iff.mpr
  intro checked
  exact boolean_joint_closure_inconsistent
    ((check_iff_transcript_consistent (by decide) (by decide) (by decide)
      boolean_adjacent_accepts.1 boolean_adjacent_accepts.2).mp checked)

/-- The direct vector still has forward provenance in the exact direct order,
and the ordinary verifier accepts it. -/
theorem boolean_direct_accepts_with_provenance :
    verify boolNode 1 4 false false [false, true] ∧
      List.Forall₂ (fun interval digest => Derives boolNode boolSeeds interval.1 interval.2 digest)
        (subproofShape 0 4 1 true) [false, true] := by
  constructor
  · rw [verify, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    exact ⟨false, false, 0, by
      rw [show trailingOnes (1 - 1) = 0 from trailingOnes_even (by decide)]
      decide, rfl, rfl⟩
  · rw [layouts_134.2.2.1]
    exact .cons (.seed (by decide) (.wire (.inl (by rw [WireSeeds, layouts_134.1]; decide +kernel))))
      (.cons (.join (x := true) (y := false) (by decide)
        (.seed (by decide) (.wire (.inr (by rw [WireSeeds, layouts_134.2.1]; decide +kernel))))
        (.seed (by decide) (.wire (.inr (by rw [WireSeeds, layouts_134.2.1]; decide +kernel))))) .nil)

private theorem boolean_zero_left_walk (words : List Bool) :
    ∀ (width : ℕ) {old later : Bool} {first last : ℕ},
      runWalk boolNode (false, false) 0 width words = some (old, later, first, last) →
        later = false := by
  induction words with
  | nil =>
    intro width old later first last completes
    cases completes
    rfl
  | cons sibling rest ih =>
    intro width old later first last completes
    by_cases empty : width = 0
    · simp [runWalk, empty] at completes
    · have keepOld : ¬ ((0 : ℕ) % 2 = 1 ∨ 0 = width) := by simp [Ne.symm empty]
      simp only [runWalk, if_neg empty, if_neg keepOld, Nat.zero_div] at completes
      exact ih _ completes

/-- The explicit repeated name agrees and both adjacent vectors pass, while
no vector of Boolean words can pass the direct verifier for these heads. -/
theorem boolean_obstruction :
    verify boolNode 1 3 false false [false, true] ∧
      verify boolNode 3 4 false true [true, true, true] ∧
      (∀ (interval : ℕ × ℕ) (x y : Bool),
        (interval, x) ∈ (subproofShape 0 3 1 true).zip [false, true] →
        (interval, y) ∈ (subproofShape 0 4 3 true).zip [true, true, true] → x = y) ∧
      ∀ words : List Bool, ¬ verify boolNode 1 4 false true words := by
  refine ⟨boolean_adjacent_accepts.1, ?_, ?_, ?_⟩
  · rw [verify, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    exact ⟨false, true, 0, by
      rw [show trailingOnes (3 - 1) = 0 from trailingOnes_even (by decide)]
      decide, rfl, rfl⟩
  · rw [layouts_134.1, layouts_134.2.1]
    intro interval x y first second
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at first second
    rcases first with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases second with ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ <;>
      first | rfl | cases name
  · intro words accepted
    unfold verify at accepted
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)] at accepted
    obtain ⟨old, later, final, walked, _, authentic⟩ := accepted
    rw [show trailingOnes (1 - 1) = 0 from trailingOnes_even (by decide)] at walked
    change runWalk boolNode (false, false) 0 3 words = some (old, later, final, 0) at walked
    exact Bool.false_ne_true ((boolean_zero_left_walk words 3 walked).symm.trans authentic)

/-- An ideal ordered constructor over terms with irreducible atoms. -/
inductive Term where
  | atom (label : ℕ)
  | node (left right : Term)
  deriving DecidableEq

private def d₀ : Term := .atom 0
private def d₁ : Term := .atom 1
private def hidden : Term := .atom 2
private def termMiddle : Term := .node d₀ d₁
private def termLater : Term := .node termMiddle hidden

private def termFirst : PartialTree Term.node 0 2 termMiddle :=
  .branch (by decide) termMiddle (.opaque (by decide) d₀) (.opaque (by decide) d₁) rfl

private def termSecond : PartialTree Term.node 0 2 termMiddle :=
  .opaque (by decide) termMiddle

private def termLaterTrace : PartialTree Term.node 0 4 termLater :=
  .branch (by decide) termLater termFirst (.opaque (by decide) hidden) rfl

private def termSeeds : Seeds Term := fun lo hi digest =>
  (lo, hi, digest) ∈ [(0, 1, d₀), (1, 2, d₁), (0, 2, termMiddle), (2, 4, hidden), (0, 4, termLater)]

private theorem term_node_injective :
    Function.Injective (fun children : Term × Term => Term.node children.1 children.2) := by
  rintro ⟨a, b⟩ ⟨x, y⟩ same
  obtain ⟨left, right⟩ := Term.node.inj same
  exact Prod.ext left right

/-- Adjacent acceptance and the successful shared-tree check permit an accepting
direct vector with the same opaque suffix commitment. -/
theorem term_accepts_and_agrees :
    verify Term.node 1 2 d₀ termMiddle [d₁] ∧
      verify Term.node 2 4 termMiddle termLater [hidden] ∧
      (PartialTree.checkShared termFirst termSecond).isRight = true ∧
      verify Term.node 1 4 d₀ termLater [d₁, hidden] := by
  refine ⟨?_, ?_, PartialTree.checkShared_success_of_injective _ _ term_node_injective, ?_⟩
  · rw [verify, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    exact ⟨d₀, termMiddle, 0, by
      rw [show trailingOnes (1 - 1) = 0 from trailingOnes_even (by decide)]
      decide, rfl, rfl⟩
  · rw [verify, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    exact ⟨termMiddle, termLater, 0, by
      rw [show trailingOnes (2 - 1) = 1 from trailingOnes_pred_pow 1]
      decide, rfl, rfl⟩
  · rw [verify, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    exact ⟨d₀, termLater, 0, by
      rw [show trailingOnes (1 - 1) = 0 from trailingOnes_even (by decide)]
      decide, rfl, rfl⟩

/-- At (1,5,8) the certified splice derives the missing word for `[4,8)`
using the opaque commitment at `[6,8)` as an atom. -/
theorem term_opaque_wire_splice (words : List Term) :
    let firstWire := [d₁, hidden, d₀]
    let secondWire := [d₀, d₁, hidden, termLater]
    let later := Term.node termLater termLater
    (DerivedVector Term.node (AdjacentWireSeeds 1 5 8 firstWire secondWire)
        (subproofShape 0 8 1 true) words ∧ verify Term.node 1 8 d₀ later words) ↔
      words = [d₁, hidden, termLater] := by
  intro firstWire secondWire later
  let middle := Term.node termLater d₀
  have firstAccepted : verify Term.node 1 5 d₀ middle firstWire := by
    rw [verify, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    exact ⟨d₀, middle, 0, by
      rw [show trailingOnes (1 - 1) = 0 from trailingOnes_even (by decide)]
      decide, rfl, rfl⟩
  have secondAccepted : verify Term.node 5 8 middle later secondWire := by
    rw [verify, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    exact ⟨middle, later, 0, by
      rw [show trailingOnes (5 - 1) = 0 from trailingOnes_even (by decide)]
      decide, rfl, rfl⟩
  let first := trace_of_verified (by decide) (by decide) firstAccepted
  let second := trace_of_verified (by decide) (by decide) secondAccepted
  have shared : first.val.newRoot = second.val.oldRoot :=
    first.property.2.trans second.property.1.symm
  have compatible : (PartialTree.check first.val.newTree second.val.oldTree).isRight = true := by
    cases PartialTree.check first.val.newTree second.val.oldTree with
    | inl failure =>
      cases failure with
      | root different => exact (different shared).elim
      | below collision => exact (collision.distinct (term_node_injective collision.sameParent)).elim
    | inr _ => rfl
  obtain ⟨output, _, unique⟩ := verified_splice_of_check
    (by decide) (by decide) (by decide) firstAccepted secondAccepted compatible
  have firstShape : subproofShape 0 5 1 true = [(1, 2), (2, 4), (4, 5)] := by decide +kernel
  have secondShape : subproofShape 0 8 5 true = [(4, 5), (5, 6), (6, 8), (0, 4)] := by decide +kernel
  have directShape : subproofShape 0 8 1 true = [(1, 2), (2, 4), (4, 8)] := by decide +kernel
  have suffix : Derives Term.node (AdjacentWireSeeds 1 5 8 firstWire secondWire) 4 8 termLater := by
    exact .join (x := termMiddle) (y := hidden) (by decide)
      (.join (x := d₀) (y := d₁) (by decide)
        (.seed (by decide) (.inr (by rw [WireSeeds, secondShape]; decide +kernel)))
        (.seed (by decide) (.inr (by rw [WireSeeds, secondShape]; decide +kernel))))
      (.seed (by decide) (.inr (by rw [WireSeeds, secondShape]; decide +kernel)))
  have derived : DerivedVector Term.node (AdjacentWireSeeds 1 5 8 firstWire secondWire)
      (subproofShape 0 8 1 true) [d₁, hidden, termLater] := by
    rw [directShape]
    exact .cons (.seed (by decide) (.inl (by simp [WireSeeds, firstShape, firstWire])))
      (.cons (.seed (by decide) (.inl (by simp [WireSeeds, firstShape, firstWire])))
        (.cons suffix .nil))
  have directAccepted : verify Term.node 1 8 d₀ later [d₁, hidden, termLater] := by
    rw [verify, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    exact ⟨d₀, later, 0, by
      rw [show trailingOnes (1 - 1) = 0 from trailingOnes_even (by decide)]
      decide, rfl, rfl⟩
  have expected := And.intro derived directAccepted
  exact ⟨fun accepted => (unique words accepted).trans (unique _ expected).symm,
    fun same => same.symm ▸ expected⟩

/-- The two adjacent proof words and all three heads have consistent joint closure. -/
theorem term_transcript_closure_consistent : ClosureConsistent Term.node termSeeds := by
  refine closure_consistent_of_atom_support termLaterTrace.frontier_disjoint ?_
  intro lo hi digest available
  apply PartialTree.Represents.derives_from_frontier (tree := termLaterTrace)
  simp only [termSeeds, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at available
  rcases available with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨_, .left (.left .here)⟩
  · exact ⟨_, .left (.right .here)⟩
  · exact ⟨_, .left .here⟩
  · exact ⟨_, .right .here⟩
  · exact .root _

/-- There is no pair of leaves opening the opaque size-two suffix. In fact even
the later head alone has no length-four history in this free-term model. -/
theorem term_later_head_has_no_history :
    ¬ ∃ history : List Term, history.length = 4 ∧ head d₀ Term.node history = termLater := by
  rintro ⟨history, length, roots⟩
  have suffixLength : (history.drop 2).length = 2 := by simp [length]
  have outerWide : 2 ≤ history.length := by omega
  have innerWide : 2 ≤ (history.drop 2).length := by omega
  have outerSplit : splitCount history.length = 2 := by rw [length]; decide
  have innerSplit : splitCount (history.drop 2).length = 1 := by rw [suffixLength]; decide
  rw [head_split d₀ Term.node outerWide, outerSplit] at roots
  have suffixRoot := (Term.node.inj roots).2
  rw [head_split d₀ Term.node innerWide, innerSplit] at suffixRoot
  cases suffixRoot

end Minerva.Experiments.HistoryTreeSplice.Examples

/-- info: 'Minerva.Experiments.HistoryTreeSplice.Examples.boolean_adjacent_accepts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.boolean_adjacent_accepts

/-- info: 'Minerva.Experiments.HistoryTreeSplice.Examples.boolean_checker_reports_collision' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.boolean_checker_reports_collision

/--
info: 'Minerva.Experiments.HistoryTreeSplice.Examples.boolean_joint_closure_inconsistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.boolean_joint_closure_inconsistent

/--
info: 'Minerva.Experiments.HistoryTreeSplice.Examples.boolean_verified_traces_reject' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.boolean_verified_traces_reject

/--
info: 'Minerva.Experiments.HistoryTreeSplice.Examples.boolean_direct_accepts_with_provenance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.boolean_direct_accepts_with_provenance

/--
info: 'Minerva.Experiments.HistoryTreeSplice.Examples.term_accepts_and_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.term_accepts_and_agrees

/--
info: 'Minerva.Experiments.HistoryTreeSplice.Examples.term_opaque_wire_splice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.term_opaque_wire_splice

/--
info: 'Minerva.Experiments.HistoryTreeSplice.Examples.term_transcript_closure_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.term_transcript_closure_consistent

/--
info: 'Minerva.Experiments.HistoryTreeSplice.Examples.term_later_head_has_no_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.term_later_head_has_no_history

/--
info: 'Minerva.Experiments.HistoryTreeSplice.Examples.boolean_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Examples.boolean_obstruction

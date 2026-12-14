import Minerva.Experiments.HistoryTreeSpliceCut
import Minerva.Experiments.HistoryTreeSpliceTrace
import MinervaOrder.HistoryTreeCompleteness

/-!
# Direct consistency words from named evidence

The sparse comparison of two accepted verifier traces decides consistency of
the two wire vectors and all three heads under canonical joins. Shape coverage
supplies the ordered direct words from the wire vectors alone. Their verifier
recomputes both original outer heads. A common history also identifies the
words with its generated proof.
-/

namespace Minerva.Experiments.HistoryTreeSplice

open MinervaOrder.HistoryTree

universe u

variable {α : Type u} {node : α → α → α} {seeds : Seeds α}

abbrev DerivedVector (node : α → α → α) (seeds : Seeds α)
    (shape : List (Nat × Nat)) (words : List α) : Prop :=
  List.Forall₂ (fun interval value => Derives node seeds interval.1 interval.2 value) shape words

private theorem derived_at {shape : List (Nat × Nat)} {words : List α}
    (evidence : DerivedVector node seeds shape words) {interval : Nat × Nat} (member : interval ∈ shape) :
    ∃ value, Derives node seeds interval.1 interval.2 value := by
  induction evidence with
  | nil => simp at member
  | @cons first value _ _ derivation _ ih =>
    rcases List.mem_cons.mp member with same | later
    · subst interval
      exact ⟨value, derivation⟩
    · exact ih later

theorem standard_output_exists {a b c : Nat} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {first second : List α}
    (left : DerivedVector node seeds (subproofShape 0 b a true) first)
    (right : DerivedVector node seeds (subproofShape 0 c b true) second) :
    ∃ words, DerivedVector node seeds (subproofShape 0 c a true) words := by
  have join : CanonicalJoinClosed (fun lo hi => ∃ value, Derives node seeds lo hi value) := by
    rintro lo hi wide ⟨x, leftRoot⟩ ⟨y, rightRoot⟩
    exact ⟨node x y, .join wide leftRoot rightRoot⟩
  exact exists_output_derivations _ fun interval member =>
    direct_shape_coverage ha hab hbc join (fun _ loc => derived_at left loc) (fun _ loc => derived_at right loc)
      member

theorem derived_vector_unique (consistent : ClosureConsistent node seeds) {shape : List (Nat × Nat)}
    {first second : List α} (left : DerivedVector node seeds shape first)
    (right : DerivedVector node seeds shape second) : first = second := by
  induction left generalizing second with
  | nil => cases right; rfl
  | @cons interval x _ _ root _ ih =>
    cases right with
    | cons other rest => exact congrArg₂ List.cons (consistent interval.1 interval.2 _ _ root other) (ih rest)

/-- The digest words supplied on one strict leg, named by their actual wire positions. -/
def WireSeeds (m n : Nat) (proof : List α) : Seeds α :=
  fun lo hi digest => ((lo, hi), digest) ∈ (subproofShape 0 n m true).zip proof

/-- Forward evidence for a splice starts with exactly the two proof vectors. -/
def AdjacentWireSeeds (a b c : Nat) (first second : List α) : Seeds α :=
  fun lo hi digest => WireSeeds a b first lo hi digest ∨ WireSeeds b c second lo hi digest

/-- All evidence in the joint closure. Each authenticated head occupies its
own prefix interval, alongside the two interval-labelled proof vectors. -/
inductive AdjacentTranscriptSeeds (a b c : Nat) (earlier middle later : α) (first second : List α) :
    Nat → Nat → α → Prop
  | wire {i j : Nat} {digest : α} (word : AdjacentWireSeeds a b c first second i j digest) :
      AdjacentTranscriptSeeds a b c earlier middle later first second i j digest
  | earlierHead : AdjacentTranscriptSeeds a b c earlier middle later first second 0 a earlier
  | middleHead : AdjacentTranscriptSeeds a b c earlier middle later first second 0 b middle
  | laterHead : AdjacentTranscriptSeeds a b c earlier middle later first second 0 c later

private theorem wire_nonempty {m n i j : Nat} {digest : α} {proof : List α}
    (positive : 0 < m) (strict : m < n) (word : WireSeeds m n proof i j digest) : i < j :=
  (shape_word_bounds positive strict.le (List.of_mem_zip word).1).2.1

private theorem wire_derivations {m n : Nat} {earlier later : α} {proof : List α}
    (positive : 0 < m) (strict : m < n) (accepted : verify node m n earlier later proof)
    (available : ∀ i j x, WireSeeds m n proof i j x → seeds i j x) :
    DerivedVector node seeds (subproofShape 0 n m true) proof := by
  apply List.forall₂_iff_zip.mpr
  refine ⟨(shapeLen_eq_consistencyLength positive strict).trans (verify_length node positive strict accepted).symm, ?_⟩
  intro interval digest named
  exact .seed (wire_nonempty positive strict named) (available interval.1 interval.2 digest named)

/-- The two accepted traces agree at every shared represented interval exactly
when all canonical forward derivations from the two vectors and three heads
agree. The closure may include intervals absent from either input trace. -/
theorem check_iff_transcript_consistent [DecidableEq α] {a b c : Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {earlier middle later : α} {first second : List α}
    (firstAccepted : verify node a b earlier middle first)
    (secondAccepted : verify node b c middle later second) :
    (PartialTree.check (trace_of_verified ha hab firstAccepted).val.newTree
      (trace_of_verified (by omega : 0 < b) hbc secondAccepted).val.oldTree).isRight = true ↔
    ClosureConsistent node (AdjacentTranscriptSeeds a b c earlier middle later first second) := by
  have hb := ha.trans hab
  let left := trace_of_verified ha hab firstAccepted
  let right := trace_of_verified hb hbc secondAccepted
  let inputs := AdjacentTranscriptSeeds a b c earlier middle later first second
  change (PartialTree.check left.val.newTree right.val.oldTree).isRight = true ↔ ClosureConsistent node inputs
  constructor
  · intro compatible
    cases checked : PartialTree.check left.val.newTree right.val.oldTree with
    | inl conflict => simp [checked] at compatible
    | inr merge =>
      have support := cutSupport merge left.val.oldFrontier_iff right.val.oldFrontier_iff right.val.frontier_side
      apply closure_consistent_of_atom_support support.disjoint
      intro i j x seed
      cases seed with
      | wire word =>
        rcases word with firstWord | secondWord
        · exact support.firstAfter (List.forall₂_zip (left.val.wireFrontier ha hab) firstWord).represents
        · exact support.secondAfter (List.forall₂_zip (right.val.wireFrontier hb hbc) secondWord).represents
      | earlierHead =>
        exact (congrArg (Derives node _ 0 a) left.property.1).mp (support.firstBefore (.root left.val.oldTree))
      | middleHead =>
        exact (congrArg (Derives node _ 0 b) left.property.2).mp (support.firstAfter (.root left.val.newTree))
      | laterHead =>
        exact (congrArg (Derives node _ 0 c) right.property.2).mp (support.secondAfter (.root right.val.newTree))
  · intro consistent
    apply (PartialTree.check_success_iff_joint_frontier_consistent _ _).mpr
    have firstWords := wire_derivations (seeds := inputs) ha hab firstAccepted
      (fun _ _ _ word => .wire (Or.inl word))
    have secondWords := wire_derivations (seeds := inputs) hb hbc secondAccepted
      (fun _ _ _ word => .wire (Or.inr word))
    have expand (i j : Nat) (x : α) (atom : PartialTree.JointFrontier left.val.newTree right.val.oldTree i j x) :
        Derives node inputs i j x := by
      rcases atom with inFirst | inSecond
      · exact left.val.derive_frontier ha hab (.seed ha .earlierHead) firstWords inFirst
      · exact right.val.derive_frontier hb hbc (.seed hb .middleHead) secondWords
          ((right.val.oldFrontier_iff i j x).mp inSecond).1
    intro i j x y fromX fromY
    exact consistent i j x y (fromX.substitute expand) (fromY.substitute expand)

/-- Under consistent joint evidence, the two explicit vectors suffice to
derive a unique direct vector in standard order. The ordinary verifier uses
the original outer heads, including its implicit old seed when prescribed. -/
theorem verified_splice_of_consistent {a b c : Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {earlier middle later : α} {first second : List α}
    (firstAccepted : verify node a b earlier middle first)
    (secondAccepted : verify node b c middle later second)
    (consistent : ClosureConsistent node (AdjacentTranscriptSeeds a b c earlier middle later first second)) :
    ∃! words, DerivedVector node (AdjacentWireSeeds a b c first second) (subproofShape 0 c a true) words ∧
      verify node a c earlier later words := by
  have hb := ha.trans hab
  let wires := AdjacentWireSeeds a b c first second
  let inputs := AdjacentTranscriptSeeds a b c earlier middle later first second
  have includeWire (i j : Nat) (x : α) (word : wires i j x) : Derives node inputs i j x :=
    .seed (word.elim (wire_nonempty ha hab) (wire_nonempty hb hbc)) (.wire word)
  have wireConsistent : ClosureConsistent node wires := fun i j x y fromX fromY =>
    consistent i j x y (fromX.substitute includeWire) (fromY.substitute includeWire)
  obtain ⟨words, derivations⟩ := standard_output_exists ha hab hbc
    (wire_derivations (seeds := wires) ha hab firstAccepted fun _ _ _ word => Or.inl word)
    (wire_derivations (seeds := wires) hb hbc secondAccepted fun _ _ _ word => Or.inr word)
  refine ⟨words, ⟨derivations, ?_⟩, fun _ other => derived_vector_unique wireConsistent other.1 derivations⟩
  exact verify_of_derived_words ha (hab.trans hbc) consistent
    (.seed ha .earlierHead) (.seed (hb.trans hbc) .laterHead)
    (transport_output_derivations derivations includeWire)

/-- Agreement of the actual shared verifier traces guarantees one direct
wire vector derived from the supplied words. Its verifier uses the original
outer heads, including any opaque commitments in the later suffix. -/
theorem verified_splice_of_check [DecidableEq α] {a b c : Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {earlier middle later : α} {first second : List α}
    (firstAccepted : verify node a b earlier middle first)
    (secondAccepted : verify node b c middle later second)
    (compatible :
      (PartialTree.check (trace_of_verified ha hab firstAccepted).val.newTree
        (trace_of_verified (by omega : 0 < b) hbc secondAccepted).val.oldTree).isRight = true) :
    ∃! words, DerivedVector node (AdjacentWireSeeds a b c first second) (subproofShape 0 c a true) words ∧
      verify node a c earlier later words :=
  verified_splice_of_consistent ha hab hbc firstAccepted secondAccepted
    ((check_iff_transcript_consistent ha hab hbc firstAccepted secondAccepted).mp compatible)

/-- The supplied witnesses agree with the actual history on their named intervals. -/
def BackedByHistory (empty : α) (node : α → α → α) (history : List α) (seeds : Seeds α) : Prop :=
  ∀ ⦃lo hi value⦄, seeds lo hi value → hi ≤ history.length ∧ value = head empty node (segment history lo hi)

private theorem canonical_join (empty : α) (history : List α) {lo hi : Nat}
    (inside : hi ≤ history.length) (wide : 2 ≤ hi - lo) :
    head empty node (segment history lo hi) =
      node (head empty node (segment history lo (split lo hi)))
        (head empty node (segment history (split lo hi) hi)) := by
  have low : 2 ^ Nat.log 2 (hi - lo - 1) < hi - lo := splitCount_lt wide
  have high : hi - lo ≤ 2 ^ (Nat.log 2 (hi - lo - 1) + 1) := by
    simpa only [splitCount, Nat.pow_succ, Nat.mul_comm] using le_two_mul_splitCount wide
  exact head_segment_split empty node inside low high

theorem derives_history_root {empty : α} {history : List α}
    (backing : BackedByHistory empty node history seeds) {lo hi : Nat} {value : α}
    (derivation : Derives node seeds lo hi value) :
    hi ≤ history.length ∧ value = head empty node (segment history lo hi) := by
  induction derivation with
  | seed _ available => exact backing available
  | join wide _ _ left right =>
    exact ⟨right.1, (congrArg₂ node left.2 right.2).trans (canonical_join empty history right.1 wide).symm⟩

private theorem derived_words_are_history_words {empty : α} {history : List α}
    (backing : BackedByHistory empty node history seeds) {shape : List (Nat × Nat)} {words : List α}
    (evidence : DerivedVector node seeds shape words) :
    words = shape.map fun interval => head empty node (segment history interval.1 interval.2) := by
  induction evidence with
  | nil => rfl
  | cons root _ ih => exact congrArg₂ List.cons (derives_history_root backing root).2 ih

/-- The exact ordered output verifies against the common history for every node function. -/
theorem derived_standard_output_verified {empty : α} {history : List α} {size : Nat}
    (positive : 0 < size) (inside : size ≤ history.length)
    (backing : BackedByHistory empty node history seeds) {words : List α}
    (evidence : DerivedVector node seeds (subproofShape 0 history.length size true) words) :
    words = subproof empty node history size true ∧
      verify node size history.length (head empty node (history.take size)) (head empty node history) words := by
  have exactWords := (derived_words_are_history_words backing evidence).trans
    (subproof_eq_map empty node history size true).symm
  exact ⟨exactWords, exactWords.symm ▸ verify_subproof empty node history size positive inside⟩

/--
info: 'Minerva.Experiments.HistoryTreeSplice.standard_output_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms standard_output_exists

/-- info: 'Minerva.Experiments.HistoryTreeSplice.derived_vector_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms derived_vector_unique

/-- info: 'Minerva.Experiments.HistoryTreeSplice.WireSeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WireSeeds

/-- info: 'Minerva.Experiments.HistoryTreeSplice.AdjacentWireSeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdjacentWireSeeds

/--
info: 'Minerva.Experiments.HistoryTreeSplice.AdjacentTranscriptSeeds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AdjacentTranscriptSeeds

/--
info: 'Minerva.Experiments.HistoryTreeSplice.check_iff_transcript_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms check_iff_transcript_consistent

/--
info: 'Minerva.Experiments.HistoryTreeSplice.verified_splice_of_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verified_splice_of_consistent

/--
info: 'Minerva.Experiments.HistoryTreeSplice.verified_splice_of_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verified_splice_of_check

/-- info: 'Minerva.Experiments.HistoryTreeSplice.derives_history_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms derives_history_root

/--
info: 'Minerva.Experiments.HistoryTreeSplice.derived_standard_output_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms derived_standard_output_verified

end Minerva.Experiments.HistoryTreeSplice

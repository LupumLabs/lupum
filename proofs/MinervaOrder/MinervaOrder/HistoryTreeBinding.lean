/-
Canonical history-tree binding with intrinsic collision provenance (S655, R-183).

The witness is indexed by the exact leaf lists being compared. Its constructors
mirror the existing canonical `head` split, so a path cannot be detached from
the node collision it locates. Byte tags, hash-input encoding, and verifier
origins remain separate layers.
-/
import MinervaOrder.HistoryTree
import MinervaOrder.HistoryTreeSoundness

namespace MinervaOrder.HistoryTree

universe u

variable {α : Type u}

/-- The ordered children at the root of a canonical non-leaf tree. -/
def canonicalNodeInput (ε : α) (node : α → α → α) (leaves : List α) : NodeInput α :=
  {
    left := head ε node (leaves.take (splitCount leaves.length))
    right := head ε node (leaves.drop (splitCount leaves.length))
  }

/-- Directions in a canonical tree path. -/
inductive TreeSide where
  | left
  | right
deriving DecidableEq

/-- Rendered location of a canonical interior node. -/
structure TreeOriginLabel where
  path : List TreeSide
  start : ℕ
  width : ℕ
deriving DecidableEq

/-- Distance from the compared root to the collision. -/
def TreeOriginLabel.rootwardDepth (origin : TreeOriginLabel) : ℕ := origin.path.length

/-- The rendered span names a non-leaf interval inside the compared tree. -/
structure TreeOriginValidity (leafCount : ℕ) (origin : TreeOriginLabel) : Prop where
  branching : 2 ≤ origin.width
  contained : origin.start + origin.width ≤ leafCount

/-- A node collision located intrinsically in two equal-size canonical trees. -/
inductive TreeCollisionTrace (ε : α) (node : α → α → α) :
    List α → List α → Type u where
  | here {first second : List α}
      (sameLength : first.length = second.length)
      (branching : 2 ≤ first.length)
      (inputs_ne : canonicalNodeInput ε node first ≠ canonicalNodeInput ε node second)
      (outputs_eq :
        applyNode node (canonicalNodeInput ε node first) =
          applyNode node (canonicalNodeInput ε node second)) :
      TreeCollisionTrace ε node first second
  | left {first second : List α}
      (sameLength : first.length = second.length)
      (branching : 2 ≤ first.length)
      (deeper : TreeCollisionTrace ε node
        (first.take (splitCount first.length))
        (second.take (splitCount second.length))) :
      TreeCollisionTrace ε node first second
  | right {first second : List α}
      (sameLength : first.length = second.length)
      (branching : 2 ≤ first.length)
      (deeper : TreeCollisionTrace ε node
        (first.drop (splitCount first.length))
        (second.drop (splitCount second.length))) :
      TreeCollisionTrace ε node first second

/-- The abstract collision carried at the located node. -/
def TreeCollisionTrace.collision {ε : α} {node : α → α → α}
    {first second : List α} :
    TreeCollisionTrace ε node first second → NodeCollision node
  | .here _ _ inputs_ne outputs_eq =>
      {
        first := canonicalNodeInput ε node first
        second := canonicalNodeInput ε node second
        inputs_ne
        outputs_eq
      }
  | .left _ _ deeper => deeper.collision
  | .right _ _ deeper => deeper.collision

/-- The collision's path and half-open leaf span, derived from its trace. -/
def TreeCollisionTrace.origin {ε : α} {node : α → α → α}
    {first second : List α} :
    TreeCollisionTrace ε node first second → TreeOriginLabel
  | .here _ _ _ _ => { path := [], start := 0, width := first.length }
  | .left _ _ deeper =>
      let nested := deeper.origin
      { path := .left :: nested.path, start := nested.start, width := nested.width }
  | .right _ _ deeper =>
      let nested := deeper.origin
      {
        path := .right :: nested.path
        start := splitCount first.length + nested.start
        width := nested.width
      }

/-- Rendered origin metadata remains inside the intrinsically indexed trace. -/
theorem TreeCollisionTrace.origin_valid {ε : α} {node : α → α → α}
    {wholeFirst wholeSecond : List α}
    (trace : TreeCollisionTrace ε node wholeFirst wholeSecond) :
    TreeOriginValidity wholeFirst.length trace.origin := by
  induction trace with
  | here sameLength branching inputs_ne outputs_eq =>
      exact { branching, contained := by simp [TreeCollisionTrace.origin] }
  | left sameLength branching deeper ih =>
      refine { branching := ih.branching, contained := ?_ }
      simpa only [TreeCollisionTrace.origin] using
        ih.contained.trans (List.length_take_le' _ _)
  | @right first second sameLength branching deeper ih =>
      refine { branching := ih.branching, contained := ?_ }
      simp only [TreeCollisionTrace.origin]
      simp only [List.length_drop] at ih
      have splitLe : splitCount first.length ≤ first.length := by
        exact (splitCount_lt (size := first.length) branching).le
      have nestedContained := ih.contained
      omega

/-- Equal canonical roots of equal-size leaf lists determine the lists or locate
an abstract node collision. -/
def bindCanonicalHeads (ε : α) (node : α → α → α) (explain : ExplainNodeEq node) :
    (first second : List α) → first.length = second.length →
      head ε node first = head ε node second →
      Outcome (first = second) (TreeCollisionTrace ε node first second)
  | first, second, sameLength, rootsEq => by
      by_cases branching : 2 ≤ first.length
      · have secondBranching : 2 ≤ second.length := by omega
        have parentEq :
            applyNode node (canonicalNodeInput ε node first) =
              applyNode node (canonicalNodeInput ε node second) := by
          rw [head_split ε node branching, head_split ε node secondBranching] at rootsEq
          exact rootsEq
        match explain.explain (canonicalNodeInput ε node first)
            (canonicalNodeInput ε node second) parentEq with
        | .bad inputsDiffer =>
            exact .bad (.here sameLength branching inputsDiffer.proof parentEq)
        | .ok inputsEq =>
            have leftRootsEq :
                head ε node (first.take (splitCount first.length)) =
                  head ε node (second.take (splitCount second.length)) := by
              exact congrArg NodeInput.left inputsEq
            have rightRootsEq :
                head ε node (first.drop (splitCount first.length)) =
                  head ε node (second.drop (splitCount second.length)) := by
              exact congrArg NodeInput.right inputsEq
            have leftLengthsEq :
                (first.take (splitCount first.length)).length =
                  (second.take (splitCount second.length)).length := by
              simp only [List.length_take, sameLength]
            have rightLengthsEq :
                (first.drop (splitCount first.length)).length =
                  (second.drop (splitCount second.length)).length := by
              simp only [List.length_drop, sameLength]
            match bindCanonicalHeads ε node explain
                (first.take (splitCount first.length))
                (second.take (splitCount second.length)) leftLengthsEq leftRootsEq with
            | .bad collision => exact .bad (.left sameLength branching collision)
            | .ok leftEq =>
                match bindCanonicalHeads ε node explain
                    (first.drop (splitCount first.length))
                    (second.drop (splitCount second.length)) rightLengthsEq rightRootsEq with
                | .bad collision => exact .bad (.right sameLength branching collision)
                | .ok rightEq =>
                    exact .ok <| calc
                      first = first.take (splitCount first.length) ++
                          first.drop (splitCount first.length) :=
                        (List.take_append_drop (splitCount first.length) first).symm
                      _ = second.take (splitCount second.length) ++
                          second.drop (splitCount second.length) := by
                        rw [leftEq, rightEq]
                      _ = second := List.take_append_drop (splitCount second.length) second
      · cases first with
        | nil =>
            cases second with
            | nil => exact .ok rfl
            | cons value rest => simp at sameLength
        | cons firstValue firstRest =>
            cases second with
            | nil => simp at sameLength
            | cons secondValue secondRest =>
                cases firstRest with
                | cons value rest => simp at branching
                | nil =>
                    cases secondRest with
                    | cons value rest => simp at sameLength
                    | nil =>
                        rw [head_le_one ε node (by simp), head_le_one ε node (by simp)] at rootsEq
                        simp only [List.headD_cons] at rootsEq
                        cases rootsEq
                        exact .ok rfl
termination_by first second _ _ => first.length
decreasing_by
  · simp only [List.length_take]
    have hlt := splitCount_lt (size := first.length) branching
    omega
  · simp only [List.length_drop]
    have hpos := splitCount_pos first.length
    omega

/-- Distinct equal-size leaf lists with equal roots yield a located collision. -/
def bindCanonicalCollision (ε : α) (node : α → α → α) (explain : ExplainNodeEq node)
    {first second : List α} (sameLength : first.length = second.length)
    (rootsEq : head ε node first = head ε node second) (listsDiffer : first ≠ second) :
    TreeCollisionTrace ε node first second :=
  match bindCanonicalHeads ε node explain first second sameLength rootsEq with
  | .ok listsEq => False.elim (listsDiffer listsEq)
  | .bad collision => collision

private def zeroNode (_left _right : ℕ) : ℕ := 0

private def zeroExplain : ExplainNodeEq zeroNode := explainNodeEqOfDecidable zeroNode

private theorem zeroHead_of_branch (leaves : List ℕ) (branching : 2 ≤ leaves.length) :
    head 0 zeroNode leaves = 0 := by
  rw [head_split 0 zeroNode branching]
  rfl

/-- Root divergence is located at the complete two-leaf span. -/
example : (bindCanonicalCollision 0 zeroNode zeroExplain (first := [1, 2])
    (second := [3, 4]) rfl
      ((zeroHead_of_branch [1, 2] (by decide)).trans
        (zeroHead_of_branch [3, 4] (by decide)).symm)
      (by decide)).origin =
    { path := [], start := 0, width := 2 } := by native_decide

/-- Equal parent inputs push a deeper collision into the left subtree. -/
example : (bindCanonicalCollision 0 zeroNode zeroExplain (first := [1, 2, 5, 6])
    (second := [3, 4, 5, 6]) rfl
      ((zeroHead_of_branch [1, 2, 5, 6] (by decide)).trans
        (zeroHead_of_branch [3, 4, 5, 6] (by decide)).symm)
      (by decide)).origin =
    { path := [.left], start := 0, width := 2 } := by native_decide

end MinervaOrder.HistoryTree

/-! Canonical binding adds no axioms beyond its imported arithmetic substrate. -/

/-- info: 'MinervaOrder.HistoryTree.TreeCollisionTrace.origin_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.TreeCollisionTrace.origin_valid

/-- info: 'MinervaOrder.HistoryTree.bindCanonicalHeads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.bindCanonicalHeads

/-- info: 'MinervaOrder.HistoryTree.bindCanonicalCollision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.bindCanonicalCollision

/-
Concrete tagged-preimage binding for canonical RFC 9162 trees (S656, R-183).

The trace is indexed by the exact entry lists compared at every recursive step.
Its collision and dual source spans are derived from that trace. The hash stays
opaque; this layer establishes byte-language adequacy, not SHA-256 internals or
Rust source correspondence.
-/
import MinervaOrder.HistoryTreeBinding
import MinervaOrder.HistoryTreeBytes

namespace MinervaOrder.HistoryTree

/-- Canonical history-tree root over byte entries. -/
def taggedTreeRoot (hash : Bytes → Digest32) (entries : List Bytes) : Digest32 :=
  head (emptyHash hash) (nodeHash hash) (entries.map (leafHash hash))

/-- The concrete hash preimage at the root of a canonical history tree. -/
def taggedRootPreimage (hash : Bytes → Digest32) : List Bytes → TaggedPreimage
  | [] => .empty
  | [entry] => .leaf entry
  | first :: second :: rest =>
      .node (canonicalNodeInput (emptyHash hash) (nodeHash hash)
        ((first :: second :: rest).map (leafHash hash)))

/-- Hashing the root preimage yields the canonical tree root. -/
theorem taggedRootPreimage_hash (hash : Bytes → Digest32) (entries : List Bytes) :
    hash (taggedRootPreimage hash entries).bytes = taggedTreeRoot hash entries := by
  cases entries with
  | nil =>
      simp [taggedRootPreimage, taggedTreeRoot, TaggedPreimage.bytes, emptyHash,
        emptyInput, head_le_one]
  | cons first rest =>
      cases rest with
      | nil =>
          simp [taggedRootPreimage, taggedTreeRoot, TaggedPreimage.bytes, leafHash,
            leafInput, head_le_one]
      | cons second rest =>
          simp only [taggedRootPreimage, TaggedPreimage.bytes, taggedTreeRoot]
          rw [head_split (emptyHash hash) (nodeHash hash) (by simp)]
          rfl

/-- The root preimage form used at a located collision. -/
inductive TaggedPreimageKind where
  | empty
  | leaf
  | node
deriving DecidableEq

/-- Classify a tagged preimage without erasing its encoded bytes. -/
def TaggedPreimage.kind : TaggedPreimage → TaggedPreimageKind
  | .empty => .empty
  | .leaf _ => .leaf
  | .node _ => .node

/-- One half-open entry span in a compared canonical tree. -/
structure EntrySpan where
  start : ℕ
  width : ℕ
deriving DecidableEq

/-- A collision location rendered against both compared entry lists. -/
structure TaggedTreeOriginLabel where
  path : List TreeSide
  firstSpan : EntrySpan
  secondSpan : EntrySpan
  firstKind : TaggedPreimageKind
  secondKind : TaggedPreimageKind
deriving DecidableEq

/-- Both rendered spans remain inside their respective compared trees. -/
structure TaggedTreeOriginValidity (firstCount secondCount : ℕ)
    (origin : TaggedTreeOriginLabel) : Prop where
  firstContained : origin.firstSpan.start + origin.firstSpan.width ≤ firstCount
  secondContained : origin.secondSpan.start + origin.secondSpan.width ≤ secondCount

/-- A byte collision located intrinsically in two canonical history trees. -/
inductive TaggedTreeCollisionTrace (hash : Bytes → Digest32) :
    List Bytes → List Bytes → Type where
  | here {first second : List Bytes}
      (inputsDiffer :
        (taggedRootPreimage hash first).bytes ≠ (taggedRootPreimage hash second).bytes)
      (outputsEq :
        hash (taggedRootPreimage hash first).bytes =
          hash (taggedRootPreimage hash second).bytes) :
      TaggedTreeCollisionTrace hash first second
  | left {first second : List Bytes}
      (firstBranching : 2 ≤ first.length)
      (secondBranching : 2 ≤ second.length)
      (deeper : TaggedTreeCollisionTrace hash
        (first.take (splitCount first.length))
        (second.take (splitCount second.length))) :
      TaggedTreeCollisionTrace hash first second
  | right {first second : List Bytes}
      (firstBranching : 2 ≤ first.length)
      (secondBranching : 2 ≤ second.length)
      (deeper : TaggedTreeCollisionTrace hash
        (first.drop (splitCount first.length))
        (second.drop (splitCount second.length))) :
      TaggedTreeCollisionTrace hash first second

/-- The exact unequal byte strings carried by a located trace. -/
def TaggedTreeCollisionTrace.collision {hash : Bytes → Digest32}
    {first second : List Bytes} :
    TaggedTreeCollisionTrace hash first second → HashCollision hash
  | .here inputsDiffer outputsEq =>
      {
        first := (taggedRootPreimage hash first).bytes
        second := (taggedRootPreimage hash second).bytes
        inputs_ne := inputsDiffer
        outputs_eq := outputsEq
      }
  | .left _ _ deeper => deeper.collision
  | .right _ _ deeper => deeper.collision

/-- Dual source spans and preimage forms, derived from the collision trace. -/
def TaggedTreeCollisionTrace.origin {hash : Bytes → Digest32}
    {first second : List Bytes} :
    TaggedTreeCollisionTrace hash first second → TaggedTreeOriginLabel
  | .here _ _ =>
      {
        path := []
        firstSpan := { start := 0, width := first.length }
        secondSpan := { start := 0, width := second.length }
        firstKind := (taggedRootPreimage hash first).kind
        secondKind := (taggedRootPreimage hash second).kind
      }
  | .left _ _ deeper =>
      let nested := deeper.origin
      {
        path := .left :: nested.path
        firstSpan := nested.firstSpan
        secondSpan := nested.secondSpan
        firstKind := nested.firstKind
        secondKind := nested.secondKind
      }
  | .right (first := first) (second := second) _ _ deeper =>
      let nested := deeper.origin
      {
        path := .right :: nested.path
        firstSpan := {
          start := splitCount first.length + nested.firstSpan.start
          width := nested.firstSpan.width
        }
        secondSpan := {
          start := splitCount second.length + nested.secondSpan.start
          width := nested.secondSpan.width
        }
        firstKind := nested.firstKind
        secondKind := nested.secondKind
      }

/-- Derived origin spans are contained in both original entry lists. -/
theorem TaggedTreeCollisionTrace.origin_valid {hash : Bytes → Digest32}
    {wholeFirst wholeSecond : List Bytes}
    (trace : TaggedTreeCollisionTrace hash wholeFirst wholeSecond) :
    TaggedTreeOriginValidity wholeFirst.length wholeSecond.length trace.origin := by
  induction trace with
  | here inputsDiffer outputsEq =>
      exact { firstContained := by simp [TaggedTreeCollisionTrace.origin]
              secondContained := by simp [TaggedTreeCollisionTrace.origin] }
  | left firstBranching secondBranching deeper ih =>
      exact {
        firstContained := by
          simpa only [TaggedTreeCollisionTrace.origin] using
            ih.firstContained.trans (List.length_take_le' _ _)
        secondContained := by
          simpa only [TaggedTreeCollisionTrace.origin] using
            ih.secondContained.trans (List.length_take_le' _ _)
      }
  | @right first second firstBranching secondBranching deeper ih =>
      simp only [TaggedTreeCollisionTrace.origin]
      constructor
      · change splitCount first.length + deeper.origin.firstSpan.start +
          deeper.origin.firstSpan.width ≤ first.length
        have firstSplitLe := (splitCount_lt firstBranching).le
        have nestedContained := ih.firstContained
        simp only [List.length_drop] at nestedContained
        omega
      · change splitCount second.length + deeper.origin.secondSpan.start +
          deeper.origin.secondSpan.width ≤ second.length
        have secondSplitLe := (splitCount_lt secondBranching).le
        have nestedContained := ih.secondContained
        simp only [List.length_drop] at nestedContained
        omega

/-- Fuel-bounded implementation; recursive calls consume a strict subtree. -/
private def bindTaggedTreesFuel (hash : Bytes → Digest32) (explain : ExplainHashEq hash) :
    (fuel : ℕ) → (first second : List Bytes) → first.length ≤ fuel →
      taggedTreeRoot hash first = taggedTreeRoot hash second →
      Outcome (first = second) (TaggedTreeCollisionTrace hash first second)
  | fuel, first, second, bounded, rootsEq => by
      have rootInputsEq :
          hash (taggedRootPreimage hash first).bytes =
            hash (taggedRootPreimage hash second).bytes := by
        calc
          hash (taggedRootPreimage hash first).bytes = taggedTreeRoot hash first :=
            taggedRootPreimage_hash hash first
          _ = taggedTreeRoot hash second := rootsEq
          _ = hash (taggedRootPreimage hash second).bytes :=
            (taggedRootPreimage_hash hash second).symm
      match explain.explain (taggedRootPreimage hash first)
          (taggedRootPreimage hash second) rootInputsEq with
      | .bad inputsDiffer => exact .bad (.here inputsDiffer.proof rootInputsEq)
      | .ok preimagesEq =>
          cases first with
          | nil =>
              cases second with
              | nil => exact .ok rfl
              | cons second rest =>
                  cases rest <;> simp [taggedRootPreimage] at preimagesEq
          | cons firstEntry rest =>
              cases rest with
              | nil =>
                  cases second with
                  | nil => simp [taggedRootPreimage] at preimagesEq
                  | cons second rest =>
                      cases rest with
                      | nil =>
                          simp only [taggedRootPreimage, TaggedPreimage.leaf.injEq] at preimagesEq
                          cases preimagesEq
                          exact .ok rfl
                      | cons third rest => simp [taggedRootPreimage] at preimagesEq
              | cons next rest =>
                  cases second with
                  | nil => simp [taggedRootPreimage] at preimagesEq
                  | cons secondEntry secondRest =>
                      cases secondRest with
                      | nil => simp [taggedRootPreimage] at preimagesEq
                      | cons secondNext secondRest =>
                          have firstBranching :
                              2 ≤ (firstEntry :: next :: rest).length := by simp
                          have secondBranching :
                              2 ≤ (secondEntry :: secondNext :: secondRest).length := by simp
                          have nodeInputsEq :
                              canonicalNodeInput (emptyHash hash) (nodeHash hash)
                                  ((firstEntry :: next :: rest).map (leafHash hash)) =
                                canonicalNodeInput (emptyHash hash) (nodeHash hash)
                                  ((secondEntry :: secondNext :: secondRest).map (leafHash hash)) := by
                            exact TaggedPreimage.node.inj preimagesEq
                          have leftRootsEq := congrArg NodeInput.left nodeInputsEq
                          have rightRootsEq := congrArg NodeInput.right nodeInputsEq
                          simp only [canonicalNodeInput, List.length_map] at leftRootsEq rightRootsEq
                          have leftRootsEq' : taggedTreeRoot hash
                                ((firstEntry :: next :: rest).take
                                  (splitCount (firstEntry :: next :: rest).length)) =
                              taggedTreeRoot hash
                                ((secondEntry :: secondNext :: secondRest).take
                                  (splitCount (secondEntry :: secondNext :: secondRest).length)) := by
                            simpa [taggedTreeRoot] using leftRootsEq
                          have rightRootsEq' : taggedTreeRoot hash
                                ((firstEntry :: next :: rest).drop
                                  (splitCount (firstEntry :: next :: rest).length)) =
                              taggedTreeRoot hash
                                ((secondEntry :: secondNext :: secondRest).drop
                                  (splitCount (secondEntry :: secondNext :: secondRest).length)) := by
                            simpa [taggedTreeRoot] using rightRootsEq
                          have leftBounded :
                              ((firstEntry :: next :: rest).take
                                (splitCount (firstEntry :: next :: rest).length)).length ≤
                                fuel - 1 := by
                            simp only [List.length_take]
                            have firstSplit := splitCount_lt firstBranching
                            omega
                          have rightBounded :
                              ((firstEntry :: next :: rest).drop
                                (splitCount (firstEntry :: next :: rest).length)).length ≤
                                fuel - 1 := by
                            simp only [List.length_drop]
                            have firstPositive :=
                              splitCount_pos (firstEntry :: next :: rest).length
                            omega
                          match bindTaggedTreesFuel hash explain (fuel - 1)
                              ((firstEntry :: next :: rest).take
                                (splitCount (firstEntry :: next :: rest).length))
                              ((secondEntry :: secondNext :: secondRest).take
                                (splitCount (secondEntry :: secondNext :: secondRest).length))
                              leftBounded leftRootsEq' with
                          | .bad collision =>
                              exact .bad (.left firstBranching secondBranching collision)
                          | .ok leftEq =>
                              match bindTaggedTreesFuel hash explain (fuel - 1)
                                  ((firstEntry :: next :: rest).drop
                                    (splitCount (firstEntry :: next :: rest).length))
                                  ((secondEntry :: secondNext :: secondRest).drop
                                    (splitCount (secondEntry :: secondNext :: secondRest).length))
                                  rightBounded rightRootsEq' with
                              | .bad collision =>
                                  exact .bad (.right firstBranching secondBranching collision)
                              | .ok rightEq =>
                                  exact .ok <| calc
                                    firstEntry :: next :: rest =
                                        (firstEntry :: next :: rest).take
                                            (splitCount (firstEntry :: next :: rest).length) ++
                                          (firstEntry :: next :: rest).drop
                                            (splitCount (firstEntry :: next :: rest).length) :=
                                      (List.take_append_drop _ _).symm
                                    _ =
                                        (secondEntry :: secondNext :: secondRest).take
                                            (splitCount (secondEntry :: secondNext :: secondRest).length) ++
                                          (secondEntry :: secondNext :: secondRest).drop
                                            (splitCount (secondEntry :: secondNext :: secondRest).length) := by
                                      rw [leftEq, rightEq]
                                    _ = secondEntry :: secondNext :: secondRest :=
                                      List.take_append_drop _ _
termination_by fuel first second _ _ => fuel
decreasing_by
  all_goals omega

/-- Equal canonical roots determine the entries or locate an exact byte collision. -/
def bindTaggedTrees (hash : Bytes → Digest32) (explain : ExplainHashEq hash)
    (first second : List Bytes) (rootsEq : taggedTreeRoot hash first = taggedTreeRoot hash second) :
    Outcome (first = second) (TaggedTreeCollisionTrace hash first second) :=
  bindTaggedTreesFuel hash explain first.length first second (by rfl) rootsEq

/-- Distinct entry lists with equal roots yield a located byte collision. -/
def bindTaggedCollision (hash : Bytes → Digest32) (explain : ExplainHashEq hash)
    {first second : List Bytes} (rootsEq : taggedTreeRoot hash first = taggedTreeRoot hash second)
    (listsDiffer : first ≠ second) : TaggedTreeCollisionTrace hash first second :=
  match bindTaggedTrees hash explain first second rootsEq with
  | .ok listsEq => False.elim (listsDiffer listsEq)
  | .bad collision => collision

private def zeroDigest32 : Digest32 := fun _index => 0

private def constantTaggedHash (_input : Bytes) : Digest32 := zeroDigest32

private def constantTaggedExplain : ExplainHashEq constantTaggedHash :=
  explainHashEqOfDecidable constantTaggedHash

/-- Empty and singleton trees expose the empty/leaf language boundary. -/
example : (bindTaggedCollision constantTaggedHash constantTaggedExplain
    (first := []) (second := [[7]]) (by
      simp [taggedTreeRoot, constantTaggedHash, emptyHash, leafHash, head_le_one])
      (by decide)).origin =
    {
      path := []
      firstSpan := { start := 0, width := 0 }
      secondSpan := { start := 0, width := 1 }
      firstKind := .empty
      secondKind := .leaf
    } := by native_decide

/-- Distinct singleton entries expose unequal leaf preimages. -/
example : (bindTaggedCollision constantTaggedHash constantTaggedExplain
    (first := [[7]]) (second := [[8]]) rfl (by decide)).origin =
    {
      path := []
      firstSpan := { start := 0, width := 1 }
      secondSpan := { start := 0, width := 1 }
      firstKind := .leaf
      secondKind := .leaf
    } := by native_decide

/-- Equal parent preimages push the exact collision into the left leaves. -/
example : (bindTaggedCollision constantTaggedHash constantTaggedExplain
    (first := [[7], [9]]) (second := [[8], [9]]) (by
      simp [taggedTreeRoot, constantTaggedHash, emptyHash, leafHash, nodeHash,
        head_split]) (by decide)).origin =
    {
      path := [.left]
      firstSpan := { start := 0, width := 1 }
      secondSpan := { start := 0, width := 1 }
      firstKind := .leaf
      secondKind := .leaf
    } := by native_decide

/-- The empty/leaf trace carries the exact encoded byte strings. -/
example :
    let trace := bindTaggedCollision constantTaggedHash constantTaggedExplain
      (first := []) (second := [[7]]) (by
        simp [taggedTreeRoot, constantTaggedHash, emptyHash, leafHash, head_le_one])
        (by decide)
    trace.collision.first = [] ∧ trace.collision.second = [0x00, 7] := by
  native_decide

end MinervaOrder.HistoryTree

/-! Tagged-tree binding adds no axioms beyond the canonical arithmetic substrate. -/

/-- info: 'MinervaOrder.HistoryTree.taggedRootPreimage_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.taggedRootPreimage_hash

/--
info: 'MinervaOrder.HistoryTree.TaggedTreeCollisionTrace.origin_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.TaggedTreeCollisionTrace.origin_valid

/-- info: 'MinervaOrder.HistoryTree.bindTaggedTrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.bindTaggedTrees

/-- info: 'MinervaOrder.HistoryTree.bindTaggedCollision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.bindTaggedCollision

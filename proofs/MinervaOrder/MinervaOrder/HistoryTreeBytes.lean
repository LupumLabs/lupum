/-
Fixed-width byte adequacy for the RFC 9162 profile (S656, R-183).

Digests model Rust's `[u8; 32]` extensionally. The hash remains an opaque total
function. This layer proves only the empty, leaf, and interior input languages
and turns symbolic collisions into explicit unequal byte strings.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import MinervaOrder.HistoryTreeSoundness

namespace MinervaOrder.HistoryTree

/-- One fixed-width digest, matching Titania's `[u8; 32]`. -/
abbrev Digest32 := Fin 32 → UInt8

/-- Hash inputs and leaf entries are finite byte strings. -/
abbrev Bytes := List UInt8

/-- The byte representation of one fixed-width digest. -/
def digestBytes (digest : Digest32) : Bytes := List.ofFn digest

/-- The empty-tree preimage. -/
def emptyInput : Bytes := []

/-- The leaf preimage `0x00 || entry`. -/
def leafInput (entry : Bytes) : Bytes := 0x00 :: entry

/-- The interior preimage `0x01 || left || right`. -/
def nodeInput (input : NodeInput Digest32) : Bytes :=
  0x01 :: (digestBytes input.left ++ digestBytes input.right)

/-- Every interior preimage is one tag plus two fixed-width digests. -/
theorem nodeInput_length (input : NodeInput Digest32) :
    (nodeInput input).length = 65 := by
  simp [nodeInput, digestBytes]

/-- The fixed-width digest representation is injective. -/
theorem digestBytes_injective : Function.Injective digestBytes :=
  List.ofFn_injective

/-- Interior preimages determine both ordered child digests. -/
theorem nodeInput_injective : Function.Injective nodeInput := by
  intro first second encodedEq
  have tailsEq :
      digestBytes first.left ++ digestBytes first.right =
        digestBytes second.left ++ digestBytes second.right :=
    (List.cons.inj encodedEq).2
  have partsEq := List.append_inj tailsEq (by simp [digestBytes])
  cases first
  cases second
  simp only [NodeInput.mk.injEq]
  exact ⟨digestBytes_injective partsEq.1, digestBytes_injective partsEq.2⟩

/-- Leaf preimages determine their entry bytes. -/
theorem leafInput_injective : Function.Injective leafInput := by
  intro first second encodedEq
  exact (List.cons.inj encodedEq).2

/-- Empty and leaf preimages are disjoint. -/
theorem emptyInput_ne_leafInput (entry : Bytes) : emptyInput ≠ leafInput entry := by
  simp [emptyInput, leafInput]

/-- Empty and interior preimages are disjoint. -/
theorem emptyInput_ne_nodeInput (input : NodeInput Digest32) :
    emptyInput ≠ nodeInput input := by
  simp [emptyInput, nodeInput]

/-- Leaf and interior preimages are disjoint by their leading tags. -/
theorem leafInput_ne_nodeInput (entry : Bytes) (input : NodeInput Digest32) :
    leafInput entry ≠ nodeInput input := by
  simp [leafInput, nodeInput]

/-- The three domain-separated hash-input forms. -/
inductive TaggedPreimage where
  | empty
  | leaf (entry : Bytes)
  | node (input : NodeInput Digest32)
deriving DecidableEq

/-- Encode one tagged preimage exactly as Titania does. -/
def TaggedPreimage.bytes : TaggedPreimage → Bytes
  | .empty => emptyInput
  | .leaf entry => leafInput entry
  | .node input => nodeInput input

/-- Tagged preimages have an injective byte encoding. -/
theorem TaggedPreimage.bytes_injective : Function.Injective TaggedPreimage.bytes := by
  intro first second encodedEq
  cases first <;> cases second
  · rfl
  · exact False.elim (emptyInput_ne_leafInput _ encodedEq)
  · exact False.elim (emptyInput_ne_nodeInput _ encodedEq)
  · exact False.elim (emptyInput_ne_leafInput _ encodedEq.symm)
  · cases leafInput_injective encodedEq
    rfl
  · exact False.elim (leafInput_ne_nodeInput _ _ encodedEq)
  · exact False.elim (emptyInput_ne_nodeInput _ encodedEq.symm)
  · exact False.elim (leafInput_ne_nodeInput _ _ encodedEq.symm)
  · cases nodeInput_injective encodedEq
    rfl

/-- Two distinct byte strings with one output under an opaque hash. -/
structure HashCollision (hash : Bytes → Digest32) where
  first : Bytes
  second : Bytes
  inputs_ne : first ≠ second
  outputs_eq : hash first = hash second

/-- Evidence that two compared tagged preimages encode differently. -/
structure TaggedInputsDiffer (first second : TaggedPreimage) : Type where
  proof : first.bytes ≠ second.bytes

/-- Explain equal hash outputs as equal tagged inputs or unequal encodings. -/
structure ExplainHashEq (hash : Bytes → Digest32) where
  explain : ∀ first second : TaggedPreimage,
    hash first.bytes = hash second.bytes →
      Outcome (first = second) (TaggedInputsDiffer first second)

/-- Decidable tagged preimages provide the canonical byte-level explanation. -/
def explainHashEqOfDecidable (hash : Bytes → Digest32) : ExplainHashEq hash where
  explain first second _outputsEq :=
    if inputsEq : first = second then
      .ok inputsEq
    else
      .bad {
        proof := fun bytesEq => inputsEq (TaggedPreimage.bytes_injective bytesEq)
      }

/-- The opaque empty-tree digest. -/
def emptyHash (hash : Bytes → Digest32) : Digest32 := hash emptyInput

/-- The opaque digest of one leaf entry. -/
def leafHash (hash : Bytes → Digest32) (entry : Bytes) : Digest32 :=
  hash (leafInput entry)

/-- The opaque digest of one ordered interior pair. -/
def nodeHash (hash : Bytes → Digest32) (left right : Digest32) : Digest32 :=
  hash (nodeInput { left, right })

/-- Every abstract interior collision yields unequal concrete byte inputs. -/
def liftNodeCollision (hash : Bytes → Digest32)
    (collision : NodeCollision (nodeHash hash)) : HashCollision hash :=
  {
    first := nodeInput collision.first
    second := nodeInput collision.second
    inputs_ne := fun bytesEq => collision.inputs_ne (nodeInput_injective bytesEq)
    outputs_eq := collision.outputs_eq
  }

/-- Lifted interior collisions retain two exact 65-byte preimages. -/
theorem liftNodeCollision_lengths (hash : Bytes → Digest32)
    (collision : NodeCollision (nodeHash hash)) :
    (liftNodeCollision hash collision).first.length = 65 ∧
      (liftNodeCollision hash collision).second.length = 65 := by
  simpa [liftNodeCollision] using And.intro
    (nodeInput_length collision.first)
    (nodeInput_length collision.second)

private def zeroDigest : Digest32 := fun _index => 0

private def constantHash (_input : Bytes) : Digest32 := zeroDigest

private def firstNodeInput : NodeInput Digest32 :=
  { left := fun _index => 0, right := fun _index => 1 }

private def secondNodeInput : NodeInput Digest32 :=
  { left := fun _index => 1, right := fun _index => 0 }

private def constantNodeCollision : NodeCollision (nodeHash constantHash) :=
  {
    first := firstNodeInput
    second := secondNodeInput
    inputs_ne := by decide
    outputs_eq := rfl
  }

/-- The node lift exposes distinct 65-byte inputs. -/
example :
    (liftNodeCollision constantHash constantNodeCollision).first.length = 65 ∧
      (liftNodeCollision constantHash constantNodeCollision).second.length = 65 ∧
      (liftNodeCollision constantHash constantNodeCollision).first ≠
        (liftNodeCollision constantHash constantNodeCollision).second := by
  native_decide

end MinervaOrder.HistoryTree

/-! Byte adequacy adds no project axioms. -/

/-- info: 'MinervaOrder.HistoryTree.nodeInput_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.nodeInput_length

/-- info: 'MinervaOrder.HistoryTree.nodeInput_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.nodeInput_injective

/-- info: 'MinervaOrder.HistoryTree.TaggedPreimage.bytes_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.TaggedPreimage.bytes_injective

/-- info: 'MinervaOrder.HistoryTree.liftNodeCollision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.liftNodeCollision

/-- info: 'MinervaOrder.HistoryTree.liftNodeCollision_lengths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.liftNodeCollision_lengths

/-- info: 'MinervaOrder.HistoryTree.digestBytes_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.digestBytes_injective

/-- info: 'MinervaOrder.HistoryTree.leafInput_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.leafInput_injective

/-- info: 'MinervaOrder.HistoryTree.emptyInput_ne_leafInput' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.emptyInput_ne_leafInput

/-- info: 'MinervaOrder.HistoryTree.emptyInput_ne_nodeInput' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.emptyInput_ne_nodeInput

/-- info: 'MinervaOrder.HistoryTree.leafInput_ne_nodeInput' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.leafInput_ne_nodeInput

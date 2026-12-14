/-
Entry-level prefix-or-collision binding for the RFC 9162 profile.

`explainLater` applies the strict verifier comparison at the byte layer. An
accepted strict transcript over the tagged root of the later entries is the
generated transcript, or it gives a verifier trace. `explainEntries` then
applies the tagged-tree binding to any earlier entry list that has the claimed
earlier root. The result is prefix and proof equality, or one `EntryFailure`.
Each failure gives two unequal byte strings with one hash output.

The hash stays opaque. The earlier entry list has no size premise; its length
is a result. The equal-size clause is caller policy and uses only the
tagged-tree binding. This module extends the existing `HistoryTree` family and
adds no new family to the flat `MinervaOrder` tree.
-/
import MinervaOrder.HistoryTreeTaggedBinding
import MinervaOrder.HistoryTreeVerifierAdapter

namespace MinervaOrder.HistoryTree

/-- The generated consistency proof `PROOF(m, D_n) = SUBPROOF(m, D_n, true)`, with
`D_n` the leaf digests of the later entries. -/
def taggedConsistencyProof (hash : Bytes → Digest32) (laterEntries : List Bytes) (m : ℕ) :
    List Digest32 :=
  subproof (emptyHash hash) (nodeHash hash) (laterEntries.map (leafHash hash)) m true

/-- The canonical head of the leaf-digest prefix is the tagged root of the entry prefix. -/
theorem taggedTreeRoot_take (hash : Bytes → Digest32) (laterEntries : List Bytes) (m : ℕ) :
    head (emptyHash hash) (nodeHash hash) ((laterEntries.map (leafHash hash)).take m) =
      taggedTreeRoot hash (laterEntries.take m) := by
  rw [taggedTreeRoot, List.map_take]

/-- For `1 ≤ m ≤ laterEntries.length`, the verifier accepts the generated proof
from the tagged root of the first `m` later entries to the tagged root of all
later entries. -/
theorem taggedConsistencyProof_accepted (hash : Bytes → Digest32)
    (laterEntries : List Bytes) (m : ℕ) (oldPositive : 1 ≤ m)
    (bounded : m ≤ laterEntries.length) :
    verify (nodeHash hash) m laterEntries.length (taggedTreeRoot hash (laterEntries.take m))
      (taggedTreeRoot hash laterEntries) (taggedConsistencyProof hash laterEntries m) := by
  have accepted := verify_subproof (emptyHash hash) (nodeHash hash)
    (laterEntries.map (leafHash hash)) m oldPositive (by rw [List.length_map]; exact bounded)
  rw [List.length_map, taggedTreeRoot_take] at accepted
  exact accepted

/-- A located entry-level failure. `verifier` holds a verifier trace that
compares the claimed transcript with the generated transcript. `tree` holds a
tagged-tree trace that compares the earlier entries with the first `m` later
entries. -/
inductive EntryFailure (hash : Bytes → Digest32) (earlierEntries laterEntries : List Bytes)
    (m : ℕ) (earlier : Digest32) (proof : List Digest32) : Type where
  | verifier (trace : VerifierCollisionTrace (nodeHash hash) m laterEntries.length earlier
      (taggedTreeRoot hash (laterEntries.take m)) proof
      (taggedConsistencyProof hash laterEntries m))
  | tree (trace : TaggedTreeCollisionTrace hash earlierEntries (laterEntries.take m))

/-- The byte collision of a failure. A verifier trace gives its node collision
as two interior preimages. A tree trace gives its own byte collision. -/
def EntryFailure.collision {hash : Bytes → Digest32} {earlierEntries laterEntries : List Bytes}
    {m : ℕ} {earlier : Digest32} {proof : List Digest32} :
    EntryFailure hash earlierEntries laterEntries m earlier proof → HashCollision hash
  | .verifier trace => liftNodeCollision hash trace.collision
  | .tree trace => trace.collision

/-- The comparison of `verify_strict_generated_agreement` at the byte layer. The
premises are `1 ≤ m < laterEntries.length` and acceptance of `proof` from
`earlier` to the tagged root of the later entries. `.ok` gives that `proof` is
the generated proof and that `earlier` is the tagged root of the first `m` later
entries. `.bad` gives a verifier trace that compares the claimed transcript with
the generated transcript. -/
def explainLater (hash : Bytes → Digest32) (laterEntries : List Bytes) (m : ℕ)
    {earlier : Digest32} {proof : List Digest32}
    (oldPositive : 1 ≤ m) (strict : m < laterEntries.length)
    (accepted : verify (nodeHash hash) m laterEntries.length earlier
      (taggedTreeRoot hash laterEntries) proof) :
    Outcome
      (proof = taggedConsistencyProof hash laterEntries m ∧
        earlier = taggedTreeRoot hash (laterEntries.take m))
      (VerifierCollisionTrace (nodeHash hash) m laterEntries.length earlier
        (taggedTreeRoot hash (laterEntries.take m)) proof
        (taggedConsistencyProof hash laterEntries m)) := by
  have lengthEq : (laterEntries.map (leafHash hash)).length = laterEntries.length :=
    List.length_map _
  have comparison := verify_strict_generated_agreement (ε := emptyHash hash) (nodeHash hash)
    (explainNodeEqOfDecidable (nodeHash hash)) (laterEntries.map (leafHash hash)) m oldPositive
    (by rw [lengthEq]; exact strict) (by rw [lengthEq]; exact accepted)
  rw [lengthEq, taggedTreeRoot_take] at comparison
  exact match comparison with
    | .ok agreement => .ok ⟨agreement.proof_eq, agreement.oldRoot_eq⟩
    | .bad trace => .bad trace

/-- The entry-level binding. The premises are that the earlier entries have the
tagged root `earlier`, `1 ≤ m < laterEntries.length`, and acceptance of `proof`
from `earlier` to the tagged root of the later entries. `.ok` gives that the
earlier entries are the first `m` later entries and that `proof` is the
generated proof. `.bad` gives `EntryFailure.verifier` from the verifier
comparison, or `EntryFailure.tree` from the tagged-tree binding. No premise
bounds the earlier length; `explainEntries_length` makes it a result. -/
def explainEntries (hash : Bytes → Digest32) (earlierEntries laterEntries : List Bytes) (m : ℕ)
    {earlier : Digest32} {proof : List Digest32}
    (earlierRoot : taggedTreeRoot hash earlierEntries = earlier)
    (oldPositive : 1 ≤ m) (strict : m < laterEntries.length)
    (accepted : verify (nodeHash hash) m laterEntries.length earlier
      (taggedTreeRoot hash laterEntries) proof) :
    Outcome
      (earlierEntries = laterEntries.take m ∧ proof = taggedConsistencyProof hash laterEntries m)
      (EntryFailure hash earlierEntries laterEntries m earlier proof) :=
  match explainLater hash laterEntries m oldPositive strict accepted with
  | .bad trace => .bad (.verifier trace)
  | .ok agreement =>
      match bindTaggedTrees hash (explainHashEqOfDecidable hash) earlierEntries
          (laterEntries.take m) (earlierRoot.trans agreement.2) with
      | .bad trace => .bad (.tree trace)
      | .ok entriesEq => .ok ⟨entriesEq, agreement.1⟩

/-- The agreement of `explainEntries` fixes the earlier length. For
`m ≤ laterEntries.length`, agreement gives `earlierEntries.length = m` as a
result. -/
theorem explainEntries_length {hash : Bytes → Digest32} {earlierEntries laterEntries : List Bytes}
    {m : ℕ} {proof : List Digest32} (bounded : m ≤ laterEntries.length)
    (agreement : earlierEntries = laterEntries.take m ∧
      proof = taggedConsistencyProof hash laterEntries m) :
    earlierEntries.length = m := by
  rw [agreement.1, List.length_take]
  omega

/-- The equal-size clause. The premises are that the earlier entries have the
tagged root `earlier`, `m = laterEntries.length`, and acceptance of `proof`. At
equal size, acceptance gives `proof = []` and that `earlier` is the later tagged
root. `.ok` gives entry list equality and `proof = []`. `.bad` gives the
tagged-tree trace that compares the earlier entries with the later entries. No
verifier comparison occurs. -/
def explainEqualSize (hash : Bytes → Digest32) (earlierEntries laterEntries : List Bytes)
    (m : ℕ) {earlier : Digest32} {proof : List Digest32}
    (earlierRoot : taggedTreeRoot hash earlierEntries = earlier)
    (equalSize : m = laterEntries.length)
    (accepted : verify (nodeHash hash) m laterEntries.length earlier
      (taggedTreeRoot hash laterEntries) proof) :
    Outcome (earlierEntries = laterEntries ∧ proof = [])
      (TaggedTreeCollisionTrace hash earlierEntries laterEntries) :=
  have equalClaim : proof = [] ∧ earlier = taggedTreeRoot hash laterEntries := by
    unfold verify at accepted
    by_cases refused : m = 0 ∨ laterEntries.length < m
    · rw [if_pos refused] at accepted
      exact accepted.elim
    · rw [if_neg refused, if_pos equalSize] at accepted
      exact accepted
  match bindTaggedTrees hash (explainHashEqOfDecidable hash) earlierEntries laterEntries
      (earlierRoot.trans equalClaim.2) with
  | .bad trace => .bad trace
  | .ok entriesEq => .ok ⟨entriesEq, equalClaim.1⟩

/-- The failure-only form of `explainEntries`. Under its premises, a refuted
agreement gives the `EntryFailure`. -/
def entryCollision (hash : Bytes → Digest32) (earlierEntries laterEntries : List Bytes) (m : ℕ)
    {earlier : Digest32} {proof : List Digest32}
    (earlierRoot : taggedTreeRoot hash earlierEntries = earlier)
    (oldPositive : 1 ≤ m) (strict : m < laterEntries.length)
    (accepted : verify (nodeHash hash) m laterEntries.length earlier
      (taggedTreeRoot hash laterEntries) proof)
    (disagrees : ¬(earlierEntries = laterEntries.take m ∧
      proof = taggedConsistencyProof hash laterEntries m)) :
    EntryFailure hash earlierEntries laterEntries m earlier proof :=
  match explainEntries hash earlierEntries laterEntries m earlierRoot oldPositive strict
      accepted with
  | .ok agreement => False.elim (disagrees agreement)
  | .bad failure => failure

private def entryZeroDigest : Digest32 := fun _index => 0

private def entryOneDigest : Digest32 := fun _index => 1

private def entryConstantHash (_input : Bytes) : Digest32 := entryZeroDigest

private def fiveEntries : List Bytes := [[1], [2], [3], [4], [5]]

private def fourEntries : List Bytes := [[1], [2], [3], [4]]

private def threeEntries : List Bytes := [[8], [9], [10]]

/-- The branch that an entry-level outcome takes. -/
private inductive EntryBranch where
  | agreement
  | verifier
  | tree
deriving DecidableEq

private def entryBranch {Good : Prop} {hash : Bytes → Digest32}
    {earlierEntries laterEntries : List Bytes} {m : ℕ} {earlier : Digest32}
    {proof : List Digest32} :
    Outcome Good (EntryFailure hash earlierEntries laterEntries m earlier proof) → EntryBranch
  | .ok _ => .agreement
  | .bad (.verifier _) => .verifier
  | .bad (.tree _) => .tree

/-- A forged sibling with a claimed-earlier seed (`m = 4`, `n = 5`). -/
private theorem forgedPowerAccepted :
    verify (nodeHash entryConstantHash) 4 fiveEntries.length entryZeroDigest
      (taggedTreeRoot entryConstantHash fiveEntries) [entryOneDigest] := by
  have powerSize : pow2 4 := pow2_two_pow 2
  unfold verify
  rw [if_neg (by decide), if_neg (by decide), if_pos powerSize]
  unfold walkAccept
  exact ⟨entryZeroDigest, entryZeroDigest, 0, by native_decide, rfl, by native_decide⟩

/-- A forged transmitted seed (`m = 3`, `n = 4`). -/
private theorem forgedHeadAccepted :
    verify (nodeHash entryConstantHash) 3 fourEntries.length entryZeroDigest
      (taggedTreeRoot entryConstantHash fourEntries)
      [entryOneDigest, entryOneDigest, entryOneDigest] := by
  unfold verify
  rw [if_neg (by decide), if_neg (by decide),
    if_neg (not_pow2_of_between (q := 1) (by decide) (by decide))]
  unfold walkAccept
  exact ⟨entryZeroDigest, entryZeroDigest, 0, by native_decide, rfl, by native_decide⟩

/-- The generated transcript for `m = 2` and `n = 3`. -/
private theorem threeEntriesAccepted :
    verify (nodeHash entryConstantHash) 2 threeEntries.length
      (taggedTreeRoot entryConstantHash (threeEntries.take 2))
      (taggedTreeRoot entryConstantHash threeEntries)
      (taggedConsistencyProof entryConstantHash threeEntries 2) :=
  taggedConsistencyProof_accepted entryConstantHash threeEntries 2 (by decide) (by decide)

/-- A constant hash with a claimed-earlier seed reaches the verifier branch. -/
example : entryBranch (explainEntries entryConstantHash (fiveEntries.take 4) fiveEntries 4
    (by native_decide) (by decide) (by decide) forgedPowerAccepted) = .verifier := by
  native_decide

/-- A constant hash with a transmitted seed reaches the verifier branch. Its
collision is two 65-byte interior preimages. -/
example :
    let outcome := explainEntries entryConstantHash (fourEntries.take 3) fourEntries 3
      (by native_decide) (by decide) (by decide) forgedHeadAccepted
    let failure := entryCollision entryConstantHash (fourEntries.take 3) fourEntries 3
      (by native_decide) (by decide) (by decide) forgedHeadAccepted
      (fun agreement => absurd agreement.2 (by native_decide))
    entryBranch outcome = .verifier ∧ failure.collision.first.length = 65 ∧
      failure.collision.second.length = 65 := by
  native_decide

/-- The later prefix and the generated proof reach the agreement branch. -/
example : entryBranch (explainEntries entryConstantHash (threeEntries.take 2) threeEntries 2
    rfl (by decide) (by decide) threeEntriesAccepted) = .agreement := by
  native_decide

/-- Equal root preimages put the collision into the left leaves: the tagged branch. -/
example :
    let outcome := explainEntries entryConstantHash [[7], [9]] threeEntries 2
      (by native_decide) (by decide) (by decide) threeEntriesAccepted
    let failure := entryCollision entryConstantHash [[7], [9]] threeEntries 2
      (by native_decide) (by decide) (by decide) threeEntriesAccepted
      (fun agreement => absurd agreement.1 (by decide))
    entryBranch outcome = .tree ∧ failure.collision.first = [0x00, 7] ∧
      failure.collision.second = [0x00, 8] := by
  native_decide

/-- An earlier list of the wrong length cannot agree. The whole later list,
claimed at size 2, gives an interior preimage and a leaf preimage. -/
example :
    let failure := entryCollision entryConstantHash threeEntries threeEntries 2
      (by native_decide) (by decide) (by decide) threeEntriesAccepted
      (fun agreement => absurd (explainEntries_length (by decide) agreement) (by decide))
    failure.collision.first.length = 65 ∧ failure.collision.second = [0x00, 8] := by
  native_decide

/-- The equal-size clause takes the tagged-tree branch without a verifier call. -/
example : (match explainEqualSize entryConstantHash [[7], [9]] [[8], [9]] 2 (proof := []) rfl rfl
    (by
      unfold verify
      rw [if_neg (by decide), if_pos (show 2 = ([[8], [9]] : List Bytes).length from rfl)]
      exact ⟨rfl, rfl⟩) with
    | .ok _ => false
    | .bad trace => decide (trace.collision.first = [0x00, 7])) = true := by
  native_decide

end MinervaOrder.HistoryTree

/-! The entry-level binding adds no axioms to those of the kernel it composes. -/

/-- info: 'MinervaOrder.HistoryTree.taggedConsistencyProof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.taggedConsistencyProof

/-- info: 'MinervaOrder.HistoryTree.taggedTreeRoot_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.taggedTreeRoot_take

/-- info: 'MinervaOrder.HistoryTree.taggedConsistencyProof_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.taggedConsistencyProof_accepted

/-- info: 'MinervaOrder.HistoryTree.EntryFailure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.EntryFailure

/-- info: 'MinervaOrder.HistoryTree.EntryFailure.collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.EntryFailure.collision

/-- info: 'MinervaOrder.HistoryTree.explainLater' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.explainLater

/-- info: 'MinervaOrder.HistoryTree.explainEntries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.explainEntries

/-- info: 'MinervaOrder.HistoryTree.explainEntries_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.explainEntries_length

/-- info: 'MinervaOrder.HistoryTree.explainEqualSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.explainEqualSize

/-- info: 'MinervaOrder.HistoryTree.entryCollision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.entryCollision

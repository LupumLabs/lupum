/- Entry-level consequences of generated acceptance.

   `verifyConsistency_generated_agreement` composes the transfer theorem
   `verifyConsistency_ok_iff` with `verify_strict_generated_agreement` (K3): an
   accepted generated run whose later head is the canonical head of a statement
   leaf list agrees with the generated transcript of that list, or gives a
   located node collision. `verifyConsistency_explainEntries` composes it with
   `explainEntries`: against known earlier and later record lists, an accepted
   generated run gives prefix and proof equality, or an `EntryFailure` with two
   unequal byte strings under one hash output. `treeHead_taggedTreeRoot` gives
   the later-head premise for the head that the generated `tree.tree_head`
   computes over the leaf hashes of related entries. The hash stays opaque, and
   nothing is probabilistic. -/
import Minerva.Verification.Titania.Verifier
import MinervaOrder.HistoryTreeEntryBinding

open Aeneas Aeneas.Std Result ControlFlow Error WP
open MinervaOrder.HistoryTree
open titania
open TitaniaExtract (Digest ByteRel DigestRel SliceRel TreeHeadRel DigestHashRefinement
  NodeHashRefinement LeafHashRefinement)

namespace Minerva.Verification.Titania

/-- K3 at generated acceptance. Premises: `TreeHeadRel` relates the earlier head
to `earlierRoot` and its size, and the later head to the canonical head of the
statement leaf digests `leaves` and their count; `SliceRel` relates the proof
slice to `proof'`; the node hash refines `nodeHash hash`. An accepted generated
run then gives `.ok`: the claimed earlier root is the canonical head of the
first `m` leaves, and `proof'` is the generated proof `subproof .. leaves m
true`. Otherwise it gives `.bad`: a `VerifierCollisionTrace`, two distinct node
inputs with one `nodeHash hash` output at one located step. -/
def verifyConsistency_generated_agreement (hash : Bytes → Digest32)
    (refinement : NodeHashRefinement hash) (explain : ExplainNodeEq (nodeHash hash))
    (leaves : List Digest32) (earlier later : tree.TreeHead) (proof : tree.ConsistencyProof)
    {m : ℕ} {earlierRoot : Digest32} {proof' : List Digest32}
    (earlier_rel : TreeHeadRel earlier earlierRoot m)
    (later_rel : TreeHeadRel later (head (emptyHash hash) (nodeHash hash) leaves)
      leaves.length)
    (proof_rel : SliceRel proof proof')
    (accepted : tree.verify_consistency earlier later proof = ok (.Ok ())) :
    Outcome
      (CanonicalTranscriptAgreement earlierRoot
        (head (emptyHash hash) (nodeHash hash) (leaves.take m))
        proof' (subproof (emptyHash hash) (nodeHash hash) leaves m true))
      (VerifierCollisionTrace (nodeHash hash) m leaves.length earlierRoot
        (head (emptyHash hash) (nodeHash hash) (leaves.take m)) proof'
        (subproof (emptyHash hash) (nodeHash hash) leaves m true)) :=
  have strictSizes := verifyConsistency_ok_strict earlier later proof accepted
  have mEq : earlier.size.val = m := earlier_rel.1
  have lengthEq : later.size.val = leaves.length := later_rel.1
  have modelAccepted :=
    ((verifyConsistency_ok_iff hash refinement earlier later proof earlier_rel later_rel
      proof_rel).mp accepted).2
  verify_strict_generated_agreement (ε := emptyHash hash) (nodeHash hash) explain leaves m
    (mEq ▸ strictSizes.1) (mEq ▸ lengthEq ▸ strictSizes.2) modelAccepted

/-- The entry-level binding at generated acceptance. Premises: the earlier head
is related to `earlierRoot` and its size `m`, the later head to the tagged root
of the later records and their count, the proof slice to `proof'`, the earlier
records have the tagged root `earlierRoot`, and the node hash refines
`nodeHash hash`. An accepted generated run then gives `.ok`: the earlier records
are the first `m` later records, and `proof'` is the generated proof. Otherwise
it gives `.bad`: an `EntryFailure`, whose `collision` is two unequal byte strings
with one `hash` output. The length of the earlier records is not a premise. -/
def verifyConsistency_explainEntries (hash : Bytes → Digest32)
    (refinement : NodeHashRefinement hash) (earlierEntries laterEntries : List Bytes)
    (earlier later : tree.TreeHead) (proof : tree.ConsistencyProof)
    {m : ℕ} {earlierRoot : Digest32} {proof' : List Digest32}
    (earlier_rel : TreeHeadRel earlier earlierRoot m)
    (later_rel : TreeHeadRel later (taggedTreeRoot hash laterEntries) laterEntries.length)
    (proof_rel : SliceRel proof proof')
    (earlier_root : taggedTreeRoot hash earlierEntries = earlierRoot)
    (accepted : tree.verify_consistency earlier later proof = ok (.Ok ())) :
    Outcome
      (earlierEntries = laterEntries.take m ∧
        proof' = taggedConsistencyProof hash laterEntries m)
      (EntryFailure hash earlierEntries laterEntries m earlierRoot proof') :=
  have strictSizes := verifyConsistency_ok_strict earlier later proof accepted
  have mEq : earlier.size.val = m := earlier_rel.1
  have lengthEq : later.size.val = laterEntries.length := later_rel.1
  have modelAccepted :=
    ((verifyConsistency_ok_iff hash refinement earlier later proof earlier_rel later_rel
      proof_rel).mp accepted).2
  explainEntries hash earlierEntries laterEntries m earlier_root (mEq ▸ strictSizes.1)
    (mEq ▸ lengthEq ▸ strictSizes.2) modelAccepted

/-- The later-head premise from generated code. Premises: `DigestHashRefinement`
for the empty and node hashes, `LeafHashRefinement` for the leaf hash, entry
slices related to the records byte by byte, and generated leaves that the opaque
`tree.leaf_hash` returns for those slices, in order. Then the head that the
generated `tree.tree_head` computes is related to the tagged root of the records
and their count. -/
theorem treeHead_taggedTreeRoot (hash : Bytes → Digest32)
    (refinement : DigestHashRefinement hash) (leafRefinement : LeafHashRefinement hash)
    (generatedEntries : List (Slice Std.U8)) (entries : List Bytes)
    (entries_rel : List.Forall₂ (fun generated entry => List.Forall₂ ByteRel generated.val entry)
      generatedEntries entries)
    (leaves : Slice Digest)
    (leaves_eq : List.Forall₂ (fun entry leaf => tree.leaf_hash entry = ok leaf)
      generatedEntries leaves.val) :
    tree.tree_head leaves ⦃ generatedHead =>
      TreeHeadRel generatedHead (taggedTreeRoot hash entries) entries.length ⦄ := by
  have leaves_rel : SliceRel leaves (entries.map (leafHash hash)) := by
    unfold SliceRel
    generalize leaves.val = generatedLeaves at leaves_eq
    induction entries_rel generalizing generatedLeaves with
    | nil =>
        cases leaves_eq
        exact List.Forall₂.nil
    | cons entry_rel _ ih =>
        cases leaves_eq with
        | cons leaf_eq rest_eq =>
            rw [leafRefinement.leaf_eq] at leaf_eq
            injection leaf_eq with leaf_eq
            rw [← leaf_eq]
            exact List.Forall₂.cons (leafRefinement.leaf_rel entry_rel) (ih _ rest_eq)
  apply WP.spec_mono (TitaniaExtract.treeHead_refines hash refinement leaves _ leaves_rel)
  intro generatedHead related
  rw [List.length_map] at related
  exact related

end Minerva.Verification.Titania

/-- info: 'Minerva.Verification.Titania.verifyConsistency_generated_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verifyConsistency_generated_agreement

/-- info: 'Minerva.Verification.Titania.verifyConsistency_explainEntries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verifyConsistency_explainEntries

/-- info: 'Minerva.Verification.Titania.treeHead_taggedTreeRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.empty_digest,
 tree.leaf_hash,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.treeHead_taggedTreeRoot

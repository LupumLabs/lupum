/- Correspondence for Titania's typed history-tree boundary. -/
import Titania.Intrinsics
import MinervaOrder.HistoryTreeBytes

open Aeneas Aeneas.Std Result ControlFlow Error
open MinervaOrder.HistoryTree
open titania

namespace TitaniaExtract

abbrev Digest := tree.Sha256Digest

/-- Successful hash operations observed by the extracted tree code. -/
structure HashSemantics where
  empty : Digest
  node : Digest → Digest → Digest
  empty_eq : tree.empty_digest = ok empty
  node_eq : ∀ left right, tree.node_hash left right = ok (node left right)

/-- Byte equality across the generated and statement carriers. -/
def ByteRel (generated : Std.U8) (statement : UInt8) : Prop :=
  generated.val = statement.toNat

/-- Extensional equality of a generated and statement digest. -/
def DigestRel (generated : Digest) (statement : Digest32) : Prop :=
  List.Forall₂ ByteRel generated.val (digestBytes statement)

/-- Ordered pointwise agreement for leaves or proof nodes. -/
def SliceRel (generated : Slice Digest) (statement : List Digest32) : Prop :=
  List.Forall₂ DigestRel generated.val statement

/-- Ordered pointwise agreement for a generated consistency transcript. -/
def ProofRel (generated : alloc.vec.Vec Digest)
    (statement : List Digest32) : Prop :=
  List.Forall₂ DigestRel generated.val statement

private theorem forall₂_right_unique {Left Right : Type}
    (relation : Left → Right → Prop)
    (functional : ∀ left first second,
      relation left first → relation left second → first = second)
    {left : List Left} {first second : List Right}
    (first_rel : List.Forall₂ relation left first)
    (second_rel : List.Forall₂ relation left second) : first = second := by
  induction first_rel generalizing second with
  | nil => cases second_rel; rfl
  | cons head_rel tail_rel ih =>
      cases second_rel with
      | cons other_head_rel other_tail_rel =>
          rw [functional _ _ _ head_rel other_head_rel, ih other_tail_rel]

private theorem forall₂_left_unique {Left Right : Type}
    (relation : Left → Right → Prop)
    (functional : ∀ first second right,
      relation first right → relation second right → first = second)
    {first second : List Left} {right : List Right}
    (first_rel : List.Forall₂ relation first right)
    (second_rel : List.Forall₂ relation second right) : first = second := by
  induction first_rel generalizing second with
  | nil => cases second_rel; rfl
  | cons head_rel tail_rel ih =>
      cases second_rel with
      | cons other_head_rel other_tail_rel =>
          rw [functional _ _ _ other_head_rel head_rel, ih other_tail_rel]

theorem digestRel_values_eq_iff
    {generatedFirst generatedSecond : Digest}
    {statementFirst statementSecond : Digest32}
    (first_rel : DigestRel generatedFirst statementFirst)
    (second_rel : DigestRel generatedSecond statementSecond) :
    generatedFirst.val = generatedSecond.val ↔
      statementFirst = statementSecond := by
  constructor
  · intro generated_eq
    apply digestBytes_injective
    apply forall₂_right_unique ByteRel
      (fun _ first second first_eq second_eq => by
        exact UInt8.toNat_inj.mp (first_eq.symm.trans second_eq))
      (by simpa [DigestRel, generated_eq] using first_rel)
      (by simpa [DigestRel] using second_rel)
  · intro statement_eq
    apply forall₂_left_unique ByteRel
      (fun first second _ first_eq second_eq => by
        apply UScalar.eq_of_val_eq
        exact first_eq.trans second_eq.symm)
      (by simpa [DigestRel, statement_eq] using first_rel)
      (by simpa [DigestRel] using second_rel)

/-- Successful generated hashes refining one opaque byte hash. -/
structure DigestHashRefinement (hash : Bytes → Digest32) extends HashSemantics where
  empty_rel : DigestRel empty (emptyHash hash)
  node_rel : ∀ {generatedLeft generatedRight statementLeft statementRight},
    DigestRel generatedLeft statementLeft →
      DigestRel generatedRight statementRight →
        DigestRel (node generatedLeft generatedRight)
          (nodeHash hash statementLeft statementRight)

/-- The node half of `DigestHashRefinement`: the generated node hash succeeds
and refines `nodeHash hash`. The generated consistency verifier reads no other
hash boundary, so a theorem about it takes only this premise. -/
structure NodeHashRefinement (hash : Bytes → Digest32) where
  node : Digest → Digest → Digest
  node_eq : ∀ left right, tree.node_hash left right = ok (node left right)
  node_rel : ∀ {generatedLeft generatedRight statementLeft statementRight},
    DigestRel generatedLeft statementLeft →
      DigestRel generatedRight statementRight →
        DigestRel (node generatedLeft generatedRight)
          (nodeHash hash statementLeft statementRight)

/-- The full refinement restricts to its node half. -/
def nodeHashRefinement {hash : Bytes → Digest32}
    (refinement : DigestHashRefinement hash) : NodeHashRefinement hash where
  node := refinement.node
  node_eq := refinement.node_eq
  node_rel := refinement.node_rel

/-- Leaf adequacy: the opaque `tree.leaf_hash` succeeds and refines
`leafHash hash` on related entry bytes. No generated body calls the leaf hash;
the Rust caller hashes each entry before the tree code reads it. -/
structure LeafHashRefinement (hash : Bytes → Digest32) where
  leaf : Slice Std.U8 → Digest
  leaf_eq : ∀ entry, tree.leaf_hash entry = ok (leaf entry)
  leaf_rel : ∀ {generated : Slice Std.U8} {entry : Bytes},
    List.Forall₂ ByteRel generated.val entry →
      DigestRel (leaf generated) (leafHash hash entry)

@[step]
theorem digestEq_spec (left right : Digest) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 left right
      ⦃ equal => equal ↔ left.val = right.val ⦄ := by
  have sliceSpec := core.slice.cmp.PartialEqSlice.eq_homo_spec
    core.cmp.PartialEqU8 left.to_slice right.to_slice (by
      intro first second
      simp [core.cmp.impls.PartialEqU8.ne, WP.spec_ok])
  apply WP.spec_mono (by
    simpa [core.array.equality.PartialEqArray.eq,
      core.slice.cmp.PartialEqSlice.eq, Array.to_slice] using sliceSpec)
  intro equal equal_eq
  constructor
  · intro equal_true
    exact congrArg (fun slice : Slice Std.U8 => slice.val)
      (equal_eq.mp equal_true)
  · intro values_eq
    exact equal_eq.mpr (Slice.eq_iff _ _ |>.mpr values_eq)

theorem splitPoint_model (count : Std.Usize) (valid : 2 ≤ count.val) :
    tree.split_point count ⦃ split => split.val = splitCount count.val ⦄ := by
  unfold tree.split_point
  step
  step as ⟨reduced, reduced_val⟩
  have reduced_nonzero : reduced.val ≠ 0 := by omega
  step with (TitaniaExtract.ilog2_spec reduced reduced_nonzero) as
    ⟨exponent, exponent_val⟩
  have exponent_bound : exponent.val < System.Platform.numBits := by
    rw [exponent_val]
    apply Nat.log_lt_of_lt_pow reduced_nonzero
    rw [reduced_val]
    exact Nat.lt_of_lt_of_le (by omega) count.hBounds.le
  step
  rw [split_post1, exponent_val, reduced_val]
  simp only [Nat.shiftLeft_eq, one_mul]
  have split_lt := splitCount_lt valid
  have count_bound : count.val < Std.Usize.size := by
    simpa [Std.Usize.size, Std.Usize.numBits, UScalarTy.numBits] using count.hBounds
  have split_bound : splitCount count.val < Std.Usize.size :=
    Nat.lt_trans split_lt count_bound
  change splitCount count.val % Std.Usize.size = splitCount count.val
  rw [Nat.mod_eq_of_lt split_bound]

theorem head_forall₂ {Generated Statement : Type}
    (relation : Generated → Statement → Prop)
    (generatedEmpty : Generated) (statementEmpty : Statement)
    (generatedNode : Generated → Generated → Generated)
    (statementNode : Statement → Statement → Statement)
    (empty_rel : relation generatedEmpty statementEmpty)
    (node_rel : ∀ {generatedLeft generatedRight statementLeft statementRight},
      relation generatedLeft statementLeft →
        relation generatedRight statementRight →
          relation (generatedNode generatedLeft generatedRight)
            (statementNode statementLeft statementRight))
    {generatedLeaves : List Generated} {statementLeaves : List Statement}
    (leaves_rel : List.Forall₂ relation generatedLeaves statementLeaves) :
    relation (head generatedEmpty generatedNode generatedLeaves)
      (head statementEmpty statementNode statementLeaves) := by
  have length_eq := leaves_rel.length_eq
  by_cases small : generatedLeaves.length ≤ 1
  · rw [head_le_one generatedEmpty generatedNode small,
      head_le_one statementEmpty statementNode (by omega)]
    cases leaves_rel with
    | nil => simpa using empty_rel
    | cons item_rel tail_rel =>
        cases tail_rel with
        | nil => simpa using item_rel
        | cons _ _ => simp at small
  · have generated_valid : 2 ≤ generatedLeaves.length := by omega
    have statement_valid : 2 ≤ statementLeaves.length := by omega
    rw [head_split generatedEmpty generatedNode generated_valid,
      head_split statementEmpty statementNode statement_valid]
    apply node_rel
    · apply head_forall₂ relation generatedEmpty statementEmpty generatedNode
        statementNode empty_rel node_rel
      simpa [length_eq] using
        List.forall₂_take (splitCount generatedLeaves.length) leaves_rel
    · apply head_forall₂ relation generatedEmpty statementEmpty generatedNode
        statementNode empty_rel node_rel
      simpa [length_eq] using
        List.forall₂_drop (splitCount generatedLeaves.length) leaves_rel
  termination_by generatedLeaves.length
  decreasing_by
    · simp only [List.length_take]
      have split_lt := splitCount_lt generated_valid
      omega
    · simp only [List.length_drop]
      have split_pos := splitCount_pos generatedLeaves.length
      omega

theorem subproof_forall₂ {Generated Statement : Type}
    (relation : Generated → Statement → Prop)
    (generatedEmpty : Generated) (statementEmpty : Statement)
    (generatedNode : Generated → Generated → Generated)
    (statementNode : Statement → Statement → Statement)
    (empty_rel : relation generatedEmpty statementEmpty)
    (node_rel : ∀ {generatedLeft generatedRight statementLeft statementRight},
      relation generatedLeft statementLeft →
        relation generatedRight statementRight →
          relation (generatedNode generatedLeft generatedRight)
            (statementNode statementLeft statementRight))
    {generatedLeaves : List Generated} {statementLeaves : List Statement}
    (leaves_rel : List.Forall₂ relation generatedLeaves statementLeaves)
    (prefixCount : ℕ) (whole : Bool) (prefix_pos : 1 ≤ prefixCount)
    (prefix_le : prefixCount ≤ generatedLeaves.length) :
    List.Forall₂ relation
      (subproof generatedEmpty generatedNode generatedLeaves prefixCount whole)
      (subproof statementEmpty statementNode statementLeaves prefixCount whole) := by
  have length_eq := leaves_rel.length_eq
  by_cases base : generatedLeaves.length ≤ prefixCount ∨
      generatedLeaves.length ≤ 1
  · have statement_base :
        statementLeaves.length ≤ prefixCount ∨ statementLeaves.length ≤ 1 := by
      omega
    rw [subproof_base generatedEmpty generatedNode base,
      subproof_base statementEmpty statementNode statement_base]
    cases whole with
    | false =>
        exact .cons
          (head_forall₂ relation generatedEmpty statementEmpty generatedNode
            statementNode empty_rel node_rel leaves_rel)
          .nil
    | true => exact .nil
  · have statement_not_base :
        ¬(statementLeaves.length ≤ prefixCount ∨ statementLeaves.length ≤ 1) := by
      omega
    have split_eq :
        splitCount statementLeaves.length = splitCount generatedLeaves.length :=
      congrArg splitCount length_eq.symm
    by_cases left : prefixCount ≤ splitCount generatedLeaves.length
    · have statement_left : prefixCount ≤ splitCount statementLeaves.length := by
        simpa [split_eq] using left
      rw [subproof_left generatedEmpty generatedNode base left,
        subproof_left statementEmpty statementNode statement_not_base statement_left]
      rw [split_eq]
      apply List.rel_append
      · apply subproof_forall₂ relation generatedEmpty statementEmpty generatedNode
          statementNode empty_rel node_rel
          (List.forall₂_take (splitCount generatedLeaves.length) leaves_rel)
          prefixCount whole prefix_pos
        simpa [List.length_take] using (Nat.le_min.mpr ⟨left, prefix_le⟩)
      · exact .cons
          (head_forall₂ relation generatedEmpty statementEmpty generatedNode
            statementNode empty_rel node_rel
            (by simpa [length_eq] using
              List.forall₂_drop (splitCount generatedLeaves.length) leaves_rel))
          .nil
    · have statement_not_left : ¬prefixCount ≤ splitCount statementLeaves.length := by
        simpa [split_eq] using left
      rw [subproof_right generatedEmpty generatedNode base left,
        subproof_right statementEmpty statementNode statement_not_base statement_not_left]
      rw [split_eq]
      apply List.rel_append
      · apply subproof_forall₂ relation generatedEmpty statementEmpty generatedNode
          statementNode empty_rel node_rel
          (by simpa [length_eq] using
            List.forall₂_drop (splitCount generatedLeaves.length) leaves_rel)
          (prefixCount - splitCount generatedLeaves.length) false (by omega)
        simp only [List.length_drop]
        omega
      · exact .cons
          (head_forall₂ relation generatedEmpty statementEmpty generatedNode
            statementNode empty_rel node_rel
            (List.forall₂_take (splitCount generatedLeaves.length) leaves_rel))
          .nil
  termination_by generatedLeaves.length
  decreasing_by all_goals
    simp only [List.length_take, List.length_drop]
    have valid : 2 ≤ generatedLeaves.length := by omega
    have split_lt := splitCount_lt valid
    have split_pos := splitCount_pos generatedLeaves.length
    omega

@[step]
theorem merkleTreeHash_model (hash : HashSemantics) (leaves : Slice Digest) :
    tree.merkle_tree_hash leaves
      ⦃ root => root = head hash.empty hash.node leaves.val ⦄ := by
  unfold tree.merkle_tree_hash
  step as ⟨isEmpty, isEmpty_eq⟩
  by_cases empty : leaves.length = 0
  · have isEmpty_true : isEmpty = true := isEmpty_eq.mpr empty
    have leaves_nil : leaves.val = [] := List.length_eq_zero_iff.mp empty
    simp only [isEmpty_true, if_true]
    rw [hash.empty_eq]
    simp [head, leaves_nil]
  · have isEmpty_false : isEmpty = false := by
      apply Bool.eq_false_of_not_eq_true
      exact fun isEmpty_true => empty (isEmpty_eq.mp isEmpty_true)
    simp only [isEmpty_false, Bool.false_eq_true, if_false]
    by_cases single : leaves.length = 1
    · have len_eq : Slice.len leaves = 1#usize := by scalar_tac
      rw [if_pos len_eq]
      step as ⟨leaf, leaf_eq⟩
      obtain ⟨element, leaves_eq⟩ := List.length_eq_one_iff.mp single
      rw [tree.LeafHash.digest, leaf_eq]
      simp [head, leaves_eq]
    · have len_ne : Slice.len leaves ≠ 1#usize := by scalar_tac
      rw [if_neg len_ne]
      have valid : 2 ≤ (Slice.len leaves).val := by scalar_tac
      step with (splitPoint_model leaves.len valid) as ⟨split, split_eq⟩
      have split_lt : split.val < leaves.length := by
        rw [split_eq]
        exact splitCount_lt valid
      have split_pos : 0 < split.val := by
        rw [split_eq]
        exact splitCount_pos leaves.length
      step as ⟨left, left_val, left_len⟩
      step with (merkleTreeHash_model hash left) as ⟨leftRoot, leftRoot_eq⟩
      step as ⟨right, right_val, right_len⟩
      step with (merkleTreeHash_model hash right) as ⟨rightRoot, rightRoot_eq⟩
      rw [hash.node_eq, WP.spec_ok]
      rw [head_split hash.empty hash.node valid]
      rw [leftRoot_eq, rightRoot_eq]
      congr 1 <;> simp [left_val, right_val, split_eq]
  termination_by leaves.length
  decreasing_by all_goals scalar_decr_tac

@[step]
theorem subproof_model (hash : HashSemantics) (leaves : Slice Digest)
    (prefixCount : Std.Usize) (whole : Bool)
    (prefix_pos : 1 ≤ prefixCount.val)
    (prefix_le : prefixCount.val ≤ leaves.length) :
    tree.subproof leaves prefixCount whole
      ⦃ proof =>
        proof.val =
            subproof hash.empty hash.node leaves.val prefixCount.val whole ∧
          proof.length ≤ leaves.length ⦄ := by
  unfold tree.subproof
  by_cases equal : prefixCount = Slice.len leaves
  · rw [if_pos equal]
    have prefix_eq : prefixCount.val = leaves.length := by scalar_tac
    have base : leaves.val.length ≤ prefixCount.val ∨ leaves.val.length ≤ 1 :=
      Or.inl (by simpa [Slice.length] using prefix_eq.symm.le)
    rw [subproof_base hash.empty hash.node base]
    by_cases whole_true : whole = true
    · simp [whole_true]
    · have whole_false : whole = false := Bool.eq_false_of_not_eq_true whole_true
      simp only [whole_false, Bool.false_eq_true, if_false]
      step with (merkleTreeHash_model hash leaves) as ⟨root, root_eq⟩
      simp only [root_eq, lift, Array.to_slice, alloc.slice.Slice.into_vec]
      constructor
      · rfl
      · change 1 ≤ leaves.val.length
        simpa [Slice.length, prefix_eq] using prefix_pos
  · rw [if_neg equal]
    have strict : prefixCount.val < leaves.length := by scalar_tac
    have valid : 2 ≤ leaves.length := by omega
    change 2 ≤ leaves.val.length at valid
    step with (splitPoint_model leaves.len valid) as ⟨split, split_eq⟩
    have split_lt : split.val < leaves.val.length := by
      rw [split_eq]
      exact splitCount_lt valid
    have split_pos : 0 < split.val := by
      rw [split_eq]
      exact splitCount_pos leaves.val.length
    have not_base :
        ¬(leaves.val.length ≤ prefixCount.val ∨ leaves.val.length ≤ 1) := by
      simp only [Slice.length] at strict valid ⊢
      omega
    by_cases left_branch : prefixCount ≤ split
    · rw [if_pos left_branch]
      have prefix_split : prefixCount.val ≤ split.val := by scalar_tac
      step as ⟨left, left_val, left_len⟩
      step with (subproof_model hash left prefixCount whole prefix_pos
        (by omega)) as ⟨proof, proof_eq, proof_len⟩
      change proof.val.length ≤ left.val.length at proof_len
      change left.val.length = split.val at left_len
      step as ⟨right, right_val, right_len⟩
      change right.val.length = leaves.val.length - split.val at right_len
      step with (merkleTreeHash_model hash right) as ⟨root, root_eq⟩
      have push_within : proof.val.length < Std.Usize.max := by
        have leaves_within := leaves.property
        omega
      step with (alloc.vec.Vec.push_spec proof root push_within) as
        ⟨out, out_eq⟩
      rw [subproof_left hash.empty hash.node not_base]
      · constructor
        · rw [out_eq, proof_eq, root_eq]
          congr 1 <;> simp [left_val, right_val, split_eq]
        · change out.val.length ≤ leaves.val.length
          rw [out_eq]
          simp only [List.length_append, List.length_singleton]
          omega
      · simpa [split_eq] using prefix_split
    · rw [if_neg left_branch]
      have split_prefix : split.val < prefixCount.val := by scalar_tac
      step as ⟨right, right_val, right_len⟩
      step as ⟨remaining, remaining_eq, _⟩
      have remaining_pos : 1 ≤ remaining.val := by omega
      have remaining_le : remaining.val ≤ right.length := by omega
      step with (subproof_model hash right remaining false remaining_pos
        remaining_le) as ⟨proof, proof_eq, proof_len⟩
      change proof.val.length ≤ right.val.length at proof_len
      change right.val.length = leaves.val.length - split.val at right_len
      step as ⟨left, left_val, left_len⟩
      step with (merkleTreeHash_model hash left) as ⟨root, root_eq⟩
      have push_within : proof.val.length < Std.Usize.max := by
        have leaves_within := leaves.property
        omega
      step with (alloc.vec.Vec.push_spec proof root push_within) as
        ⟨out, out_eq⟩
      rw [subproof_right hash.empty hash.node not_base]
      · constructor
        · rw [out_eq, proof_eq, root_eq, remaining_eq]
          congr 1 <;> simp [left_val, right_val, split_eq]
        · change out.val.length ≤ leaves.val.length
          rw [out_eq]
          simp only [List.length_append, List.length_singleton]
          omega
      · simpa [split_eq] using left_branch
  termination_by leaves.length
  decreasing_by all_goals scalar_decr_tac

@[step]
theorem subproof_refines (hash : Bytes → Digest32)
    (refinement : DigestHashRefinement hash)
    (generatedLeaves : Slice Digest) (statementLeaves : List Digest32)
    (leaves_rel : SliceRel generatedLeaves statementLeaves)
    (prefixCount : Std.Usize) (whole : Bool)
    (prefix_pos : 1 ≤ prefixCount.val)
    (prefix_le : prefixCount.val ≤ generatedLeaves.length) :
    tree.subproof generatedLeaves prefixCount whole
      ⦃ generatedProof =>
        ProofRel generatedProof
          (subproof (emptyHash hash) (nodeHash hash) statementLeaves
            prefixCount.val whole) ⦄ := by
  step with
    (subproof_model refinement.toHashSemantics generatedLeaves prefixCount whole
      prefix_pos prefix_le) as ⟨generatedProof, proof_eq, _⟩
  unfold ProofRel
  rw [proof_eq]
  exact subproof_forall₂ DigestRel refinement.empty (emptyHash hash)
    refinement.node (nodeHash hash) refinement.empty_rel refinement.node_rel
    leaves_rel prefixCount.val whole prefix_pos prefix_le

/-- A generated head keeps its count and root in one typed value. -/
def TreeHeadRel (generated : tree.TreeHead) (statement : Digest32) (count : ℕ) : Prop :=
  generated.size.val = count ∧ DigestRel generated.root statement

@[step]
theorem treeSizeFromLen_model (length : Std.Usize) :
    tree.TreeSize.from_len length ⦃ size => size.val = length.val ⦄ := by
  unfold tree.TreeSize.from_len
  have within : length.val ≤ UScalar.max .U64 := by
    rw [UScalar.max_UScalarTy_U64_eq]
    have bound := length.hBounds
    rcases System.Platform.numBits_eq with width | width <;>
      simp [UScalarTy.numBits, width, U64.max_eq] at bound ⊢ <;> omega
  step with (UScalar.cast_inBounds_spec .U64 length within) as ⟨size, size_eq⟩
  exact size_eq

@[step]
theorem treeHead_refines (hash : Bytes → Digest32)
    (refinement : DigestHashRefinement hash)
    (generatedLeaves : Slice Digest) (statementLeaves : List Digest32)
    (leaves_rel : SliceRel generatedLeaves statementLeaves) :
    tree.tree_head generatedLeaves
      ⦃ generatedHead =>
        TreeHeadRel generatedHead
          (head (emptyHash hash) (nodeHash hash) statementLeaves)
          statementLeaves.length ⦄ := by
  unfold tree.tree_head
  step with (treeSizeFromLen_model generatedLeaves.len) as ⟨size, size_eq⟩
  step with (merkleTreeHash_model refinement.toHashSemantics generatedLeaves) as
    ⟨root, root_eq⟩
  constructor
  · change size.val = statementLeaves.length
    rw [size_eq]
    exact leaves_rel.length_eq
  · change DigestRel root
      (head (emptyHash hash) (nodeHash hash) statementLeaves)
    rw [root_eq]
    exact head_forall₂ DigestRel refinement.empty (emptyHash hash)
      refinement.node (nodeHash hash) refinement.empty_rel refinement.node_rel
      leaves_rel

/-- Non-strict generator requests retain their typed sizes. -/
theorem consistencyProof_invalidRange
    (leaves : Slice Digest)
    (requestedPrefix : core.num.nonzero.NonZero Std.U64
      core.num.niche_types.NonZeroU64Inner)
    (invalid : leaves.length ≤ requestedPrefix.val.val) :
    tree.consistency_proof leaves requestedPrefix =
      ok (.Err (.InvalidRange requestedPrefix.val (UScalar.cast .U64 leaves.len))) := by
  unfold tree.consistency_proof tree.TreeSize.new tree.TreeSize.from_len
    core.num.nonzero.NonZero.get
    core.cmp.PartialOrd.ge.default core.cmp.PartialOrd.ge_body
    tree.TreeSize.Insts.CoreCmpPartialOrdTreeSize.partial_cmp
    tree.TreeSize.Insts.CoreCmpOrd.cmp
  simp only [lift, bind_tc_ok]
  have prefix_eq : MinervaExtract.NonZeroModel.denote requestedPrefix =
      requestedPrefix.val := rfl
  have total_eq : (UScalar.cast .U64 leaves.len).val = leaves.length := by
    rw [UScalar.cast_val_eq]
    have bound := leaves.len.hBounds
    rcases System.Platform.numBits_eq with width | width <;>
      simp [UScalarTy.numBits, width] at bound ⊢ <;> omega
  rw [if_pos (by
    rw [prefix_eq]
    simp only [decide_eq_true_eq, Option.some.injEq]
    unfold core.cmp.impls.OrdU64.cmp
    change compare requestedPrefix.val.val
        (UScalar.cast .U64 leaves.len).val = .gt ∨
      compare requestedPrefix.val.val
        (UScalar.cast .U64 leaves.len).val = .eq
    rw [total_eq]
    rcases Nat.lt_or_eq_of_le invalid with strict | equal
    · exact Or.inl (Nat.compare_eq_gt.mpr strict)
    · exact Or.inr (Nat.compare_eq_eq.mpr equal.symm))]
  rw [prefix_eq]

/-- Imported proof nodes are accepted exactly inside the closed global bound. -/
theorem consistencyProof_tryFrom_empty :
    tree.ConsistencyProof.Insts.CoreConvertTryFromBoxSliceSha256DigestProofError.try_from
        (⟨[], by simp⟩ : Slice Digest) =
      ok (.Err tree.ProofError.Empty) := by
  rfl

theorem maxConsistencyProofNodes_model :
    tree.MAX_CONSISTENCY_PROOF_NODES = ok 65#usize := by
  unfold tree.MAX_CONSISTENCY_PROOF_NODES
  have cast_eq : UScalar.cast .Usize core.num.U64.BITS = 64#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    rcases System.Platform.numBits_eq with width | width <;>
      simp [UScalarTy.numBits, width]
  rw [cast_eq]
  have added : (64#usize + 1#usize : Result Std.Usize)
      ⦃ sum => sum = 65#usize ⦄ := by
    step as ⟨sum, sum_val⟩
    apply UScalar.eq_of_val_eq
    exact sum_val
  obtain ⟨sum, sum_result, sum_eq⟩ := WP.spec_imp_exists added
  exact sum_result.trans (congrArg ok sum_eq)

theorem consistencyProof_tryFrom_tooMany (nodes : Slice Digest)
    (too_many : 65 < nodes.length) :
    tree.ConsistencyProof.Insts.CoreConvertTryFromBoxSliceSha256DigestProofError.try_from
        nodes =
      ok (.Err (.TooManyNodes nodes.len)) := by
  unfold tree.ConsistencyProof.Insts.CoreConvertTryFromBoxSliceSha256DigestProofError.try_from
  have nonempty : nodes.val ≠ [] := by
    intro empty
    simp [empty] at too_many
  simp [core.slice.Slice.is_empty, List.length_eq_zero_iff, nonempty,
    maxConsistencyProofNodes_model, too_many]

theorem consistencyProof_tryFrom_accepts (nodes : Slice Digest)
    (nonempty : nodes.val ≠ [])
    (within : nodes.length ≤ 65) :
    tree.ConsistencyProof.Insts.CoreConvertTryFromBoxSliceSha256DigestProofError.try_from
        nodes = ok (.Ok nodes) := by
  unfold tree.ConsistencyProof.Insts.CoreConvertTryFromBoxSliceSha256DigestProofError.try_from
  simp [core.slice.Slice.is_empty, List.length_eq_zero_iff, nonempty,
    maxConsistencyProofNodes_model, within]

private theorem strictSubproof_nonempty {T : Type} (empty : T)
    (node : T → T → T) (leaves : List T) (prefixCount : ℕ)
    (positive : 1 ≤ prefixCount) (strict : prefixCount < leaves.length) :
    subproof empty node leaves prefixCount true ≠ [] := by
  rw [subproof, dif_neg (by omega)]
  split <;> simp

/-- Strict generation returns the bounded transcript represented by the model. -/
@[step]
theorem consistencyProof_refines (hash : Bytes → Digest32)
    (refinement : DigestHashRefinement hash)
    (generatedLeaves : Slice Digest) (statementLeaves : List Digest32)
    (leaves_rel : SliceRel generatedLeaves statementLeaves)
    (requestedPrefix : core.num.nonzero.NonZero Std.U64
      core.num.niche_types.NonZeroU64Inner)
    (strict : requestedPrefix.val.val < generatedLeaves.length) :
    tree.consistency_proof generatedLeaves requestedPrefix
      ⦃ result =>
        match result with
        | .Ok proof =>
            ProofRel proof
              (subproof (emptyHash hash) (nodeHash hash) statementLeaves
                requestedPrefix.val.val true)
        | .Err _ => False ⦄ := by
  unfold tree.consistency_proof tree.TreeSize.new tree.TreeSize.from_len
    core.num.nonzero.NonZero.get
    core.cmp.PartialOrd.ge.default core.cmp.PartialOrd.ge_body
    tree.TreeSize.Insts.CoreCmpPartialOrdTreeSize.partial_cmp
    tree.TreeSize.Insts.CoreCmpOrd.cmp
  simp only [lift, bind_tc_ok]
  have prefix_eq : MinervaExtract.NonZeroModel.denote requestedPrefix =
      requestedPrefix.val := rfl
  have total_eq : (UScalar.cast .U64 generatedLeaves.len).val =
      generatedLeaves.length := by
    rw [UScalar.cast_val_eq]
    have bound := generatedLeaves.len.hBounds
    rcases System.Platform.numBits_eq with width | width <;>
      simp [UScalarTy.numBits, width] at bound ⊢ <;> omega
  rw [if_neg (by
    rw [prefix_eq]
    simp only [decide_eq_true_eq, Option.some.injEq]
    unfold core.cmp.impls.OrdU64.cmp
    change ¬(compare requestedPrefix.val.val
        (UScalar.cast .U64 generatedLeaves.len).val = .gt ∨
      compare requestedPrefix.val.val
        (UScalar.cast .U64 generatedLeaves.len).val = .eq)
    rw [total_eq]
    simp only [Nat.compare_eq_gt, Nat.compare_eq_eq, not_or]
    constructor <;> omega)]
  have prefix_within : requestedPrefix.val.val <
      2 ^ UScalarTy.Usize.numBits := by
    exact strict.trans generatedLeaves.len.hBounds
  have cast_eq : (UScalar.cast .Usize requestedPrefix.val).val =
      requestedPrefix.val.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .Usize requestedPrefix.val
      prefix_within
  have positive : 1 ≤ requestedPrefix.val.val := by
    exact Nat.one_le_iff_ne_zero.mpr requestedPrefix.property
  step with (subproof_refines hash refinement generatedLeaves statementLeaves
    leaves_rel (UScalar.cast .Usize requestedPrefix.val) true
    (by simpa [cast_eq] using positive)
    (by rw [cast_eq]; omega)) as ⟨nodes, nodes_rel⟩
  let statementProof :=
    subproof (emptyHash hash) (nodeHash hash) statementLeaves
      requestedPrefix.val.val true
  have nodes_rel' : ProofRel nodes statementProof := by
    simpa [statementProof, cast_eq] using nodes_rel
  change List.Forall₂ DigestRel nodes.val statementProof at nodes_rel'
  have statement_strict : requestedPrefix.val.val < statementLeaves.length := by
    rw [← leaves_rel.length_eq]
    exact strict
  have statement_nonempty : statementProof ≠ [] :=
    strictSubproof_nonempty (emptyHash hash) (nodeHash hash) statementLeaves
      requestedPrefix.val.val positive statement_strict
  have lengths_eq : nodes.val.length = statementProof.length := by
    exact List.Forall₂.length_eq nodes_rel'
  have total_u64 : statementLeaves.length < 2 ^ 64 := by
    rw [← leaves_rel.length_eq]
    have bound := generatedLeaves.len.hBounds
    rcases System.Platform.numBits_eq with width | width <;>
      simp [UScalarTy.numBits, width] at bound ⊢ <;> omega
  have statement_within : statementProof.length ≤ 65 := by
    rw [subproof_length (emptyHash hash) (nodeHash hash) statementLeaves
      requestedPrefix.val.val positive statement_strict]
    exact consistencyLength_le_width (W := 64) total_u64
  have nodes_nonempty : nodes.val ≠ [] := by
    intro empty
    apply statement_nonempty
    exact List.length_eq_zero_iff.mp (by rw [← lengths_eq, empty]; rfl)
  have nodes_within : nodes.val.length ≤ 65 := by
    rw [lengths_eq]
    exact statement_within
  unfold
    tree.ConsistencyProof.Insts.CoreConvertTryFromVecSha256DigestProofError.try_from
  simp only [alloc.vec.Vec.into_boxed_slice, bind_tc_ok]
  rw [consistencyProof_tryFrom_accepts
    (⟨nodes.val, nodes.property⟩ : Slice Digest) nodes_nonempty nodes_within]
  simp only [WP.spec_ok]
  change List.Forall₂ DigestRel nodes.val
    (subproof (emptyHash hash) (nodeHash hash) statementLeaves
      requestedPrefix.val.val true)
  simpa [statementProof] using nodes_rel'

/-- Zero and non-increasing checkpoints retain their typed refusal. -/
theorem verifyConsistency_invalidSizeOrder (earlier later : tree.TreeHead)
    (proof : tree.ConsistencyProof)
    (invalid : earlier.size.val = 0 ∨ later.size.val ≤ earlier.size.val) :
    tree.verify_consistency earlier later proof =
      ok (.Err (.InvalidSizeOrder earlier.size later.size)) := by
  unfold tree.verify_consistency tree.TreeSize.get
  rcases invalid with zero | reversed
  · simp [zero]
  · by_cases zero : earlier.size.val = 0
    · simp [zero]
    · have not_lt : ¬earlier.size.val < later.size.val := by omega
      simp [zero, not_lt]

end TitaniaExtract

/-- info: 'TitaniaExtract.digestRel_values_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.digestRel_values_eq_iff

/-- info: 'TitaniaExtract.nodeHashRefinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.empty_digest,
 tree.node_hash] -/
#guard_msgs in
#print axioms TitaniaExtract.nodeHashRefinement

/-- info: 'TitaniaExtract.digestEq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.digestEq_spec

/-- info: 'TitaniaExtract.splitPoint_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.splitPoint_model

/-- info: 'TitaniaExtract.head_forall₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.head_forall₂

/-- info: 'TitaniaExtract.subproof_forall₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.subproof_forall₂

/-- info: 'TitaniaExtract.merkleTreeHash_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.empty_digest,
 tree.node_hash] -/
#guard_msgs in
#print axioms TitaniaExtract.merkleTreeHash_model

/-- info: 'TitaniaExtract.subproof_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.empty_digest,
 tree.node_hash] -/
#guard_msgs in
#print axioms TitaniaExtract.subproof_model

/-- info: 'TitaniaExtract.subproof_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.empty_digest,
 tree.node_hash] -/
#guard_msgs in
#print axioms TitaniaExtract.subproof_refines

/-- info: 'TitaniaExtract.treeHead_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.empty_digest,
 tree.node_hash] -/
#guard_msgs in
#print axioms TitaniaExtract.treeHead_refines

/-- info: 'TitaniaExtract.treeSizeFromLen_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.treeSizeFromLen_model

/-- info: 'TitaniaExtract.consistencyProof_invalidRange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.empty_digest,
 tree.node_hash] -/
#guard_msgs in
#print axioms TitaniaExtract.consistencyProof_invalidRange

/-- info: 'TitaniaExtract.consistencyProof_tryFrom_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.consistencyProof_tryFrom_empty

/-- info: 'TitaniaExtract.maxConsistencyProofNodes_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.maxConsistencyProofNodes_model

/-- info: 'TitaniaExtract.consistencyProof_tryFrom_tooMany' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.consistencyProof_tryFrom_tooMany

/-- info: 'TitaniaExtract.consistencyProof_tryFrom_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TitaniaExtract.consistencyProof_tryFrom_accepts

/-- info: 'TitaniaExtract.consistencyProof_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.empty_digest,
 tree.node_hash] -/
#guard_msgs in
#print axioms TitaniaExtract.consistencyProof_refines

/-- info: 'TitaniaExtract.verifyConsistency_invalidSizeOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms TitaniaExtract.verifyConsistency_invalidSizeOrder

/- The generated consistency verifier meets the kernel verifier.

   `tree.verify_consistency` is the extraction of Rust `verify_consistency`
   (`merci/titania/src/tree/mod.rs`). It refuses a zero or non-increasing size pair with
   `InvalidSizeOrder`, takes its seed from `prefix.is_power_of_two()` (the claimed
   earlier root at cursor 0, or `nodes[0]` at cursor 1), strips the shared
   trailing ones of `prefix - 1` from both registers, runs the loop of `Loop`, and
   then checks the cursor, the total register, and the two roots in that order.

   Over generated digests, `verifyConsistency_ok_iff_generated` states that the
   generated verifier returns `ok (Ok ())` exactly when the sizes are strict and the
   kernel `verify` accepts. `Transport` then moves this to statement digests along
   `TreeHeadRel` and `SliceRel`; the one hash premise is `NodeHashRefinement`. The
   conjunct `m < n` is the house policy for equal sizes: the generated callee
   refuses them, and `verify` accepts an empty proof between equal heads.

   The generated `ConsistencyProof` is a plain slice, so it drops the nonempty check
   of the Rust constructor. On an empty slice, at strict sizes whose prefix is not a
   power of two, the generated code fails at `nodes[0]`; on every other input it
   returns `ok`. -/
import Minerva.Verification.Titania.Loop
import Minerva.Verification.Titania.Transport
import MinervaOrder.HistoryTreeWidth

open Aeneas Aeneas.Std Result ControlFlow Error WP
open MinervaOrder.HistoryTree
open titania
open TitaniaExtract (Digest DigestRel SliceRel TreeHeadRel NodeHashRefinement)

namespace Minerva.Verification.Titania

private theorem isPowerOfTwo_iff_pow2 (m : ℕ) : m.isPowerOfTwo ↔ pow2 m := by
  rw [pow2_def]
  rfl

/-- Strict sizes reduce the kernel verifier to its two seed modes. -/
private theorem verify_strict {α : Type} (node : α → α → α) {m n : ℕ} {e l : α}
    {p : List α} (positive : m ≠ 0) (strict : m < n) :
    verify node m n e l p ↔
      if pow2 m then walkAccept node m n e l e p
      else match p with
        | [] => False
        | seed :: path => walkAccept node m n e l seed path := by
  unfold verify
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases power : pow2 m
  · simp only [if_pos power]
  · simp only [if_neg power]
    cases p <;> rfl

/-- The one failure of the generated verifier: an empty node slice, at strict
sizes whose prefix is not a power of two, reaches `nodes[0]`. In Rust this index
panics; the Rust `ConsistencyProof` constructor refuses an empty slice, so the
input exists only in the generated type. -/
theorem verifyConsistency_empty_fails (earlier later : tree.TreeHead)
    (proof : tree.ConsistencyProof)
    (positive : earlier.size.val ≠ 0) (strict : earlier.size.val < later.size.val)
    (notPow2 : ¬pow2 earlier.size.val) (empty : proof.val = []) :
    tree.verify_consistency earlier later proof = fail .arrayOutOfBounds := by
  unfold tree.verify_consistency tree.TreeSize.get
  have zero_ne : ¬earlier.size = 0#u64 := fun h => positive (by rw [h]; rfl)
  have not_ge : ¬earlier.size ≥ later.size := by scalar_tac
  simp only [bind_tc_ok, if_neg zero_ne, if_neg not_ge, tree.ConsistencyProof.nodes,
    TitaniaExtract.isPowerOfTwo_model]
  have dec : decide earlier.size.val.isPowerOfTwo = false := by
    simpa [isPowerOfTwo_iff_pow2] using notPow2
  rw [dec]
  simp only [Bool.false_eq_true, if_false]
  have index : Slice.index_usize proof 0#usize = fail .arrayOutOfBounds := by
    unfold Slice.index_usize
    simp [empty]
  rw [index]
  rfl

/-- Digest disequality as the generated code decides it. -/
private theorem digestNe_spec (left right : Digest) :
    core.cmp.PartialEq.ne.trait_default tree.Sha256Digest.Insts.CoreCmpPartialEqSha256Digest
      left right ⦃ b => b ↔ left ≠ right ⦄ := by
  apply core.cmp.PartialEq.ne.trait_default.spec
  apply WP.spec_mono (TitaniaExtract.digestEq_spec left right)
  intro b hb
  rw [hb]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The seed of either mode, with its cursor. -/
private theorem seed_spec (earlier : tree.TreeHead) (nodes : Slice Digest)
    (seeded : pow2 earlier.size.val ∨ nodes.val ≠ []) :
    (if decide earlier.size.val.isPowerOfTwo = true then ok (earlier.root, 0#usize)
     else do
       let sd ← Slice.index_usize nodes 0#usize
       ok (sd, 1#usize)) ⦃ r =>
      r.2.val ≤ nodes.length ∧
        (if pow2 earlier.size.val then r.1 = earlier.root ∧ r.2.val = 0
         else nodes.val = r.1 :: nodes.val.drop 1 ∧ r.2.val = 1) ⦄ := by
  by_cases power : pow2 earlier.size.val
  · have dec : decide earlier.size.val.isPowerOfTwo = true := by
      simpa [isPowerOfTwo_iff_pow2] using power
    simp only [dec, if_true, WP.spec_ok, if_pos power]
    refine ⟨?_, ?_⟩ <;> simp
  · have dec : decide earlier.size.val.isPowerOfTwo = false := by
      simpa [isPowerOfTwo_iff_pow2] using power
    have nonempty : nodes.val ≠ [] := seeded.resolve_left power
    have positive : 0 < nodes.length := by
      cases h : nodes.val with
      | nil => exact absurd h nonempty
      | cons _ _ => simp [Slice.length, h]
    simp only [dec, Bool.false_eq_true, if_false, if_neg power]
    step with (Slice.index_usize_spec nodes 0#usize (by simpa using positive)) as ⟨sd, sd_eq⟩
    refine ⟨?_, ?_, rfl⟩
    · show 1 ≤ nodes.length
      omega
    cases h : nodes.val with
    | nil => exact absurd h nonempty
    | cons head tail => simp [sd_eq, h]

/-- The generated verifier over generated digests, at the Rust type invariant
(the prefix is a power of two or the node slice is nonempty): it returns `ok`,
and its verdict is `Ok ()` exactly when the sizes are strict and the kernel
verifier accepts. The theorem does not identify the `Err` variant of a refusal.
The premise `node_eq` states that the opaque node hash succeeds. -/
theorem verifyConsistency_spec (node : Digest → Digest → Digest)
    (node_eq : ∀ left right, tree.node_hash left right = ok (node left right))
    (earlier later : tree.TreeHead) (proof : tree.ConsistencyProof)
    (seeded : pow2 earlier.size.val ∨ proof.val ≠ []) :
    tree.verify_consistency earlier later proof ⦃ result =>
      result = .Ok () ↔ earlier.size.val < later.size.val ∧
        verify node earlier.size.val later.size.val earlier.root later.root proof.val ⦄ := by
  by_cases invalid : earlier.size.val = 0 ∨ later.size.val ≤ earlier.size.val
  · rw [TitaniaExtract.verifyConsistency_invalidSizeOrder earlier later proof invalid,
      WP.spec_ok]
    constructor
    · intro refused
      cases refused
    · rintro ⟨lt, accepted⟩
      rcases invalid with zero | le
      · unfold verify at accepted
        rw [if_pos (Or.inl zero)] at accepted
        exact accepted.elim
      · omega
  · have positive : earlier.size.val ≠ 0 := by omega
    have strict : earlier.size.val < later.size.val := by omega
    unfold tree.verify_consistency tree.TreeSize.get
    have zero_ne : ¬earlier.size = 0#u64 := fun h => positive (by rw [h]; rfl)
    have not_ge : ¬earlier.size ≥ later.size := by scalar_tac
    simp only [bind_tc_ok, if_neg zero_ne, if_neg not_ge, tree.ConsistencyProof.nodes,
      TitaniaExtract.isPowerOfTwo_model]
    step with (seed_spec earlier proof seeded) as ⟨seed, cursor, cursor_bound, mode⟩
    step as ⟨prefixIndex, prefixIndex_val⟩
    step as ⟨totalIndex, totalIndex_val⟩
    obtain ⟨shared, shared_eq, shared_val⟩ := TitaniaExtract.trailingOnes_model prefixIndex
    have shared_bound : shared.val < 64 := by
      have width := trailingOnes_lt_width (W := 64) (x := prefixIndex.val) (by
        have := earlier.size.hBounds
        norm_num at this ⊢
        omega)
      omega
    rw [shared_eq, bind_tc_ok]
    step with (U64.ShiftRight_spec prefixIndex shared shared_bound) as ⟨f0, f0_val, _⟩
    step with (U64.ShiftRight_spec totalIndex shared shared_bound) as ⟨s0, s0_val, _⟩
    step with (verifyConsistencyLoop_spec node node_eq proof cursor seed seed f0 s0 cursor_bound)
      as ⟨finalCursor, fe, fl, total, exit⟩
    have rhs : (earlier.size.val < later.size.val ∧
        verify node earlier.size.val later.size.val earlier.root later.root proof.val) ↔
        walkAccept node earlier.size.val later.size.val earlier.root later.root seed
          (proof.val.drop cursor.val) := by
      rw [verify_strict node positive strict]
      simp only [strict, true_and]
      by_cases power : pow2 earlier.size.val
      · rw [if_pos power] at mode ⊢
        obtain ⟨seed_eq, cursor_zero⟩ := mode
        rw [cursor_zero, List.drop_zero, seed_eq]
      · rw [if_neg power] at mode ⊢
        obtain ⟨split, cursor_one⟩ := mode
        rw [cursor_one]
        cases h : proof.val with
        | nil => rw [h] at split; exact absurd split (by simp)
        | cons head tail =>
            rw [h] at split
            simp only [List.drop_succ_cons, List.drop_zero, List.cons.injEq] at split
            obtain ⟨head_eq, -⟩ := split
            simp only [List.drop_succ_cons, List.drop_zero, head_eq]
    have hf0 : f0.val = (earlier.size.val - 1) / 2 ^ trailingOnes (earlier.size.val - 1) := by
      rw [f0_val, shared_val, prefixIndex_val, Nat.shiftRight_eq_div_pow]
    have hs0 : s0.val = (later.size.val - 1) / 2 ^ trailingOnes (earlier.size.val - 1) := by
      rw [s0_val, shared_val, prefixIndex_val, totalIndex_val, Nat.shiftRight_eq_div_pow]
    rw [hf0, hs0] at exit
    unfold walkAccept at rhs
    generalize runWalk node (seed, seed)
      ((earlier.size.val - 1) / 2 ^ trailingOnes (earlier.size.val - 1))
      ((later.size.val - 1) / 2 ^ trailingOnes (earlier.size.val - 1))
      (proof.val.drop cursor.val) = target at exit rhs
    rcases target with _ | ⟨a, b, f, t⟩
    · have short : (finalCursor != Slice.len proof) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h
        have := congrArg UScalar.val h
        simp only [Slice.len_val] at this
        simp only [LoopExit] at exit
        omega
      rw [if_pos short, WP.spec_ok, rhs]
      simp
    · simp only [LoopExit] at exit
      obtain ⟨cursor_eq, fe_eq, fl_eq, total_eq⟩ := exit
      have full : ¬(finalCursor != Slice.len proof) = true := by
        simp only [bne_iff_ne, ne_eq, not_not]
        apply UScalar.eq_of_val_eq
        rw [Slice.len_val, cursor_eq]
      rw [if_neg full]
      by_cases exhausted : t = 0
      · have zero : ¬(total != 0#u64) = true := by
          simp only [bne_iff_ne, ne_eq, not_not]
          apply UScalar.eq_of_val_eq
          rw [total_eq, exhausted]
          rfl
        rw [if_neg zero]
        step with (digestNe_spec fe earlier.root) as ⟨b1, b1_iff⟩
        by_cases earlier_eq : fe = earlier.root
        · have b1_false : ¬b1 = true := fun h => (b1_iff.mp h) earlier_eq
          rw [if_neg b1_false]
          step with (digestNe_spec fl later.root) as ⟨b2, b2_iff⟩
          by_cases later_eq : fl = later.root
          · have b2_false : ¬b2 = true := fun h => (b2_iff.mp h) later_eq
            rw [if_neg b2_false, WP.spec_ok, rhs]
            exact ⟨fun _ => ⟨a, b, f, by rw [exhausted], fe_eq ▸ earlier_eq,
              fl_eq ▸ later_eq⟩, fun _ => rfl⟩
          · have b2_true : b2 = true := b2_iff.mpr later_eq
            rw [if_pos b2_true, WP.spec_ok, rhs]
            refine ⟨fun h => (by cases h), fun ⟨ce, cl, final, hsome, _, hcl⟩ => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hsome
            exact (later_eq (fl_eq.trans (hsome.2.1.trans hcl))).elim
        · have b1_true : b1 = true := b1_iff.mpr earlier_eq
          rw [if_pos b1_true, WP.spec_ok, rhs]
          refine ⟨fun h => (by cases h), fun ⟨ce, cl, final, hsome, hce, _⟩ => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hsome
          exact (earlier_eq (fe_eq.trans (hsome.1.trans hce))).elim
      · have nonzero : (total != 0#u64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro h
          apply exhausted
          rw [← total_eq, h]
          rfl
        rw [if_pos nonzero, WP.spec_ok, rhs]
        refine ⟨fun h => (by cases h), fun ⟨ce, cl, final, hsome, _, _⟩ => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        exact (exhausted hsome.2.2.2).elim

/-- Totality: the generated verifier returns `ok` on every input outside the
class of `verifyConsistency_empty_fails`, that is, when the sizes are not strict,
the prefix is a power of two, or the node slice is nonempty. Each Rust
`ConsistencyProof` is nonempty. -/
theorem verifyConsistency_total (node : Digest → Digest → Digest)
    (node_eq : ∀ left right, tree.node_hash left right = ok (node left right))
    (earlier later : tree.TreeHead) (proof : tree.ConsistencyProof)
    (covered : earlier.size.val = 0 ∨ later.size.val ≤ earlier.size.val ∨
      pow2 earlier.size.val ∨ proof.val ≠ []) :
    ∃ result, tree.verify_consistency earlier later proof = ok result := by
  by_cases invalid : earlier.size.val = 0 ∨ later.size.val ≤ earlier.size.val
  · exact ⟨_, TitaniaExtract.verifyConsistency_invalidSizeOrder earlier later proof invalid⟩
  · have seeded : pow2 earlier.size.val ∨ proof.val ≠ [] := by
      rcases covered with zero | le | power | nonempty
      · exact absurd (Or.inl zero) invalid
      · exact absurd (Or.inr le) invalid
      · exact Or.inl power
      · exact Or.inr nonempty
    obtain ⟨result, result_eq, _⟩ :=
      WP.spec_imp_exists (verifyConsistency_spec node node_eq earlier later proof seeded)
    exact ⟨result, result_eq⟩

/-- Every generated input: the generated verifier returns `ok (Ok ())` exactly
when the sizes are strict and the kernel verifier accepts over generated
digests. The premise `node_eq` states that the opaque node hash succeeds. -/
theorem verifyConsistency_ok_iff_generated (node : Digest → Digest → Digest)
    (node_eq : ∀ left right, tree.node_hash left right = ok (node left right))
    (earlier later : tree.TreeHead) (proof : tree.ConsistencyProof) :
    tree.verify_consistency earlier later proof = ok (.Ok ()) ↔
      earlier.size.val < later.size.val ∧
        verify node earlier.size.val later.size.val earlier.root later.root proof.val := by
  by_cases seeded : pow2 earlier.size.val ∨ proof.val ≠ []
  · obtain ⟨result, result_eq, result_iff⟩ :=
      WP.spec_imp_exists (verifyConsistency_spec node node_eq earlier later proof seeded)
    rw [result_eq, ← result_iff]
    exact ⟨fun h => by injection h, fun h => by rw [h]⟩
  · have notPow2 : ¬pow2 earlier.size.val := fun h => seeded (Or.inl h)
    have empty : proof.val = [] := by
      by_contra h
      exact seeded (Or.inr h)
    by_cases invalid : earlier.size.val = 0 ∨ later.size.val ≤ earlier.size.val
    · rw [TitaniaExtract.verifyConsistency_invalidSizeOrder earlier later proof invalid]
      constructor
      · intro h
        injection h with h
        cases h
      · rintro ⟨lt, accepted⟩
        rcases invalid with zero | le
        · unfold verify at accepted
          rw [if_pos (Or.inl zero)] at accepted
          exact accepted.elim
        · omega
    · have positive : earlier.size.val ≠ 0 := by omega
      have strict : earlier.size.val < later.size.val := by omega
      rw [verifyConsistency_empty_fails earlier later proof positive strict notPow2 empty]
      constructor
      · intro h
        cases h
      · rintro ⟨_, accepted⟩
        rw [verify_strict node positive strict, if_neg notPow2, empty] at accepted
        exact (accepted : False).elim

private theorem digestRel_eq_iff {first second : Digest} {first' second' : Digest32}
    (first_rel : DigestRel first first') (second_rel : DigestRel second second') :
    first = second ↔ first' = second' := by
  rw [← TitaniaExtract.digestRel_values_eq_iff first_rel second_rel]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- B, the acceptance transfer. For every generated input, the generated
verifier returns `ok (Ok ())` exactly when the sizes are strict and the
byte-level kernel verifier accepts the related heads and proof. Premises: each
head is related to its statement root and leaf count by `TreeHeadRel`, the
proof slice to the statement proof by `SliceRel`, and the opaque node hash
refines `nodeHash hash` (`NodeHashRefinement`). Both seed modes and every refusal
are covered; the conjunct `m < n` is the house policy for equal sizes. -/
theorem verifyConsistency_ok_iff (hash : Bytes → Digest32)
    (refinement : NodeHashRefinement hash)
    (earlier later : tree.TreeHead) (proof : tree.ConsistencyProof)
    {m n : ℕ} {earlierRoot laterRoot : Digest32} {proof' : List Digest32}
    (earlier_rel : TreeHeadRel earlier earlierRoot m)
    (later_rel : TreeHeadRel later laterRoot n)
    (proof_rel : SliceRel proof proof') :
    tree.verify_consistency earlier later proof = ok (.Ok ()) ↔
      m < n ∧ verify (nodeHash hash) m n earlierRoot laterRoot proof' := by
  obtain ⟨m_eq, earlier_root⟩ := earlier_rel
  obtain ⟨n_eq, later_root⟩ := later_rel
  subst m_eq n_eq
  rw [verifyConsistency_ok_iff_generated refinement.node refinement.node_eq,
    verify_rel DigestRel refinement.node (nodeHash hash) refinement.node_rel
      digestRel_eq_iff earlier_root later_root proof_rel]

/-- At the Rust type invariant (a nonempty node slice) the conjunct `m < n` is
implied: generated acceptance is kernel acceptance. -/
theorem verifyConsistency_ok_iff_of_nonempty (hash : Bytes → Digest32)
    (refinement : NodeHashRefinement hash)
    (earlier later : tree.TreeHead) (proof : tree.ConsistencyProof)
    {m n : ℕ} {earlierRoot laterRoot : Digest32} {proof' : List Digest32}
    (earlier_rel : TreeHeadRel earlier earlierRoot m)
    (later_rel : TreeHeadRel later laterRoot n)
    (proof_rel : SliceRel proof proof') (nonempty : proof.val ≠ []) :
    tree.verify_consistency earlier later proof = ok (.Ok ()) ↔
      verify (nodeHash hash) m n earlierRoot laterRoot proof' := by
  rw [verifyConsistency_ok_iff hash refinement earlier later proof earlier_rel later_rel
    proof_rel]
  refine ⟨fun h => h.2, fun accepted => ⟨?_, accepted⟩⟩
  unfold verify at accepted
  by_cases guard : m = 0 ∨ n < m
  · rw [if_pos guard] at accepted
    exact accepted.elim
  · rw [if_neg guard] at accepted
    by_cases equal : m = n
    · rw [if_pos equal] at accepted
      have : proof.val = [] := by
        have := proof_rel.length_eq
        rw [accepted.1] at this
        exact List.length_eq_zero_iff.mp this
      exact absurd this nonempty
    · omega

/-- Acceptance at generated code gives the strict sizes `1 ≤ m < n`, the size
premises of `verify_strict_generated_agreement`. No hash premise is needed. -/
theorem verifyConsistency_ok_strict (earlier later : tree.TreeHead)
    (proof : tree.ConsistencyProof)
    (accepted : tree.verify_consistency earlier later proof = ok (.Ok ())) :
    1 ≤ earlier.size.val ∧ earlier.size.val < later.size.val := by
  by_cases invalid : earlier.size.val = 0 ∨ later.size.val ≤ earlier.size.val
  · rw [TitaniaExtract.verifyConsistency_invalidSizeOrder earlier later proof invalid]
      at accepted
    injection accepted with h
    cases h
  · omega

/-- Exact length: at strict sizes `1 ≤ m < n`, a proof whose length differs from
`consistencyLength m n` is refused, for every digest value of the heads and
nodes. In Rust the refusal is `MalformedProof` or a root mismatch. -/
theorem verifyConsistency_wrong_length (hash : Bytes → Digest32)
    (refinement : NodeHashRefinement hash)
    (earlier later : tree.TreeHead) (proof : tree.ConsistencyProof)
    {m n : ℕ} {earlierRoot laterRoot : Digest32} {proof' : List Digest32}
    (earlier_rel : TreeHeadRel earlier earlierRoot m)
    (later_rel : TreeHeadRel later laterRoot n)
    (proof_rel : SliceRel proof proof')
    (positive : 1 ≤ m) (strict : m < n) (wrong : proof'.length ≠ consistencyLength m n) :
    tree.verify_consistency earlier later proof ≠ ok (.Ok ()) := fun accepted =>
  verify_wrong_length (nodeHash hash) earlierRoot laterRoot proof' positive strict wrong
    ((verifyConsistency_ok_iff hash refinement earlier later proof earlier_rel later_rel
      proof_rel).mp accepted).2

/-- Equal sizes: the generated callee returns `InvalidSizeOrder`, for every proof
and both roots, where `verify` accepts an empty proof between equal heads. The
equal-size clause belongs to the caller. -/
theorem verifyConsistency_equal_refuses (earlier later : tree.TreeHead)
    (proof : tree.ConsistencyProof) (equal : earlier.size.val = later.size.val) :
    tree.verify_consistency earlier later proof =
      ok (.Err (.InvalidSizeOrder earlier.size later.size)) :=
  TitaniaExtract.verifyConsistency_invalidSizeOrder earlier later proof (Or.inr equal.ge)

/-- The machine-width reading. `machineVerify` over the 64-bit size registers
(`UScalar.bv`) agrees with `verify` by `machineVerify_iff`, which has no side
condition. -/
theorem verifyConsistency_ok_iff_machine (hash : Bytes → Digest32)
    (refinement : NodeHashRefinement hash)
    (earlier later : tree.TreeHead) (proof : tree.ConsistencyProof)
    {earlierRoot laterRoot : Digest32} {proof' : List Digest32}
    (earlier_rel : TreeHeadRel earlier earlierRoot earlier.size.val)
    (later_rel : TreeHeadRel later laterRoot later.size.val)
    (proof_rel : SliceRel proof proof') :
    tree.verify_consistency earlier later proof = ok (.Ok ()) ↔
      earlier.size.val < later.size.val ∧
        machineVerify (nodeHash hash) earlier.size.bv later.size.bv earlierRoot laterRoot
          proof' := by
  rw [machineVerify_iff]
  exact verifyConsistency_ok_iff hash refinement earlier later proof earlier_rel later_rel
    proof_rel

end Minerva.Verification.Titania

/-- info: 'Minerva.Verification.Titania.verifyConsistency_empty_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verifyConsistency_empty_fails

/-- info: 'Minerva.Verification.Titania.verifyConsistency_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verifyConsistency_spec

/-- info: 'Minerva.Verification.Titania.verifyConsistency_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verifyConsistency_total

/-- info: 'Minerva.Verification.Titania.verifyConsistency_ok_iff_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verifyConsistency_ok_iff_generated

/-- info: 'Minerva.Verification.Titania.verifyConsistency_ok_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verifyConsistency_ok_iff

/-- info: 'Minerva.Verification.Titania.verifyConsistency_ok_iff_of_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verifyConsistency_ok_iff_of_nonempty

/-- info: 'Minerva.Verification.Titania.verifyConsistency_ok_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verifyConsistency_ok_strict

/-- info: 'Minerva.Verification.Titania.verifyConsistency_wrong_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verifyConsistency_wrong_length

/-- info: 'Minerva.Verification.Titania.verifyConsistency_equal_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verifyConsistency_equal_refuses

/-- info: 'Minerva.Verification.Titania.verifyConsistency_ok_iff_machine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 tree.node_hash] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verifyConsistency_ok_iff_machine

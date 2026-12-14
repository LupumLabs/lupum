/-
The RFC 9162 inclusion-proof pair for the history-tree profile.

`inclusionPath` is the generator `PATH(i, D[0:n])` of RFC 9162 Section
2.1.3.1 over the abstract node function. It mirrors `inclusion_path` in
Titania's tree module. `verifyInclusion` is the shipped `verify_inclusion`.
It is the second accumulator of `runWalk`, started from `(leaf, leaf)` at
`(i, n - 1)` with no trailing-ones strip. Thus the inclusion loop is the
later-accumulator half of the consistency walk. `inclusionLoop` is a direct
transcription of the shipped loop with its inner `while` (`alignEven`).
`verifyInclusion_iff_loop` shows that the two forms accept the same inputs.

The only new structural lemma is `inclusionShape_eq_walkShape`: the PATH
intervals are the intervals of `walkShape n 0 i (n - 1)`. The kernel then
gives the rest. Completeness comes from `runWalk_shape` at `m = i + 1` and
`ℓ = 0`. The exact length comes from `runWalk_final_zero_length`. The verifier
refuses a proof of any other length, an index at or above the size, and a
nonempty proof in a one-leaf tree. Anchoring comes from
`runWalk_new_accumulator`. Agreement or collision comes from `compareNewFold`
on the plan `walkPlanFrom` at `(i, n - 1)`. `explainInclusion` adds the leaf
branch at the byte layer through `leafInput_injective`.
`inclusionPlan_injective` shows that the plan of `(i, n)` fixes the position.
No hash property enters that lemma.

The controls use a list-join node, so each head is the list of the leaves that
it covers. They decide the RFC 9162 Section 2.1.5 paths of the shipped test
`rfc_seven_leaf_inclusion_paths_match`, the agreement of the transcription on
one path, each refusal, and the separation of two plans. A constant node
function accepts a forged path, and the comparison locates its collision. At
the byte layer, a constant hash reaches each branch of `explainInclusion`.

The hash stays opaque. The model walks ℕ, not 64-bit registers. The
refinement of the shipped Rust function is a separate correspondence boundary
(rulings R-112 and R-133). This module extends the existing `HistoryTree`
family and adds no new family to the flat `MinervaOrder` tree.
-/
import MinervaOrder.HistoryTreeTaggedBinding
import MinervaOrder.HistoryTreeVerifierAdapter

namespace MinervaOrder.HistoryTree

variable {α : Type*} (ε : α) (node : α → α → α)

/-! ## The generator and its shape -/

/-- The inclusion path `PATH(i, D[0:n])` of RFC 9162 Section 2.1.3.1, with
`n = l.length`. Let `k` be the largest power of two less than `n`. If `i < k`,
the path is `PATH(i, D[0:k])` followed by the head of `D[k:n]`. If not, the
path is `PATH(i - k, D[k:n])` followed by the head of `D[0:k]`. Mirrors
`inclusion_path`. A list of length at most one gives the empty path. The
shipped `inclusion_proof` refuses an empty list and an index outside the list
before it recurses. -/
def inclusionPath (l : List α) (i : ℕ) : List α :=
  if _ : l.length ≤ 1 then []
  else if i < splitCount l.length then
    inclusionPath (l.take (splitCount l.length)) i ++ [head ε node (l.drop (splitCount l.length))]
  else
    inclusionPath (l.drop (splitCount l.length)) (i - splitCount l.length) ++
      [head ε node (l.take (splitCount l.length))]
termination_by l.length
decreasing_by
  · have h1 := splitCount_lt (size := l.length) (by omega)
    simp only [List.length_take]
    omega
  · have h2 := splitCount_pos l.length
    simp only [List.length_drop]
    omega

theorem inclusionPath_base {l : List α} {i : ℕ} (h : l.length ≤ 1) :
    inclusionPath ε node l i = [] := by
  rw [inclusionPath, dif_pos h]

theorem inclusionPath_left {l : List α} {i : ℕ} (h1 : ¬l.length ≤ 1)
    (h2 : i < splitCount l.length) :
    inclusionPath ε node l i =
      inclusionPath ε node (l.take (splitCount l.length)) i ++
        [head ε node (l.drop (splitCount l.length))] := by
  rw [inclusionPath, dif_neg h1, if_pos h2]

theorem inclusionPath_right {l : List α} {i : ℕ} (h1 : ¬l.length ≤ 1)
    (h2 : ¬i < splitCount l.length) :
    inclusionPath ε node l i =
      inclusionPath ε node (l.drop (splitCount l.length)) (i - splitCount l.length) ++
        [head ε node (l.take (splitCount l.length))] := by
  rw [inclusionPath, dif_neg h1, if_neg h2]

/-- The generator's shape: the leaf intervals that `inclusionPath` emits, in
emission order, over the global interval `[lo, hi)` for the global index `i`.
The guard mirrors `inclusionPath` under `segment`. -/
def inclusionShape (lo hi i : ℕ) : List (ℕ × ℕ) :=
  if _ : hi - lo ≤ 1 then []
  else if i < lo + splitCount (hi - lo) then
    inclusionShape lo (lo + splitCount (hi - lo)) i ++ [(lo + splitCount (hi - lo), hi)]
  else
    inclusionShape (lo + splitCount (hi - lo)) hi i ++ [(lo, lo + splitCount (hi - lo))]
termination_by hi - lo
decreasing_by
  · have h1 := splitCount_lt (size := hi - lo) (by omega)
    omega
  · have h2 := splitCount_pos (hi - lo)
    omega

theorem inclusionShape_base {lo hi i : ℕ} (h : hi - lo ≤ 1) : inclusionShape lo hi i = [] := by
  rw [inclusionShape, dif_pos h]

theorem inclusionShape_left {lo hi i : ℕ} (h1 : ¬hi - lo ≤ 1)
    (h2 : i < lo + splitCount (hi - lo)) :
    inclusionShape lo hi i =
      inclusionShape lo (lo + splitCount (hi - lo)) i ++ [(lo + splitCount (hi - lo), hi)] := by
  rw [inclusionShape, dif_neg h1, if_pos h2]

theorem inclusionShape_right {lo hi i : ℕ} (h1 : ¬hi - lo ≤ 1)
    (h2 : ¬i < lo + splitCount (hi - lo)) :
    inclusionShape lo hi i =
      inclusionShape (lo + splitCount (hi - lo)) hi i ++ [(lo, lo + splitCount (hi - lo))] := by
  rw [inclusionShape, dif_neg h1, if_neg h2]

/-- The generator's shape is translation invariant. -/
theorem inclusionShape_shift (c lo hi i : ℕ) :
    inclusionShape (c + lo) (c + hi) (c + i) = shiftShape c (inclusionShape lo hi i) := by
  have hwidth : (c + hi) - (c + lo) = hi - lo := by omega
  by_cases hbase : hi - lo ≤ 1
  · rw [inclusionShape_base (by omega), inclusionShape_base hbase, shiftShape_nil]
  · have hk := splitCount_pos (hi - lo)
    have hk2 := splitCount_lt (size := hi - lo) (by omega)
    have hmid : c + lo + splitCount (hi - lo) = c + (lo + splitCount (hi - lo)) := by omega
    by_cases hbranch : i < lo + splitCount (hi - lo)
    · rw [inclusionShape_left (lo := c + lo) (hi := c + hi) (by omega) (by rw [hwidth]; omega),
        inclusionShape_left hbase hbranch, hwidth, hmid,
        inclusionShape_shift c lo (lo + splitCount (hi - lo)) i]
      simp
    · rw [inclusionShape_right (lo := c + lo) (hi := c + hi) (by omega) (by rw [hwidth]; omega),
        inclusionShape_right hbase hbranch, hwidth, hmid,
        inclusionShape_shift c (lo + splitCount (hi - lo)) hi i]
      simp
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- For `lo ≤ i` and `hi ≤ l.length`, `inclusionPath` over the segment
`[lo, hi)` at the local index `i - lo` emits exactly the heads of the shape
intervals. -/
theorem inclusionPath_eq_shape_heads (l : List α) (lo hi i : ℕ) (hlo : lo ≤ i)
    (hhi : hi ≤ l.length) :
    inclusionPath ε node (segment l lo hi) (i - lo) =
      (inclusionShape lo hi i).map fun p => head ε node (segment l p.1 p.2) := by
  have hlen : (segment l lo hi).length = hi - lo := segment_length hhi
  by_cases hbase : hi - lo ≤ 1
  · rw [inclusionPath_base ε node (by omega), inclusionShape_base hbase, List.map_nil]
  · have hk := splitCount_pos (hi - lo)
    have hk2 := splitCount_lt (size := hi - lo) (by omega)
    have htake : (segment l lo hi).take (splitCount (hi - lo)) =
        segment l lo (lo + splitCount (hi - lo)) := by
      unfold segment
      rw [List.take_take]
      congr 1
      omega
    have hdrop : (segment l lo hi).drop (splitCount (hi - lo)) =
        segment l (lo + splitCount (hi - lo)) hi := by
      unfold segment
      rw [List.drop_take, List.drop_drop]
      congr 1
      omega
    by_cases hbranch : i < lo + splitCount (hi - lo)
    · rw [inclusionPath_left ε node (by omega) (by rw [hlen]; omega),
        inclusionShape_left hbase hbranch, hlen, htake, hdrop,
        inclusionPath_eq_shape_heads l lo (lo + splitCount (hi - lo)) i hlo (by omega),
        List.map_append]
      simp
    · rw [inclusionPath_right ε node (by omega) (by rw [hlen]; omega),
        inclusionShape_right hbase hbranch, hlen, htake, hdrop]
      have hi' : i - lo - splitCount (hi - lo) = i - (lo + splitCount (hi - lo)) := by omega
      rw [hi',
        inclusionPath_eq_shape_heads l (lo + splitCount (hi - lo)) hi i (by omega) hhi,
        List.map_append]
      simp
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- The top-level form: a generated path is the heads of its shape. -/
theorem inclusionPath_eq_map (l : List α) (i : ℕ) :
    inclusionPath ε node l i =
      (inclusionShape 0 l.length i).map fun p => head ε node (segment l p.1 p.2) := by
  have h := inclusionPath_eq_shape_heads ε node l 0 l.length i (by omega) (by omega)
  rwa [segment_all, Nat.sub_zero] at h

/-- The structural lemma-C. For `i < n`, the PATH intervals are the
intervals of the verifier walk at level `0` from `(i, n - 1)`. The proof is a
strong recursion on `n` through the kernel lifts `walkShape_split_extend` and
`walkShape_top_extend`. The audit found the same equation for every
`n ≤ 256`. -/
theorem inclusionShape_eq_walkShape (n i : ℕ) (inRange : i < n) :
    inclusionShape 0 n i = walkShape n 0 i (n - 1) := by
  by_cases hsmall : n ≤ 1
  · have hn : n = 1 := by omega
    have hi : i = 0 := by omega
    subst hn hi
    rw [inclusionShape_base (by omega), walkShape_zero]
  · have hq1 : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
    have hq2 : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (n - 1)
    have hp2 : (2 : ℕ) ^ (Nat.log 2 (n - 1) + 1) = 2 * 2 ^ Nat.log 2 (n - 1) := by
      rw [pow_succ]; ring
    have hsplitn : splitCount (n - 0) = 2 ^ Nat.log 2 (n - 1) := by
      rw [Nat.sub_zero]; rfl
    have hguard : ¬n - 0 ≤ 1 := by omega
    have hdiv : ∀ x : ℕ, x / 2 ^ 0 = x := fun x => by rw [pow_zero, Nat.div_one]
    by_cases hbranch : i < 2 ^ Nat.log 2 (n - 1)
    · -- the leaf is in the complete left subtree
      rw [inclusionShape_left hguard (by rw [hsplitn]; omega), hsplitn, Nat.zero_add,
        inclusionShape_eq_walkShape (2 ^ Nat.log 2 (n - 1)) i hbranch]
      have hlift := walkShape_split_extend (Nat.log 2 (n - 1)) n (i + 1) 0 (by omega)
        (by omega) (by omega) (by omega) (by omega)
      rw [Nat.add_sub_cancel, hdiv, hdiv, hdiv] at hlift
      exact hlift.symm
    · -- the leaf is in the right subtree
      have hshift : inclusionShape (2 ^ Nat.log 2 (n - 1)) n i =
          shiftShape (2 ^ Nat.log 2 (n - 1))
            (inclusionShape 0 (n - 2 ^ Nat.log 2 (n - 1)) (i - 2 ^ Nat.log 2 (n - 1))) := by
        have h := inclusionShape_shift (2 ^ Nat.log 2 (n - 1)) 0
          (n - 2 ^ Nat.log 2 (n - 1)) (i - 2 ^ Nat.log 2 (n - 1))
        have hn : 2 ^ Nat.log 2 (n - 1) + (n - 2 ^ Nat.log 2 (n - 1)) = n := by omega
        have hi : 2 ^ Nat.log 2 (n - 1) + (i - 2 ^ Nat.log 2 (n - 1)) = i := by omega
        rwa [Nat.add_zero, hn, hi] at h
      rw [inclusionShape_right hguard (by rw [hsplitn]; omega), hsplitn, Nat.zero_add, hshift,
        inclusionShape_eq_walkShape (n - 2 ^ Nat.log 2 (n - 1)) (i - 2 ^ Nat.log 2 (n - 1))
          (by omega)]
      have hlift := walkShape_top_extend (Nat.log 2 (n - 1)) (n - 2 ^ Nat.log 2 (n - 1))
        (i - 2 ^ Nat.log 2 (n - 1) + 1) 0 (by omega) (by omega) (by omega) (by omega)
      have hn : 2 ^ Nat.log 2 (n - 1) + (n - 2 ^ Nat.log 2 (n - 1)) = n := by omega
      have hf : 2 ^ Nat.log 2 (n - 1) + (i - 2 ^ Nat.log 2 (n - 1)) = i := by omega
      have hs : 2 ^ Nat.log 2 (n - 1) + (n - 2 ^ Nat.log 2 (n - 1) - 1) = n - 1 := by omega
      rw [Nat.sub_zero, Nat.add_sub_cancel, hdiv, hdiv, hn, hf, hs] at hlift
      exact hlift.symm
termination_by n
decreasing_by
  · omega
  · omega

/-! ## The verifier, completeness, and the exact length -/

/-- A one-leaf interval has that leaf as its head. -/
theorem head_segment_single (l : List α) (i : ℕ) (inRange : i < l.length) :
    head ε node (segment l i (i + 1)) = l[i] := by
  have single : segment l i (i + 1) = [l[i]] := by
    unfold segment
    rw [Nat.add_sub_cancel_left, List.drop_eq_getElem_cons inRange]
    rfl
  rw [single, head_le_one ε node (by simp)]
  rfl

/-- The fold invariant at the generated path. From `(l[i], l[i])` at
`(i, l.length - 1)`, the walk consumes `inclusionPath`, exhausts the total
counter, and lands the second accumulator on the root. The first accumulator
lands on the head of the prefix `[0, i + 1)`, and the index pair ends at
`(0, 0)`. This is `runWalk_shape` at
`m = i + 1` and `ℓ = 0`. -/
theorem runWalk_inclusionPath (l : List α) (i : ℕ) (inRange : i < l.length) :
    runWalk node (l[i], l[i]) i (l.length - 1) (inclusionPath ε node l i) =
      some (head ε node (l.take (i + 1)), head ε node l, 0, 0) := by
  have hcore := runWalk_shape ε node l (i + 1) (by omega) (by omega) 0 i (l.length - 1)
    (by rw [Nat.add_sub_cancel, pow_zero, Nat.div_one]) (by rw [pow_zero, Nat.div_one])
  simp only [pow_zero, Nat.mul_one] at hcore
  rw [min_eq_left (by omega), head_segment_single ε node l i inRange] at hcore
  rw [inclusionPath_eq_map, inclusionShape_eq_walkShape l.length i inRange]
  exact hcore

/-- The shipped `verify_inclusion`, RFC 9162 Section 2.1.3.2. The claim is the
leaf digest `leaf` at index `i` in a tree of `n` leaves with root `root`. The
model runs `runWalk` from `(leaf, leaf)` at `(i, n - 1)` and reads the second
accumulator. Each clause matches shipped code:

* `index >= size` refuses: the conjunct `i < n`.
* `leaf_index = index`, `last_index = size - 1`, `root = leaf`: the start state.
* `last_index == 0` before a sibling refuses: the `s = 0` arm of `runWalk`.
* `leaf_index & 1 == 1 || leaf_index == last_index` selects the arm that hashes
  `node sibling root`. The inner `while` shifts both indices while the leaf
  index is nonzero and even. This is a shift by `trailingZeros`
  (`alignEven_eq`).
* Any other index selects the arm that hashes `node root sibling`.
* After each sibling, both indices shift right by one: `/ 2`.
* `last_index != 0` after the loop refuses: the final counter `0`.
* `root != head.root()` refuses: the second accumulator must be `root`.

The shipped code has no separate length check. A proof that is too long meets
`last_index == 0`, and a proof that is too short ends with `last_index != 0`
(`verifyInclusion_wrong_length`). The first accumulator is the earlier
accumulator of the consistency walk; the shipped code does not keep it. -/
def verifyInclusion (i n : ℕ) (leaf root : α) (proof : List α) : Prop :=
  i < n ∧ ∃ climbedPrefix finalIndex,
    runWalk node (leaf, leaf) i (n - 1) proof = some (climbedPrefix, root, finalIndex, 0)

/-- Completeness: the verifier accepts every generated inclusion path, for
every leaf list, every index in range, and every node function. -/
theorem verifyInclusion_inclusionPath (l : List α) (i : ℕ) (inRange : i < l.length) :
    verifyInclusion node i l.length l[i] (head ε node l) (inclusionPath ε node l i) :=
  ⟨inRange, _, _, runWalk_inclusionPath ε node l i inRange⟩

/-- Acceptance forces the exact proof length `walkLen i (n - 1)`. Control flow
reads only the index pair, never a digest. -/
theorem verifyInclusion_length {i n : ℕ} {leaf root : α} {proof : List α}
    (accepted : verifyInclusion node i n leaf root proof) :
    proof.length = walkLen i (n - 1) := by
  obtain ⟨_, climbedPrefix, finalIndex, hrun⟩ := accepted
  exact runWalk_final_zero_length node proof _ _ _ _ _ _ hrun

/-- The wrong-length refusal: for all digests and all claimed roots, a proof
with a length other than `walkLen i (n - 1)` is refused. Truncation and
padding are instances. No hash assumption is used. -/
theorem verifyInclusion_wrong_length {i n : ℕ} (leaf root : α) (proof : List α)
    (wrongLength : proof.length ≠ walkLen i (n - 1)) :
    ¬verifyInclusion node i n leaf root proof :=
  fun accepted => wrongLength (verifyInclusion_length node accepted)

/-- An index at or above the size is refused, for every proof. -/
theorem verifyInclusion_out_of_range {i n : ℕ} (leaf root : α) (proof : List α)
    (outside : n ≤ i) : ¬verifyInclusion node i n leaf root proof :=
  fun accepted => absurd accepted.1 (by omega)

/-- For `i < l.length`, the generated path has exactly the walk-determined
length. -/
theorem inclusionPath_length (l : List α) (i : ℕ) (inRange : i < l.length) :
    (inclusionPath ε node l i).length = walkLen i (l.length - 1) :=
  verifyInclusion_length node (verifyInclusion_inclusionPath ε node l i inRange)

/-- In a one-leaf tree the verifier accepts exactly the empty proof, and only
when the leaf digest is the root. -/
theorem verifyInclusion_one (leaf root : α) (proof : List α) :
    verifyInclusion node 0 1 leaf root proof ↔ proof = [] ∧ leaf = root := by
  constructor
  · rintro ⟨_, climbedPrefix, finalIndex, hrun⟩
    cases proof with
    | nil =>
      rw [runWalk_nil] at hrun
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      exact ⟨rfl, hrun.2.1⟩
    | cons sibling rest =>
      rw [runWalk_cons, if_pos (by omega)] at hrun
      exact absurd hrun (by simp)
  · rintro ⟨rfl, rfl⟩
    exact ⟨by omega, leaf, 0, rfl⟩

/-! ## The shipped loop, line by line -/

/-- The inner `while` of `verify_inclusion`: shift both indices right while the
leaf index is nonzero and even. -/
def alignEven (f s : ℕ) : ℕ × ℕ :=
  if h : f ≠ 0 ∧ f % 2 = 0 then alignEven (f / 2) (s / 2) else (f, s)
termination_by f
decreasing_by
  have hf := h.1
  omega

/-- The inner `while` is a shift by the trailing zeros of the leaf index. For
an odd or zero index it does nothing. -/
theorem alignEven_eq (f s : ℕ) :
    alignEven f s = (f / 2 ^ trailingZeros f, s / 2 ^ trailingZeros f) := by
  induction f using Nat.strong_induction_on generalizing s with
  | _ f ih =>
    rw [alignEven]
    by_cases h : f ≠ 0 ∧ f % 2 = 0
    · rw [dif_pos h, ih (f / 2) (by omega) (s / 2), trailingZeros_even h.1 h.2, pow_succ',
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    · have hz : trailingZeros f = 0 := by
        by_cases h0 : f = 0
        · rw [h0, trailingZeros, dif_pos rfl]
        · exact trailingZeros_odd (by omega)
      rw [dif_neg h, hz, pow_zero, Nat.div_one, Nat.div_one]

/-- A direct transcription of the `for sibling in proof.nodes()` loop of
`verify_inclusion` with one accumulator. The state is `(root, leaf_index,
last_index)`; refusal is `none`. -/
def inclusionLoop : α → ℕ → ℕ → List α → Option (α × ℕ × ℕ)
  | root, leafIndex, lastIndex, [] => some (root, leafIndex, lastIndex)
  | root, leafIndex, lastIndex, sibling :: rest =>
    if lastIndex = 0 then none
    else if leafIndex % 2 = 1 ∨ leafIndex = lastIndex then
      inclusionLoop (node sibling root) ((alignEven leafIndex lastIndex).1 / 2)
        ((alignEven leafIndex lastIndex).2 / 2) rest
    else inclusionLoop (node root sibling) (leafIndex / 2) (lastIndex / 2) rest

/-- From every start pair, the transcription is the projection of `runWalk`
that drops the first accumulator. -/
theorem runWalk_inclusionLoop (proof : List α) :
    ∀ (climbedPrefix root : α) (f s : ℕ),
      (runWalk node (climbedPrefix, root) f s proof).map
          (fun state => (state.2.1, state.2.2.1, state.2.2.2)) =
        inclusionLoop node root f s proof := by
  induction proof with
  | nil => intro climbedPrefix root f s; rfl
  | cons sibling rest ih =>
    intro climbedPrefix root f s
    rw [runWalk_cons, inclusionLoop]
    by_cases hs : s = 0
    · rw [if_pos hs, if_pos hs]
      rfl
    · rw [if_neg hs, if_neg hs]
      by_cases houter : f % 2 = 1 ∨ f = s
      · rw [if_pos houter, if_pos houter, alignEven_eq]
        by_cases hfe : f % 2 = 0
        · rw [if_pos hfe]
          exact ih _ _ _ _
        · rw [if_neg hfe, trailingZeros_odd (by omega), pow_zero, Nat.div_one, Nat.div_one]
          exact ih _ _ _ _
      · rw [if_neg houter, if_neg houter]
        exact ih _ _ _ _

/-- `verifyInclusion` in the shape of the shipped function: the index check,
the loop, the final `last_index` check, and the root comparison. -/
theorem verifyInclusion_iff_loop (i n : ℕ) (leaf root : α) (proof : List α) :
    verifyInclusion node i n leaf root proof ↔
      i < n ∧
        ∃ finalIndex, inclusionLoop node leaf i (n - 1) proof = some (root, finalIndex, 0) := by
  have hloop := runWalk_inclusionLoop node proof leaf leaf i (n - 1)
  unfold verifyInclusion
  constructor
  · rintro ⟨inRange, climbedPrefix, finalIndex, hrun⟩
    refine ⟨inRange, finalIndex, ?_⟩
    rw [← hloop, hrun]
    rfl
  · rintro ⟨inRange, finalIndex, hfinal⟩
    refine ⟨inRange, ?_⟩
    rw [← hloop] at hfinal
    cases hrun : runWalk node (leaf, leaf) i (n - 1) proof with
    | none =>
      rw [hrun] at hfinal
      exact absurd hfinal (by simp)
    | some state =>
      rw [hrun] at hfinal
      obtain ⟨climbedPrefix, climbedRoot, final, last⟩ := state
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfinal
      obtain ⟨hroot, hfinalEq, hlast⟩ := hfinal
      rw [hroot, hlast]
      exact ⟨climbedPrefix, final, rfl⟩

/-! ## The plan, anchoring, and agreement -/

/-- The inclusion plan: the walk plan at `(i, n - 1)` after one seed. The seed
is the claimed leaf digest, so no proof item supplies it. -/
def inclusionPlan (i n : ℕ) : FoldPlan Unit :=
  walkPlanFrom (.seed ()) i (n - 1)

/-- The plan has exactly the verifier's loop length. -/
theorem inclusionPlan_stepCount (i n : ℕ) :
    (inclusionPlan i n).stepCount = walkLen i (n - 1) := by
  rw [inclusionPlan, walkPlanFrom_stepCount, FoldPlan.stepCount, Nat.zero_add]

/-- Normalize an exactly sized inclusion proof into the inputs of its plan:
the claimed leaf digest as the seed, then one sibling per step. -/
def normalizeInclusion (i n : ℕ) (leaf : α) (proof : List α)
    (exact : proof.length = walkLen i (n - 1)) : NormalizedInputs α (inclusionPlan i n) :=
  normalizeWalkFrom ((.seed leaf) : NormalizedInputs α (.seed ())) i (n - 1) proof exact

/-- Normalization keeps the leaf and every proof item, in order. -/
theorem NormalizedInputs.toList_normalizeInclusion (i n : ℕ) (leaf : α) (proof : List α)
    (exact : proof.length = walkLen i (n - 1)) :
    (normalizeInclusion i n leaf proof exact).toList = leaf :: proof :=
  NormalizedInputs.toList_normalizeWalkFrom
    ((.seed leaf) : NormalizedInputs α (.seed ())) i (n - 1) proof exact

/-- Equal normalized inputs give equal leaves and equal proofs. -/
theorem normalizeInclusion_injective {i n : ℕ} {firstLeaf secondLeaf : α}
    {firstProof secondProof : List α}
    (firstExact : firstProof.length = walkLen i (n - 1))
    (secondExact : secondProof.length = walkLen i (n - 1))
    (normalizedEq : normalizeInclusion i n firstLeaf firstProof firstExact =
      normalizeInclusion i n secondLeaf secondProof secondExact) :
    firstLeaf = secondLeaf ∧ firstProof = secondProof := by
  have valuesEq := congrArg NormalizedInputs.toList normalizedEq
  rw [NormalizedInputs.toList_normalizeInclusion,
    NormalizedInputs.toList_normalizeInclusion] at valuesEq
  exact List.cons.inj valuesEq

/-- Anchoring: an accepted proof evaluates on its plan to the claimed root.
This is `runWalk_new_accumulator` at the inclusion start state. -/
theorem verifyInclusion_anchor {i n : ℕ} {leaf root : α} {proof : List α}
    (accepted : verifyInclusion node i n leaf root proof) :
    evalNew node (normalizeInclusion i n leaf proof (verifyInclusion_length node accepted)) =
      root := by
  obtain ⟨_, climbedPrefix, finalIndex, hrun⟩ := accepted
  exact runWalk_new_accumulator node () leaf leaf i (n - 1) proof climbedPrefix root
    finalIndex hrun

/-- A fold collision tied to two raw inclusion transcripts at one `(i, n)`.
The rendered origin `fold.origin` gives the orientation, the step from the
seed, and the rootward depth. The seed is not a proof item, so the step from
the seed is the raw proof index. -/
structure InclusionCollisionTrace (node : α → α → α) (i n : ℕ) (firstLeaf secondLeaf : α)
    (firstProof secondProof : List α) where
  firstExact : firstProof.length = walkLen i (n - 1)
  secondExact : secondProof.length = walkLen i (n - 1)
  fold : FoldCollisionTrace node (normalizeInclusion i n firstLeaf firstProof firstExact)
    (normalizeInclusion i n secondLeaf secondProof secondExact)

/-- The abstract node collision of an inclusion trace. -/
def InclusionCollisionTrace.collision {node : α → α → α} {i n : ℕ}
    {firstLeaf secondLeaf : α} {firstProof secondProof : List α}
    (trace : InclusionCollisionTrace node i n firstLeaf secondLeaf firstProof secondProof) :
    NodeCollision node :=
  trace.fold.collision

/-- The rendered position is exact: the raw proof index plus the rootward depth
plus one is the proof length. So the collision step reads a real proof item. -/
theorem InclusionCollisionTrace.position_exact {node : α → α → α} {i n : ℕ}
    {firstLeaf secondLeaf : α} {firstProof secondProof : List α}
    (trace : InclusionCollisionTrace node i n firstLeaf secondLeaf firstProof secondProof) :
    trace.fold.origin.stepFromSeed + trace.fold.origin.rootwardDepth + 1 = walkLen i (n - 1) :=
  trace.fold.origin_valid.position_exact.trans (inclusionPlan_stepCount i n)

/-- Agreement or collision at the digest layer. The premise is acceptance of
`proof` for the leaf digest `leaf` at index `i` against the root of a known
leaf list `l`. `.ok` gives `leaf = l[i]` and that `proof` is the generated
path. `.bad` gives a trace that compares the claimed transcript with the
generated transcript on the plan of `(i, l.length)`. -/
def verifyInclusion_generated_agreement (explain : ExplainNodeEq node) (l : List α) (i : ℕ)
    (inRange : i < l.length) {leaf : α} {proof : List α}
    (accepted : verifyInclusion node i l.length leaf (head ε node l) proof) :
    Outcome (leaf = l[i] ∧ proof = inclusionPath ε node l i)
      (InclusionCollisionTrace node i l.length leaf l[i] proof (inclusionPath ε node l i)) :=
  let canonicalAccepted := verifyInclusion_inclusionPath ε node l i inRange
  let acceptedExact := verifyInclusion_length node accepted
  let canonicalExact := verifyInclusion_length node canonicalAccepted
  let rootsEq :
      evalNew node (normalizeInclusion i l.length leaf proof acceptedExact) =
        evalNew node (normalizeInclusion i l.length l[i] (inclusionPath ε node l i)
          canonicalExact) :=
    (verifyInclusion_anchor node accepted).trans
      (verifyInclusion_anchor node canonicalAccepted).symm
  match compareNewFold node explain _ _ rootsEq with
  | .bad collision =>
      .bad { firstExact := acceptedExact, secondExact := canonicalExact, fold := collision }
  | .ok inputsEq => .ok (normalizeInclusion_injective acceptedExact canonicalExact inputsEq)

/-- The failure-only form: under the premises of
`verifyInclusion_generated_agreement`, a refuted agreement gives the trace. -/
def verifyInclusion_generated_collision (explain : ExplainNodeEq node) (l : List α) (i : ℕ)
    (inRange : i < l.length) {leaf : α} {proof : List α}
    (accepted : verifyInclusion node i l.length leaf (head ε node l) proof)
    (disagrees : ¬(leaf = l[i] ∧ proof = inclusionPath ε node l i)) :
    InclusionCollisionTrace node i l.length leaf l[i] proof (inclusionPath ε node l i) :=
  match verifyInclusion_generated_agreement ε node explain l i inRange accepted with
  | .ok agreement => False.elim (disagrees agreement)
  | .bad collision => collision

/-! ## The plan fixes the position -/

/-- The side of a sibling interval relative to the leaf index `i`. An interval
that starts at or below `i` is a left sibling. -/
def inclusionSide (i : ℕ) (interval : ℕ × ℕ) : NewOrientation :=
  if interval.1 ≤ i then .siblingLeft else .siblingRight

/-- From a state at level `ℓ` with index `F = i / 2 ^ ℓ`, the walk puts a
sibling on the left exactly when its interval starts at or below the leaf
index `i`. -/
theorem walkOrientations_eq_sides (i n : ℕ) :
    ∀ ℓ F S, F = i / 2 ^ ℓ →
      walkOrientations F S = (walkShape n ℓ F S).map (inclusionSide i) := by
  intro ℓ F S hF
  induction S using Nat.strong_induction_on generalizing ℓ F with
  | _ S ih =>
    have hpos : (0 : ℕ) < 2 ^ ℓ := by positivity
    have hFlow : F * 2 ^ ℓ ≤ i := by
      rw [hF]
      exact Nat.div_mul_le_self _ _
    have hFhigh : i < (F + 1) * 2 ^ ℓ := by
      rw [hF]
      exact lt_div_succ_mul _ _ hpos
    by_cases hS : S = 0
    · rw [hS, walkOrientations_zero, walkShape_zero, List.map_nil]
    · rcases Nat.mod_two_eq_zero_or_one F with hFe | hFo
      · by_cases hFS : F = S
        · -- the equal-index realignment arm: a left sibling
          rw [walkOrientations_even_eq hS hFe hFS, walkShape_even_eq hS hFe hFS, List.map_cons]
          have hside : (F - 2 ^ trailingZeros F) * 2 ^ ℓ ≤ i :=
            le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hFlow
          rw [inclusionSide, if_pos hside]
          congr 1
          apply ih (S / 2 ^ (trailingZeros F + 1))
            (by rw [← hFS]; exact shiftRight_trailingZeros_succ_lt (by omega))
          rw [hF, div_pow_div, Nat.add_assoc]
        · -- an even index inside the level: a right sibling
          rw [walkOrientations_right hS hFe hFS, walkShape_right hS hFe hFS, List.map_cons]
          have hside : ¬(F + 1) * 2 ^ ℓ ≤ i := by omega
          rw [inclusionSide, if_neg hside]
          congr 1
          exact ih (S / 2) (by omega) (ℓ + 1) (F / 2) (by rw [hF, div_pow_div_two])
      · -- an odd index: a left sibling
        rw [walkOrientations_odd hS hFo, walkShape_odd hS hFo, List.map_cons]
        have hside : (F - 1) * 2 ^ ℓ ≤ i :=
          le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hFlow
        rw [inclusionSide, if_pos hside]
        congr 1
        exact ih (S / 2) (by omega) (ℓ + 1) (F / 2) (by rw [hF, div_pow_div_two])

/-- Two indices of one interval with the same sides along their PATH shapes are
equal. The last side tells the top split apart. -/
theorem inclusionShape_sides_injective (lo hi i j : ℕ) (iLow : lo ≤ i) (iHigh : i < hi)
    (jLow : lo ≤ j) (jHigh : j < hi)
    (sidesEq : (inclusionShape lo hi i).map (inclusionSide i) =
      (inclusionShape lo hi j).map (inclusionSide j)) : i = j := by
  by_cases hbase : hi - lo ≤ 1
  · omega
  · have hk := splitCount_pos (hi - lo)
    have hk2 := splitCount_lt (size := hi - lo) (by omega)
    by_cases bi : i < lo + splitCount (hi - lo)
    · by_cases bj : j < lo + splitCount (hi - lo)
      · rw [inclusionShape_left hbase bi, inclusionShape_left hbase bj, List.map_append,
          List.map_append] at sidesEq
        exact inclusionShape_sides_injective lo (lo + splitCount (hi - lo)) i j iLow bi jLow bj
          (List.append_inj' sidesEq rfl).1
      · rw [inclusionShape_left hbase bi, inclusionShape_right hbase bj, List.map_append,
          List.map_append] at sidesEq
        have lastEq := (List.append_inj' sidesEq rfl).2
        have hi' : ¬lo + splitCount (hi - lo) ≤ i := by omega
        simp [inclusionSide, hi', jLow] at lastEq
    · by_cases bj : j < lo + splitCount (hi - lo)
      · rw [inclusionShape_right hbase bi, inclusionShape_left hbase bj, List.map_append,
          List.map_append] at sidesEq
        have lastEq := (List.append_inj' sidesEq rfl).2
        have hj' : ¬lo + splitCount (hi - lo) ≤ j := by omega
        simp [inclusionSide, hj', iLow] at lastEq
      · rw [inclusionShape_right hbase bi, inclusionShape_right hbase bj, List.map_append,
          List.map_append] at sidesEq
        exact inclusionShape_sides_injective (lo + splitCount (hi - lo)) hi i j (by omega)
          iHigh (by omega) jHigh (List.append_inj' sidesEq rfl).1
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- The orientations of a plan, from the seed to the root. -/
def FoldPlan.orientations {SeedTag : Type*} : FoldPlan SeedTag → List NewOrientation
  | .seed _ => []
  | .snoc prior orientation => prior.orientations ++ [orientation]

/-- Extending a plan appends the orientations. -/
theorem FoldPlan.extend_orientations {SeedTag : Type*} (prior : FoldPlan SeedTag)
    (steps : List NewOrientation) :
    (prior.extend steps).orientations = prior.orientations ++ steps := by
  induction steps generalizing prior with
  | nil => rw [FoldPlan.extend, List.append_nil]
  | cons step rest ih =>
    rw [FoldPlan.extend, ih, FoldPlan.orientations, List.append_assoc, List.singleton_append]

/-- Position binding. Two indices below the size with the same inclusion plan
are equal. The plan is a function of `(i, n)` alone, so the position comes
from the plan and the size, not from a hash property. With a node function
that has collisions, a proof can pass at a false position; the comparison
theorems then give a collision. -/
theorem inclusionPlan_injective {i j n : ℕ} (iInRange : i < n) (jInRange : j < n)
    (plansEq : inclusionPlan i n = inclusionPlan j n) : i = j := by
  have sidesEq := congrArg FoldPlan.orientations plansEq
  simp only [inclusionPlan, walkPlanFrom, FoldPlan.extend_orientations, FoldPlan.orientations,
    List.nil_append] at sidesEq
  rw [walkOrientations_eq_sides i n 0 i (n - 1) (by rw [pow_zero, Nat.div_one]),
    walkOrientations_eq_sides j n 0 j (n - 1) (by rw [pow_zero, Nat.div_one]),
    ← inclusionShape_eq_walkShape n i iInRange,
    ← inclusionShape_eq_walkShape n j jInRange] at sidesEq
  exact inclusionShape_sides_injective 0 n i j (by omega) iInRange (by omega) jInRange sidesEq

/-! ## The byte layer and the leaf branch -/

/-- The generated inclusion path over the leaf digests of byte entries. -/
def taggedInclusionPath (hash : Bytes → Digest32) (entries : List Bytes) (i : ℕ) :
    List Digest32 :=
  inclusionPath (emptyHash hash) (nodeHash hash) (entries.map (leafHash hash)) i

/-- Entry-level completeness: the generated path proves the leaf hash of entry
`i` against the tagged root. -/
theorem taggedInclusionPath_accepted (hash : Bytes → Digest32) (entries : List Bytes) (i : ℕ)
    (inRange : i < entries.length) :
    verifyInclusion (nodeHash hash) i entries.length (leafHash hash entries[i])
      (taggedTreeRoot hash entries) (taggedInclusionPath hash entries i) := by
  have lengthEq : (entries.map (leafHash hash)).length = entries.length := List.length_map _
  have mappedInRange : i < (entries.map (leafHash hash)).length := by
    rw [lengthEq]
    exact inRange
  have accepted := verifyInclusion_inclusionPath (emptyHash hash) (nodeHash hash)
    (entries.map (leafHash hash)) i mappedInRange
  rw [lengthEq, List.getElem_map] at accepted
  exact accepted

/-- The leaf branch. Two different entries with one leaf hash give two unequal
leaf preimages with one output, by `leafInput_injective`. The preimages are
`0x00 :: first` and `0x00 :: second`, of any length. -/
def leafCollision (hash : Bytes → Digest32) {first second : Bytes}
    (entriesDiffer : first ≠ second) (outputsEq : leafHash hash first = leafHash hash second) :
    HashCollision hash where
  first := leafInput first
  second := leafInput second
  inputs_ne := fun inputsEq => entriesDiffer (leafInput_injective inputsEq)
  outputs_eq := outputsEq

/-- The leaf-branch preimages are the two tagged entries. -/
theorem leafCollision_inputs (hash : Bytes → Digest32) {first second : Bytes}
    (entriesDiffer : first ≠ second) (outputsEq : leafHash hash first = leafHash hash second) :
    (leafCollision hash entriesDiffer outputsEq).first = 0x00 :: first ∧
      (leafCollision hash entriesDiffer outputsEq).second = 0x00 :: second :=
  ⟨rfl, rfl⟩

/-- A located failure of an entry-level inclusion claim. `verifier` holds a
trace that compares the claimed transcript with the generated transcript.
`leaf` holds two different entries with one leaf hash. -/
inductive InclusionFailure (hash : Bytes → Digest32) (entries : List Bytes) (i : ℕ)
    (inRange : i < entries.length) (entry : Bytes) (proof : List Digest32) : Type where
  | verifier (trace : InclusionCollisionTrace (nodeHash hash) i entries.length
      (leafHash hash entry) (leafHash hash entries[i]) proof (taggedInclusionPath hash entries i))
  | leaf (entriesDiffer : entry ≠ entries[i])
      (outputsEq : leafHash hash entry = leafHash hash entries[i])

/-- The byte collision of a failure. A verifier trace gives two 65-byte
interior preimages. A leaf failure gives two leaf preimages. -/
def InclusionFailure.collision {hash : Bytes → Digest32} {entries : List Bytes} {i : ℕ}
    {inRange : i < entries.length} {entry : Bytes} {proof : List Digest32} :
    InclusionFailure hash entries i inRange entry proof → HashCollision hash
  | .verifier trace => liftNodeCollision hash trace.collision
  | .leaf entriesDiffer outputsEq => leafCollision hash entriesDiffer outputsEq

/-- The entry-level inclusion binding. The premise is acceptance of `proof` for
the leaf hash of `entry` at index `i` against the tagged root of `entries`.
`.ok` gives `entry = entries[i]` and that `proof` is the generated path.
`.bad` gives `InclusionFailure.verifier` from the digest comparison, or
`InclusionFailure.leaf` when the digests agree and the entries differ. -/
def explainInclusion (hash : Bytes → Digest32) (entries : List Bytes) (i : ℕ)
    (inRange : i < entries.length) {entry : Bytes} {proof : List Digest32}
    (accepted : verifyInclusion (nodeHash hash) i entries.length (leafHash hash entry)
      (taggedTreeRoot hash entries) proof) :
    Outcome (entry = entries[i] ∧ proof = taggedInclusionPath hash entries i)
      (InclusionFailure hash entries i inRange entry proof) := by
  have lengthEq : (entries.map (leafHash hash)).length = entries.length := List.length_map _
  have mappedInRange : i < (entries.map (leafHash hash)).length := by
    rw [lengthEq]
    exact inRange
  have comparison := verifyInclusion_generated_agreement (emptyHash hash) (nodeHash hash)
    (explainNodeEqOfDecidable (nodeHash hash)) (entries.map (leafHash hash)) i mappedInRange
    (by rw [lengthEq]; exact accepted)
  rw [lengthEq, List.getElem_map] at comparison
  exact match comparison with
    | .bad trace => .bad (.verifier trace)
    | .ok agreement =>
        if entriesEq : entry = entries[i] then .ok ⟨entriesEq, agreement.2⟩
        else .bad (.leaf entriesEq agreement.1)

/-- The failure-only form of `explainInclusion`. Under its premises, a refuted
agreement gives the `InclusionFailure`. -/
def inclusionCollision (hash : Bytes → Digest32) (entries : List Bytes) (i : ℕ)
    (inRange : i < entries.length) {entry : Bytes} {proof : List Digest32}
    (accepted : verifyInclusion (nodeHash hash) i entries.length (leafHash hash entry)
      (taggedTreeRoot hash entries) proof)
    (disagrees : ¬(entry = entries[i] ∧ proof = taggedInclusionPath hash entries i)) :
    InclusionFailure hash entries i inRange entry proof :=
  match explainInclusion hash entries i inRange accepted with
  | .ok agreement => False.elim (disagrees agreement)
  | .bad failure => failure

/-! ## Controls -/

private def joinNode (left right : List ℕ) : List ℕ := left ++ right

/-- The seven leaves of the RFC 9162 Section 2.1.5 example. Under `joinNode`
every head is the list of the leaves it covers. -/
private def sevenLeaves : List (List ℕ) := [[0], [1], [2], [3], [4], [5], [6]]

/-- The path of `d0` is `[b, h, l]`, as in the shipped test
`rfc_seven_leaf_inclusion_paths_match`. -/
example : inclusionPath [] joinNode sevenLeaves 0 = [[1], [2, 3], [4, 5, 6]] := by
  native_decide

/-- The path of `d3` is `[c, g, l]`. -/
example : inclusionPath [] joinNode sevenLeaves 3 = [[2], [0, 1], [4, 5, 6]] := by
  native_decide

/-- The path of `d4` is `[f, j, k]`. -/
example : inclusionPath [] joinNode sevenLeaves 4 = [[5], [6], [0, 1, 2, 3]] := by
  native_decide

/-- The path of `d6` is `[i, k]`: one equal-index realignment step. -/
example : inclusionPath [] joinNode sevenLeaves 6 = [[4, 5], [0, 1, 2, 3]] := by
  native_decide

/-- The PATH shape of `d4` and the walk shape agree. -/
example : inclusionShape 0 7 4 = [(5, 6), (6, 7), (0, 4)] ∧
    walkShape 7 0 4 6 = [(5, 6), (6, 7), (0, 4)] := by
  native_decide

/-- The run on the path of `d4` ends at the root, and the first accumulator at
the prefix `[0, 5)`. -/
example : runWalk joinNode ([4], [4]) 4 6 [[5], [6], [0, 1, 2, 3]] =
    some ([0, 1, 2, 3, 4], [0, 1, 2, 3, 4, 5, 6], 0, 0) := by
  native_decide

/-- The direct transcription of the shipped loop gives the same root. -/
example : inclusionLoop joinNode [4] 4 6 [[5], [6], [0, 1, 2, 3]] =
    some ([0, 1, 2, 3, 4, 5, 6], 0, 0) := by
  native_decide

/-- The path of `d4` is accepted. -/
example : verifyInclusion joinNode 4 7 [4] [0, 1, 2, 3, 4, 5, 6] [[5], [6], [0, 1, 2, 3]] :=
  ⟨by decide, [0, 1, 2, 3, 4], 0, by native_decide⟩

/-- Completeness gives the acceptance of `d6` from the leaf list. -/
example : verifyInclusion joinNode 6 sevenLeaves.length sevenLeaves[6]
    (head [] joinNode sevenLeaves) (inclusionPath [] joinNode sevenLeaves 6) :=
  verifyInclusion_inclusionPath [] joinNode sevenLeaves 6 (by decide)

/-- A truncated proof is refused. -/
example : ¬verifyInclusion joinNode 4 7 [4] [0, 1, 2, 3, 4, 5, 6] [[5], [6]] :=
  verifyInclusion_wrong_length joinNode _ _ _ (by native_decide)

/-- A padded proof is refused. -/
example : ¬verifyInclusion joinNode 4 7 [4] [0, 1, 2, 3, 4, 5, 6] [[5], [6], [0, 1, 2, 3], []] :=
  verifyInclusion_wrong_length joinNode _ _ _ (by native_decide)

/-- The path of `d4` at the wrong index 5 is refused. The plan of `(5, 7)`
puts the first sibling on the left, so the run misses the root. -/
example : ¬verifyInclusion joinNode 5 7 [4] [0, 1, 2, 3, 4, 5, 6] [[5], [6], [0, 1, 2, 3]] := by
  rintro ⟨_, climbedPrefix, finalIndex, hrun⟩
  have wrongRun : runWalk joinNode ([4], [4]) 5 (7 - 1) [[5], [6], [0, 1, 2, 3]] =
      some ([0, 1, 2, 3, 5, 4], [0, 1, 2, 3, 5, 4, 6], 0, 0) := by
    native_decide
  rw [wrongRun] at hrun
  simp at hrun

/-- An index outside the tree is refused. -/
example : ¬verifyInclusion joinNode 7 7 [4] [0, 1, 2, 3, 4, 5, 6] [] :=
  verifyInclusion_out_of_range joinNode _ _ _ (le_refl 7)

/-- A one-leaf tree accepts the empty proof of its root. -/
example : verifyInclusion joinNode 0 1 [9] [9] [] :=
  (verifyInclusion_one joinNode _ _ _).2 ⟨rfl, rfl⟩

/-- A one-leaf tree refuses a nonempty proof. -/
example : ¬verifyInclusion joinNode 0 1 [9] [9] [[1]] :=
  fun accepted => absurd ((verifyInclusion_one joinNode _ _ _).1 accepted).1 (by simp)

/-- The plans of indices 4 and 5 in the tree of 7 leaves. -/
example : inclusionPlan 4 7 = .snoc (.snoc (.snoc (.seed ()) .siblingRight) .siblingRight)
      .siblingLeft ∧
    inclusionPlan 5 7 = .snoc (.snoc (.snoc (.seed ()) .siblingLeft) .siblingRight)
      .siblingLeft := by
  native_decide

/-- Position binding separates the two plans without evaluation. -/
example : inclusionPlan 4 7 ≠ inclusionPlan 5 7 :=
  fun plansEq => absurd (inclusionPlan_injective (by decide) (by decide) plansEq) (by decide)

private def zeroNode (_left _right : ℕ) : ℕ := 0

private def zeroLeaves : List ℕ := [9, 8, 7, 6, 5, 4, 3]

/-- A constant node function accepts a forged path for the true leaf. -/
private theorem zeroForgedAccepted :
    verifyInclusion zeroNode 4 zeroLeaves.length 5 (head 0 zeroNode zeroLeaves) [1, 2, 3] :=
  ⟨by decide, 0, 0, by native_decide⟩

private def zeroForgedTrace :
    InclusionCollisionTrace zeroNode 4 zeroLeaves.length 5 zeroLeaves[4] [1, 2, 3]
      (inclusionPath 0 zeroNode zeroLeaves 4) :=
  verifyInclusion_generated_collision 0 zeroNode (explainNodeEqOfDecidable zeroNode) zeroLeaves 4
    (by decide) zeroForgedAccepted (fun agreement => absurd agreement.2 (by native_decide))

/-- The forged path `[1, 2, 3]` and the generated path `[4, 3, 0]` give a
collision at the outermost step: raw proof index 2, rootward depth 0. -/
example : zeroForgedTrace.fold.origin =
    { seedTag := (), orientation := .siblingLeft, stepFromSeed := 2, rootwardDepth := 0 } := by
  native_decide

private def inclusionZeroDigest : Digest32 := fun _index => 0

private def inclusionOneDigest : Digest32 := fun _index => 1

private def inclusionConstantHash (_input : Bytes) : Digest32 := inclusionZeroDigest

private def sevenEntries : List Bytes := [[0], [1], [2], [3], [4], [5], [6]]

/-- The branch that an entry-level inclusion outcome takes. -/
private inductive InclusionBranch where
  | agreement
  | verifier
  | leaf
deriving DecidableEq

private def inclusionBranch {Good : Prop} {hash : Bytes → Digest32} {entries : List Bytes}
    {i : ℕ} {inRange : i < entries.length} {entry : Bytes} {proof : List Digest32} :
    Outcome Good (InclusionFailure hash entries i inRange entry proof) → InclusionBranch
  | .ok _ => .agreement
  | .bad (.verifier _) => .verifier
  | .bad (.leaf _ _) => .leaf

/-- The generated path for entry 4. -/
private theorem generatedAccepted :
    verifyInclusion (nodeHash inclusionConstantHash) 4 sevenEntries.length
      (leafHash inclusionConstantHash sevenEntries[4])
      (taggedTreeRoot inclusionConstantHash sevenEntries)
      (taggedInclusionPath inclusionConstantHash sevenEntries 4) :=
  taggedInclusionPath_accepted inclusionConstantHash sevenEntries 4 (by decide)

/-- The generated path with a different entry. -/
private theorem otherEntryAccepted :
    verifyInclusion (nodeHash inclusionConstantHash) 4 sevenEntries.length
      (leafHash inclusionConstantHash [9]) (taggedTreeRoot inclusionConstantHash sevenEntries)
      (taggedInclusionPath inclusionConstantHash sevenEntries 4) :=
  ⟨by decide, inclusionZeroDigest, 0, by native_decide⟩

/-- A forged path for the true entry. -/
private theorem forgedPathAccepted :
    verifyInclusion (nodeHash inclusionConstantHash) 4 sevenEntries.length
      (leafHash inclusionConstantHash [4]) (taggedTreeRoot inclusionConstantHash sevenEntries)
      [inclusionOneDigest, inclusionOneDigest, inclusionOneDigest] :=
  ⟨by decide, inclusionZeroDigest, 0, by native_decide⟩

/-- The true entry and the generated path reach the agreement branch. -/
example : inclusionBranch (explainInclusion inclusionConstantHash sevenEntries 4 (by decide)
    generatedAccepted) = .agreement := by
  native_decide

/-- A different entry with the generated path reaches the leaf branch. The
collision is the two leaf preimages `[0x00, 9]` and `[0x00, 4]`. -/
example :
    let outcome := explainInclusion inclusionConstantHash sevenEntries 4 (by decide)
      otherEntryAccepted
    let failure := inclusionCollision inclusionConstantHash sevenEntries 4 (by decide)
      otherEntryAccepted (fun agreement => absurd agreement.1 (by decide))
    inclusionBranch outcome = .leaf ∧ failure.collision.first = [0x00, 9] ∧
      failure.collision.second = [0x00, 4] := by
  native_decide

/-- A forged path reaches the verifier branch. The collision is two 65-byte
interior preimages. -/
example :
    let outcome := explainInclusion inclusionConstantHash sevenEntries 4 (by decide)
      forgedPathAccepted
    let failure := inclusionCollision inclusionConstantHash sevenEntries 4 (by decide)
      forgedPathAccepted (fun agreement => absurd agreement.2 (by native_decide))
    inclusionBranch outcome = .verifier ∧ failure.collision.first.length = 65 ∧
      failure.collision.second.length = 65 := by
  native_decide

end MinervaOrder.HistoryTree

/-! The inclusion model adds no axioms beyond the Mathlib baseline. -/

/-- info: 'MinervaOrder.HistoryTree.inclusionPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionPath

/-- info: 'MinervaOrder.HistoryTree.inclusionPath_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionPath_base

/-- info: 'MinervaOrder.HistoryTree.inclusionPath_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionPath_left

/-- info: 'MinervaOrder.HistoryTree.inclusionPath_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionPath_right

/-- info: 'MinervaOrder.HistoryTree.inclusionShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionShape

/-- info: 'MinervaOrder.HistoryTree.inclusionShape_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionShape_base

/-- info: 'MinervaOrder.HistoryTree.inclusionShape_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionShape_left

/-- info: 'MinervaOrder.HistoryTree.inclusionShape_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionShape_right

/-- info: 'MinervaOrder.HistoryTree.inclusionShape_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionShape_shift

/-- info: 'MinervaOrder.HistoryTree.inclusionPath_eq_shape_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionPath_eq_shape_heads

/-- info: 'MinervaOrder.HistoryTree.inclusionPath_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionPath_eq_map

/-- info: 'MinervaOrder.HistoryTree.inclusionShape_eq_walkShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionShape_eq_walkShape

/-- info: 'MinervaOrder.HistoryTree.head_segment_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.head_segment_single

/-- info: 'MinervaOrder.HistoryTree.runWalk_inclusionPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_inclusionPath

/-- info: 'MinervaOrder.HistoryTree.verifyInclusion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verifyInclusion

/-- info: 'MinervaOrder.HistoryTree.verifyInclusion_inclusionPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verifyInclusion_inclusionPath

/-- info: 'MinervaOrder.HistoryTree.verifyInclusion_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verifyInclusion_length

/-- info: 'MinervaOrder.HistoryTree.verifyInclusion_wrong_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verifyInclusion_wrong_length

/-- info: 'MinervaOrder.HistoryTree.verifyInclusion_out_of_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verifyInclusion_out_of_range

/-- info: 'MinervaOrder.HistoryTree.inclusionPath_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionPath_length

/-- info: 'MinervaOrder.HistoryTree.verifyInclusion_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verifyInclusion_one

/-- info: 'MinervaOrder.HistoryTree.alignEven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.alignEven

/-- info: 'MinervaOrder.HistoryTree.alignEven_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.alignEven_eq

/-- info: 'MinervaOrder.HistoryTree.inclusionLoop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionLoop

/-- info: 'MinervaOrder.HistoryTree.runWalk_inclusionLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_inclusionLoop

/-- info: 'MinervaOrder.HistoryTree.verifyInclusion_iff_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verifyInclusion_iff_loop

/-- info: 'MinervaOrder.HistoryTree.inclusionPlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionPlan

/-- info: 'MinervaOrder.HistoryTree.inclusionPlan_stepCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionPlan_stepCount

/-- info: 'MinervaOrder.HistoryTree.normalizeInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.normalizeInclusion

/-- info: 'MinervaOrder.HistoryTree.NormalizedInputs.toList_normalizeInclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.NormalizedInputs.toList_normalizeInclusion

/-- info: 'MinervaOrder.HistoryTree.normalizeInclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.normalizeInclusion_injective

/-- info: 'MinervaOrder.HistoryTree.verifyInclusion_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verifyInclusion_anchor

/-- info: 'MinervaOrder.HistoryTree.InclusionCollisionTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.InclusionCollisionTrace

/-- info: 'MinervaOrder.HistoryTree.InclusionCollisionTrace.collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.InclusionCollisionTrace.collision

/-- info: 'MinervaOrder.HistoryTree.InclusionCollisionTrace.position_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.InclusionCollisionTrace.position_exact

/-- info: 'MinervaOrder.HistoryTree.verifyInclusion_generated_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verifyInclusion_generated_agreement

/-- info: 'MinervaOrder.HistoryTree.verifyInclusion_generated_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verifyInclusion_generated_collision

/-- info: 'MinervaOrder.HistoryTree.inclusionSide' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionSide

/-- info: 'MinervaOrder.HistoryTree.walkOrientations_eq_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkOrientations_eq_sides

/-- info: 'MinervaOrder.HistoryTree.inclusionShape_sides_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionShape_sides_injective

/-- info: 'MinervaOrder.HistoryTree.FoldPlan.orientations' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.FoldPlan.orientations

/-- info: 'MinervaOrder.HistoryTree.FoldPlan.extend_orientations' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.FoldPlan.extend_orientations

/-- info: 'MinervaOrder.HistoryTree.inclusionPlan_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionPlan_injective

/-- info: 'MinervaOrder.HistoryTree.taggedInclusionPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.taggedInclusionPath

/-- info: 'MinervaOrder.HistoryTree.taggedInclusionPath_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.taggedInclusionPath_accepted

/-- info: 'MinervaOrder.HistoryTree.leafCollision' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.leafCollision

/-- info: 'MinervaOrder.HistoryTree.leafCollision_inputs' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.leafCollision_inputs

/-- info: 'MinervaOrder.HistoryTree.InclusionFailure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.InclusionFailure

/-- info: 'MinervaOrder.HistoryTree.InclusionFailure.collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.InclusionFailure.collision

/-- info: 'MinervaOrder.HistoryTree.explainInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.explainInclusion

/-- info: 'MinervaOrder.HistoryTree.inclusionCollision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.inclusionCollision

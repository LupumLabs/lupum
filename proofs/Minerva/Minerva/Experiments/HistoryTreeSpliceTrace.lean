import Minerva.Experiments.HistoryTreeSplice
import Minerva.Experiments.HistoryTreeSpliceShape
import MinervaOrder.HistoryTreeComposition
import Mathlib.Data.List.Forall2

/-! # Both verifier accumulators as partial canonical trees

Wire values remain opaque at their interval names. The same value feeds the
old and new accumulators on every left-sibling step of the iterative verifier.
-/

namespace Minerva.Experiments.HistoryTreeSplice

open MinervaOrder.HistoryTree

universe u
variable {α : Type u} {node : α → α → α}

/-- The complete seed and sibling stream in verifier consumption order. -/
def fullWords (m : ℕ) (earlier : α) (proof : List α) : List α :=
  if pow2 m then earlier :: proof else proof

/-- The two represented accumulators of a standard consistency proof.
The zip identifies every opaque occurrence, in both directions. -/
structure Trace (node : α → α → α) (m n : ℕ) (words : List α) where
  oldRoot : α
  newRoot : α
  oldTree : PartialTree node 0 m oldRoot
  newTree : PartialTree node 0 n newRoot
  newFrontier : List.Forall₂ (fun (I : ℕ × ℕ) x => newTree.Frontier I.1 I.2 x)
    (subproofShape 0 n m false) words
  frontier_iff_mem : ∀ i j x, newTree.Frontier i j x ↔
    ((i,j),x) ∈ (subproofShape 0 n m false).zip words
  oldFrontier_iff : ∀ i j x, oldTree.Frontier i j x ↔ newTree.Frontier i j x ∧ j ≤ m
  frontier_side : ∀ i j x, newTree.Frontier i j x → j ≤ m ∨ m ≤ i

private abbrev Atom (α : Type u) := (ℕ × ℕ) × α

private def Fits (lo k hi : ℕ) : Prop := 2 ≤ hi - lo ∧ split lo hi = k

private theorem fits_of_power {lo k hi e : ℕ} (hk : lo + 2 ^ e = k) (inside : k < hi)
    (upper : hi - lo ≤ 2 ^ (e + 1)) : Fits lo k hi := by
  have pos : 0 < (2 : ℕ) ^ e := by positivity
  refine ⟨by omega, ?_⟩
  unfold split
  rwa [splitCount_eq (show 2 ^ e < hi - lo by omega) upper]

private def joined {lo k hi : ℕ} {x y : α} (fit : Fits lo k hi)
    (l : PartialTree node lo k x) (r : PartialTree node k hi y) :
    PartialTree node lo hi (node x y) := by
  obtain ⟨wide, rfl⟩ := fit
  exact .join wide l r

private theorem frontier_joined {lo k hi i j : ℕ} {x y v : α} (fit : Fits lo k hi)
    (l : PartialTree node lo k x) (r : PartialTree node k hi y) :
    (joined fit l r).Frontier i j v ↔ l.Frontier i j v ∨ r.Frontier i j v := by
  obtain ⟨wide, rfl⟩ := fit
  constructor
  · rintro ⟨nonempty, inside⟩
    cases inside with
    | left h => exact Or.inl ⟨nonempty, h⟩
    | right h => exact Or.inr ⟨nonempty, h⟩
  · rintro (⟨ne, h⟩ | ⟨ne, h⟩)
    · exact ⟨ne, .left h⟩
    · exact ⟨ne, .right h⟩

private theorem frontier_opaque {lo hi i j : ℕ} {x v : α} (h : lo < hi) :
    (PartialTree.opaque (node := node) h x).Frontier i j v ↔
      ((i,j),v) = ((lo,hi),x) := by
  constructor
  · rintro ⟨_, inside⟩
    cases inside
    rfl
  · simp only [Prod.mk.injEq]
    rintro ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨h, .here⟩

private structure OpenTrees (node : α → α → α) (m lo hi : ℕ) (atoms : List (Atom α)) where
  oldRoot : α
  newRoot : α
  oldTree : PartialTree node lo m oldRoot
  newTree : PartialTree node lo hi newRoot
  newAtoms : ∀ i j x, newTree.Frontier i j x ↔ ((i,j),x) ∈ atoms
  oldAtoms : ∀ i j x, oldTree.Frontier i j x ↔ newTree.Frontier i j x ∧ j ≤ m

private def seedTrees {m lo : ℕ} (h : lo < m) (x : α) :
    OpenTrees node m lo m [((lo,m),x)] where
  oldRoot := x
  newRoot := x
  oldTree := .opaque h x
  newTree := .opaque h x
  newAtoms := by intro i j v; rw [frontier_opaque, List.mem_singleton]
  oldAtoms := by
    intro i j v
    rw [frontier_opaque]
    simp only [Prod.mk.injEq]
    grind

private def addLeft {m lo hi a : ℕ} {atoms : List (Atom α)}
    (st : OpenTrees node m lo hi atoms) (sib : α) (nonempty : a < lo)
    (oldFit : Fits a lo m) (newFit : Fits a lo hi) :
    OpenTrees node m a hi (atoms ++ [((a,lo),sib)]) where
  oldRoot := node sib st.oldRoot
  newRoot := node sib st.newRoot
  oldTree := joined oldFit (.opaque nonempty sib) st.oldTree
  newTree := joined newFit (.opaque nonempty sib) st.newTree
  newAtoms := by
    intro i j x
    rw [frontier_joined, frontier_opaque, st.newAtoms, List.mem_append, List.mem_singleton]
    exact or_comm
  oldAtoms := by
    intro i j x
    rw [frontier_joined, frontier_joined, frontier_opaque, st.oldAtoms]
    have h := st.oldTree.nonempty
    simp only [Prod.mk.injEq]
    grind

private def addRight {m lo hi b : ℕ} {atoms : List (Atom α)}
    (st : OpenTrees node m lo hi atoms) (sib : α) (nonempty : hi < b)
    (prefixBound : m ≤ hi) (fit : Fits lo hi b) :
    OpenTrees node m lo b (atoms ++ [((hi,b),sib)]) where
  oldRoot := st.oldRoot
  newRoot := node st.newRoot sib
  oldTree := st.oldTree
  newTree := joined fit st.newTree (.opaque nonempty sib)
  newAtoms := by
    intro i j x
    rw [frontier_joined, frontier_opaque, st.newAtoms, List.mem_append, List.mem_singleton]
  oldAtoms := by
    intro i j x
    rw [frontier_joined, frontier_opaque, st.oldAtoms]
    simp only [Prod.mk.injEq]
    grind

private def leftIndex (f x : ℕ) : ℕ :=
  if f % 2 = 0 then x / 2 ^ (trailingZeros f + 1) else x / 2

/-- A positional schedule exposes the exact fit proof needed for each
typed join, including the old accumulator's truncated right boundary. -/
private inductive Schedule (m n : ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Type
  | done : Schedule m n 0 n 0 0 []
  | left {lo hi a f s : ℕ} {rest : List (ℕ × ℕ)}
      (live : s ≠ 0) (takesLeft : f % 2 = 1 ∨ f = s)
      (nonempty : a < lo) (oldFit : Fits a lo m) (newFit : Fits a lo hi)
      (tail : Schedule m n a hi (leftIndex f f) (leftIndex f s) rest) :
      Schedule m n lo hi f s ((a,lo) :: rest)
  | right {lo hi b f s : ℕ} {rest : List (ℕ × ℕ)}
      (live : s ≠ 0) (takesRight : ¬(f % 2 = 1 ∨ f = s))
      (nonempty : hi < b) (prefixBound : m ≤ hi) (fit : Fits lo hi b)
      (tail : Schedule m n lo b (f / 2) (s / 2) rest) :
      Schedule m n lo hi f s ((hi,b) :: rest)

/-- At height `e`, the current block begins at `f * 2 ^ e` and ends at
its next block boundary or at `n`. The two verifier indices determine which
neighbour fits the accumulated interval and how far the walk climbs. -/
private def schedule {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (e f s : ℕ)
    (hF : f = (m - 1) / 2 ^ e) (hS : s = (n - 1) / 2 ^ e) :
    Schedule m n (f * 2 ^ e) (min ((f + 1) * 2 ^ e) n) f s (walkShape n e f s) := by
  have hp : (0 : ℕ) < 2 ^ e := by positivity
  have hd : (2 : ℕ) ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ]; ring
  have hfl : f * 2 ^ e ≤ m - 1 := hF ▸ Nat.div_mul_le_self _ _
  have hfh : m - 1 < (f + 1) * 2 ^ e := hF ▸ lt_div_succ_mul _ _ hp
  have hsl : s * 2 ^ e ≤ n - 1 := hS ▸ Nat.div_mul_le_self _ _
  have hsh : n - 1 < (s + 1) * 2 ^ e := hS ▸ lt_div_succ_mul _ _ hp
  have hfs : f ≤ s := by rw [hF, hS]; exact Nat.div_le_div_right (by omega)
  have hsucc : (f + 1) * 2 ^ e = f * 2 ^ e + 2 ^ e := by ring
  by_cases hz : s = 0
  · have hfz : f = 0 := by omega
    rw [hz, hfz, walkShape_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul,
      min_eq_right (by simpa [hz] using (show n ≤ (s + 1) * 2 ^ e by omega))]
    exact .done
  · by_cases ho : f % 2 = 1
    · have hf : f - 1 + 1 = f := by omega
      have hmid : (f - 1) * 2 ^ e + 2 ^ e = f * 2 ^ e := by
        calc
          _ = (f - 1 + 1) * 2 ^ e := by ring
          _ = _ := by rw [hf]
      have tail := schedule hm hmn (e + 1) (f / 2) (s / 2)
        (by rw [hF, div_pow_div_two]) (by rw [hS, div_pow_div_two])
      rw [odd_div_mul f e ho, odd_div_succ_mul f e ho] at tail
      rw [walkShape_odd hz ho]
      exact .left hz (Or.inl ho) (by omega)
        (fits_of_power hmid (by omega) (by omega))
        (fits_of_power hmid (by omega) (by omega))
        (by simpa [leftIndex, show f % 2 ≠ 0 by omega] using tail)
    · have he : f % 2 = 0 := by omega
      by_cases heq : f = s
      · have hfn : f ≠ 0 := by omega
        have ht := two_pow_trailingZeros_le hfn
        have htpos : (0 : ℕ) < 2 ^ trailingZeros f := by positivity
        have hwp : (0 : ℕ) < 2 ^ (e + trailingZeros f) := by positivity
        have hwide : (2 : ℕ) ^ e ≤ 2 ^ (e + trailingZeros f) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hdouble : (2 : ℕ) ^ (e + trailingZeros f + 1) = 2 * 2 ^ (e + trailingZeros f) := by
          rw [pow_succ]; ring
        have hw : (2 : ℕ) ^ (e + trailingZeros f) = 2 ^ trailingZeros f * 2 ^ e := by
          rw [pow_add]; ring
        have hsub : f - 2 ^ trailingZeros f + 2 ^ trailingZeros f = f := by omega
        have hmid : (f - 2 ^ trailingZeros f) * 2 ^ e + 2 ^ (e + trailingZeros f) =
            f * 2 ^ e := by rw [hw, ← Nat.add_mul, hsub]
        have hmax : (f + 2 ^ trailingZeros f) * 2 ^ e = f * 2 ^ e + 2 ^ trailingZeros f * 2 ^ e :=
          Nat.add_mul ..
        rw [← heq] at hsl hsh
        have tail := schedule hm hmn (e + trailingZeros f + 1)
          (f / 2 ^ (trailingZeros f + 1)) (s / 2 ^ (trailingZeros f + 1))
          (by rw [hF, div_pow_div, Nat.add_assoc])
          (by rw [hS, div_pow_div, Nat.add_assoc])
        rw [realign_div_mul f e hfn, realign_div_succ_mul f e hfn,
          min_eq_right (show n ≤ (f + 2 ^ trailingZeros f) * 2 ^ e by omega)] at tail
        rw [walkShape_even_eq hz he heq, min_eq_right (show n ≤ (f + 1) * 2 ^ e by omega)]
        exact .left hz (Or.inr heq) (by omega)
          (fits_of_power hmid (by omega) (by omega))
          (fits_of_power hmid (by omega) (by omega))
          (by simpa [leftIndex, he] using tail)
      · have hnext : (f + 1) * 2 ^ e ≤ s * 2 ^ e := Nat.mul_le_mul_right _ (by omega)
        have hmid := hsucc.symm
        have hbig : (f + 2) * 2 ^ e = f * 2 ^ e + 2 ^ e + 2 ^ e := by ring
        have tail := schedule hm hmn (e + 1) (f / 2) (s / 2)
          (by rw [hF, div_pow_div_two]) (by rw [hS, div_pow_div_two])
        rw [even_div_mul f e he, even_div_succ_mul f e he] at tail
        rw [walkShape_right hz he heq, min_eq_left (show (f + 1) * 2 ^ e ≤ n by omega)]
        exact .right hz (by simp [ho, heq]) (by omega) (by omega)
          (fits_of_power hmid (by omega) (by omega)) tail
termination_by s
decreasing_by
  · exact Nat.div_lt_self (by omega) (by omega)
  · simpa [heq] using shiftRight_trailingZeros_succ_lt hz
  · exact Nat.div_lt_self (by omega) (by omega)

private theorem consumeLeft {f s : ℕ} (live : s ≠ 0) (takesLeft : f % 2 = 1 ∨ f = s)
    (old new sib : α) (rest : List α) :
    runWalk node (old, new) f s (sib :: rest) =
      runWalk node (node sib old, node sib new) (leftIndex f f) (leftIndex f s) rest := by
  rw [runWalk_cons, if_neg live, if_pos takesLeft]
  by_cases he : f % 2 = 0 <;> simp [leftIndex, he, div_pow_div_two]

private def withAtoms {m lo hi : ℕ} {before after : List (Atom α)}
    (st : OpenTrees node m lo hi before) (same : before = after) : OpenTrees node m lo hi after where
  oldRoot := st.oldRoot
  newRoot := st.newRoot
  oldTree := st.oldTree
  newTree := st.newTree
  newAtoms := by rw [← same]; exact st.newAtoms
  oldAtoms := st.oldAtoms

private def readSchedule {m n lo hi f s : ℕ} {names : List (ℕ × ℕ)} {atoms : List (Atom α)}
    (plan : Schedule m n lo hi f s names) (st : OpenTrees node m lo hi atoms)
    (words : List α) (hlen : names.length = words.length) :
    {t : OpenTrees node m 0 n (atoms ++ names.zip words) //
      runWalk node (st.oldRoot, st.newRoot) f s words = some (t.oldRoot, t.newRoot, 0, 0)} := by
  cases plan with
  | done =>
    cases words with
    | nil => exact ⟨withAtoms st (by simp), rfl⟩
    | cons => simp at hlen
  | @left lo hi a f s names live takesLeft nonempty oldFit newFit tail =>
    cases words with
    | nil => simp at hlen
    | cons sib rest =>
      obtain ⟨t, run⟩ := readSchedule tail (addLeft st sib nonempty oldFit newFit) rest
        (by simpa using hlen)
      exact ⟨withAtoms t (by simp), (consumeLeft live takesLeft ..).trans run⟩
  | @right lo hi b f s names live takesRight nonempty bound fit tail =>
    cases words with
    | nil => simp at hlen
    | cons sib rest =>
      obtain ⟨t, run⟩ := readSchedule tail (addRight st sib nonempty bound fit) rest
        (by simpa using hlen)
      refine ⟨withAtoms t (by simp), ?_⟩
      rw [runWalk_cons, if_neg live, if_neg takesRight]
      exact run
termination_by words.length
decreasing_by all_goals simp_all [List.length_cons]

private abbrev height (m : ℕ) := trailingOnes (m - 1)
private abbrev firstIndex (m : ℕ) := (m - 1) / 2 ^ height m
private abbrev totalIndex (m n : ℕ) := (n - 1) / 2 ^ height m
private abbrev siblingNames (m n : ℕ) := walkShape n (height m) (firstIndex m) (totalIndex m n)
private abbrev seedStart (m : ℕ) := firstIndex m * 2 ^ height m

private theorem seeded_shape {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    subproofShape 0 n m false = (seedStart m, m) :: siblingNames m n := by
  rw [walkShape_eq_subproofShape n m false hm hmn]
  simp [verifierShape, seedStart, siblingNames, firstIndex, totalIndex, height]

/-- The full frontier restores precisely the omitted old checkpoint word
at a power-of-two prefix. Elsewhere all full-frontier words are explicit. -/
theorem full_shape_eq_explicit {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    subproofShape 0 n m false =
      if pow2 m then (0,m) :: subproofShape 0 n m true else subproofShape 0 n m true := by
  rw [walkShape_eq_subproofShape n m false hm hmn, walkShape_eq_subproofShape n m true hm hmn]
  by_cases hp : pow2 m
  · have hzero := (pow2_iff_stripped_eq_zero hm).mp hp
    simp [verifierShape, hp, hzero]
  · simp [verifierShape, hp]

/-- Every transmitted standard word appears at its prescribed frontier interval. -/
theorem Trace.wireFrontier {m n : ℕ} {earlier : α} {proof : List α}
    (t : Trace node m n (fullWords m earlier proof)) (hm : 0 < m) (hmn : m < n) :
    List.Forall₂ (fun (I : ℕ × ℕ) x => t.newTree.Frontier I.1 I.2 x)
      (subproofShape 0 n m true) proof := by
  let R := fun (I : ℕ × ℕ) x => t.newTree.Frontier I.1 I.2 x
  have h : List.Forall₂ R (subproofShape 0 n m false) (fullWords m earlier proof) := t.newFrontier
  rw [full_shape_eq_explicit hm hmn, fullWords] at h
  by_cases hp : pow2 m
  · rw [if_pos hp, if_pos hp] at h
    exact (List.forall₂_cons.mp h).2
  · simpa [hp] using h

/-- The sole additional opaque input is the authenticated seed when its
position is omitted from the transmitted vector. -/
theorem Trace.frontier_iff_input {m n i j : ℕ} {earlier v : α} {proof : List α}
    (t : Trace node m n (fullWords m earlier proof)) (hm : 0 < m) (hmn : m < n) :
    t.newTree.Frontier i j v ↔ (pow2 m ∧ i = 0 ∧ j = m ∧ v = earlier) ∨
      ((i,j),v) ∈ (subproofShape 0 n m true).zip proof := by
  rw [t.frontier_iff_mem, full_shape_eq_explicit hm hmn, fullWords]
  by_cases hp : pow2 m <;> simp [hp, and_assoc]

/-- Forward derivations for the explicit words and the old checkpoint supply
the exact interval and value of every atom used by the verifier. -/
theorem Trace.derive_frontier {m n i j : ℕ} {earlier x : α} {proof : List α} {atoms : Seeds α}
    (t : Trace node m n (fullWords m earlier proof)) (hm : 0 < m) (hmn : m < n)
    (old : Derives node atoms 0 m earlier)
    (words : List.Forall₂ (fun (I : ℕ × ℕ) v => Derives node atoms I.1 I.2 v)
      (subproofShape 0 n m true) proof)
    (atom : t.newTree.Frontier i j x) : Derives node atoms i j x := by
  rcases (t.frontier_iff_input hm hmn).mp atom with ⟨_, rfl, rfl, rfl⟩ | named
  · exact old
  · exact List.forall₂_zip words named

private def readSeeded {m n : ℕ} (hm : 0 < m) (hmn : m < n) (seed : α) (siblings : List α)
    (len : (siblingNames m n).length = siblings.length) :
    {t : Trace node m n (seed :: siblings) //
      runWalk node (seed, seed) (firstIndex m) (totalIndex m n) siblings =
        some (t.oldRoot, t.newRoot, 0, 0)} := by
  have hend : (firstIndex m + 1) * 2 ^ height m = m := by
    have h := trailingOnes_decompose (m - 1)
    rw [Nat.mul_comm]
    unfold firstIndex height
    omega
  have hstart : seedStart m < m := (Nat.div_mul_le_self (m - 1) (2 ^ height m)).trans_lt (by omega)
  have plan := schedule hm hmn.le (height m) (firstIndex m) (totalIndex m n) rfl rfl
  rw [hend, min_eq_left hmn.le] at plan
  obtain ⟨t, hrun⟩ := readSchedule plan (seedTrees (node := node) hstart seed) siblings len
  have atoms : ∀ i j x, t.newTree.Frontier i j x ↔
      ((i,j),x) ∈ (subproofShape 0 n m false).zip (seed :: siblings) := by
    intro i j x
    rw [t.newAtoms, seeded_shape hm hmn]
    rfl
  refine ⟨{
    oldRoot := t.oldRoot
    newRoot := t.newRoot
    oldTree := t.oldTree
    newTree := t.newTree
    frontier_iff_mem := atoms
    oldFrontier_iff := t.oldAtoms
    newFrontier := List.forall₂_iff_zip.mpr ⟨by simp [seeded_shape hm hmn, len],
      fun h => (atoms _ _ _).mpr h⟩
    frontier_side := fun i j x ha =>
      (shape_word_bounds hm hmn.le (List.of_mem_zip ((atoms i j x).mp ha)).1).2.2.2
  }, hrun⟩

private theorem walkAccept_iff_roots {m n : ℕ} {earlier later seed old new : α} {path : List α}
    (run : runWalk node (seed,seed) (firstIndex m) (totalIndex m n) path =
      some (old,new,0,0)) :
    walkAccept node m n earlier later seed path ↔ old = earlier ∧ new = later := by
  unfold walkAccept
  rw [run]
  constructor
  · rintro ⟨o, v, f, h, ho, hn⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.trans ho, h.2.1.trans hn⟩
  · rintro ⟨ho, hn⟩
    exact ⟨old, new, 0, rfl, ho, hn⟩

/-- Reconstruct both partial trees from a strict, exact-length standard
vector and its earlier head. The verifier accepts exactly their two roots. -/
def evaluate_trace {m n : ℕ} (hm : 0 < m) (hmn : m < n) (earlier : α) (proof : List α)
    (len : proof.length = (subproofShape 0 n m true).length) :
    {t : Trace node m n (fullWords m earlier proof) //
      ∀ later, verify node m n earlier later proof ↔ t.oldRoot = earlier ∧ t.newRoot = later} := by
  rw [walkShape_eq_subproofShape n m true hm hmn] at len
  by_cases hp : pow2 m
  · have lengthOk : (siblingNames m n).length = proof.length := by
      simpa [verifierShape, hp, siblingNames, firstIndex, totalIndex, height] using len.symm
    obtain ⟨t, run⟩ := readSeeded (node := node) hm hmn earlier proof lengthOk
    rw [fullWords, if_pos hp]
    refine ⟨t, fun later => ?_⟩
    unfold verify
    rw [if_neg (by omega), if_neg (by omega), if_pos hp]
    exact walkAccept_iff_roots run
  · cases proof with
    | nil => simp [verifierShape, hp] at len
    | cons seed path =>
      have lengthOk : (siblingNames m n).length = path.length := by
        simpa [verifierShape, hp, siblingNames, firstIndex, totalIndex, height] using len.symm
      obtain ⟨t, run⟩ := readSeeded (node := node) hm hmn seed path lengthOk
      rw [fullWords, if_neg hp]
      refine ⟨t, fun later => ?_⟩
      unfold verify
      rw [if_neg (by omega), if_neg (by omega), if_neg hp]
      exact walkAccept_iff_roots run

/-- Extract the certified partial trees directly from arbitrary independently
verified wire evidence. Acceptance enforces the length at this entry point. -/
def trace_of_verified {m n : ℕ} {earlier later : α} {proof : List α}
    (hm : 0 < m) (hmn : m < n) (accepted : verify node m n earlier later proof) :
    {t : Trace node m n (fullWords m earlier proof) // t.oldRoot = earlier ∧ t.newRoot = later} := by
  have len := (verify_length node hm hmn accepted).trans (shapeLen_eq_consistencyLength hm hmn).symm
  obtain ⟨t, check⟩ := evaluate_trace (node := node) hm hmn earlier proof len
  exact ⟨t, (check later).mp accepted⟩

/-- Arbitrary derived standard words pass the actual endpoint verifier when
both named heads have derivations from the same consistent atoms. -/
theorem verify_of_derived_words {m n : ℕ} {earlier later : α} {proof : List α} {atoms : Seeds α}
    (hm : 0 < m) (hmn : m < n) (consistent : ClosureConsistent node atoms)
    (old : Derives node atoms 0 m earlier) (new : Derives node atoms 0 n later)
    (words : List.Forall₂ (fun (I : ℕ × ℕ) x => Derives node atoms I.1 I.2 x)
      (subproofShape 0 n m true) proof) : verify node m n earlier later proof := by
  obtain ⟨t, check⟩ := evaluate_trace (node := node) hm hmn earlier proof words.length_eq.symm
  have newAtoms : ∀ i j x, t.newTree.Frontier i j x → Derives node atoms i j x :=
    fun _ _ _ atom => t.derive_frontier hm hmn old words atom
  have oldAtoms : ∀ i j x, t.oldTree.Frontier i j x → Derives node atoms i j x :=
    fun i j x h => newAtoms i j x ((t.oldFrontier_iff i j x).mp h).1
  exact (check later).mpr
    ⟨consistent _ _ _ _ (t.oldTree.root_derives_from_frontier.substitute oldAtoms) old,
      consistent _ _ _ _ (t.newTree.root_derives_from_frontier.substitute newAtoms) new⟩

end Minerva.Experiments.HistoryTreeSplice

/-- info: 'Minerva.Experiments.HistoryTreeSplice.fullWords' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.fullWords

/-- info: 'Minerva.Experiments.HistoryTreeSplice.Trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Trace

/--
info: 'Minerva.Experiments.HistoryTreeSplice.full_shape_eq_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.full_shape_eq_explicit

/-- info: 'Minerva.Experiments.HistoryTreeSplice.Trace.wireFrontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Trace.wireFrontier

/--
info: 'Minerva.Experiments.HistoryTreeSplice.Trace.frontier_iff_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Trace.frontier_iff_input

/-- info: 'Minerva.Experiments.HistoryTreeSplice.Trace.derive_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Trace.derive_frontier

/-- info: 'Minerva.Experiments.HistoryTreeSplice.evaluate_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.evaluate_trace

/-- info: 'Minerva.Experiments.HistoryTreeSplice.trace_of_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.trace_of_verified

/--
info: 'Minerva.Experiments.HistoryTreeSplice.verify_of_derived_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.verify_of_derived_words

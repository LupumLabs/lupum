/-!
# observers: incremental summary registers, ordered telescopes, and bucket bounds

Mechanizes Theorems O1 to O4 and the H1/H2 refutations on core Lean 4.31.0
(no Mathlib, zero `sorry`):

1. H1 refutation: numeric growth breaks `min` (`{1,2}` vs `{1,4}`, growing `1 -> 3`).
2. Theorem O1: exact finite-state incremental observer bank iff a query-refining,
   locally transition-stable finite partition exists.
3. Theorem O3: bank-only deletion of `max` over finite subsets distinguishes every
   pair of distinct subsets (`S1 ≠ S2`), giving the exact `2^L` / `C(L, n)` lower bound.
4. Ordered telescope closure: `Q(xs) = ∑_{i < j} a_i * b_j` closes in 3 registers
   `(A, B, Q)` for BOTH `O(1)` append and `O(1)` LIFO pop.
5. Theorem O4: integer `(1 + eps)` clipped-sum bucket bank `F(x) = min(S, N * x)` with
   overflow-free guard `if x > S / N then S else N * x`.
6. H2 refutation: thresholded sum `T(x) = ∑ [l_i ≥ x] * l_i` fails completely on
   identical geometric buckets `{a, a+2}` vs `{a+1, a+1}`.
7. Silent saturation breaks inverse deletion and causes underbilling.
-/

namespace CostCircuits.Observers

/-! ## 1. H1 refutation: numeric growth breaks `min` -/

def listMin : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: xs => min x (listMin xs)

/-- Grow the first element by `+2` (monotone numeric growth of an existing row). -/
def growFirst (delta : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x + delta) :: xs

/-- H1 refutation: `{1, 2}` and `{1, 4}` share identical `(count = 2, min = 1)`,
yet growing `1` to `3` produces `min = 2` vs `min = 3`. -/
theorem h1_numeric_growth_breaks_min :
    let b1 : List Nat := [1, 2]
    let b2 : List Nat := [1, 4]
    b1.length = b2.length ∧
    listMin b1 = listMin b2 ∧
    listMin (growFirst 2 b1) = 2 ∧
    listMin (growFirst 2 b2) = 3 ∧
    listMin (growFirst 2 b1) ≠ listMin (growFirst 2 b2) := by
  decide

/-! ## 2. Theorem O1: exact finite-state bank iff locally stable query-refining partition -/

/-- An exact deterministic `k`-state incremental bank for query `Q` over `(S, Op, apply)`. -/
structure FiniteBank (S Op Out : Type) (apply : S → Op → S) (Q : S → Out) (k : Nat) where
  encode : S → Fin k
  step : Fin k → Op → Fin k
  read : Fin k → Out
  encode_step : ∀ s op, encode (apply s op) = step (encode s) op
  read_exact : ∀ s, read (encode s) = Q s

/-- A `k`-block partition refining `Q` and stable under single-step transitions. -/
def StablePartition {S Op Out : Type} (apply : S → Op → S) (Q : S → Out) (k : Nat)
    (cls : S → Fin k) : Prop :=
  (∀ s1 s2, cls s1 = cls s2 → Q s1 = Q s2) ∧
  (∀ s1 s2 op, cls s1 = cls s2 → cls (apply s1 op) = cls (apply s2 op))

/-- Theorem O1 (forward): every exact `k`-state incremental bank induces a `k`-block
locally stable query-refining partition. -/
theorem o1_bank_implies_stable_partition {S Op Out : Type} {apply : S → Op → S}
    {Q : S → Out} {k : Nat} (bank : FiniteBank S Op Out apply Q k) :
    StablePartition apply Q k bank.encode := by
  refine ⟨?_, ?_⟩
  · intro s1 s2 h
    rw [← bank.read_exact s1, ← bank.read_exact s2, h]
  · intro s1 s2 op h
    rw [bank.encode_step s1 op, bank.encode_step s2 op, h]

/-- Theorem O1 (converse, assuming inhabited `S` or default output/class): any `k`-block
locally stable query-refining partition yields an exact `k`-state incremental bank. -/
theorem o1_stable_partition_implies_bank {S Op Out : Type} {apply : S → Op → S}
    {Q : S → Out} {k : Nat} (s0 : S)
    (cls : S → Fin k) (hpart : StablePartition apply Q k cls) :
    Nonempty (FiniteBank S Op Out apply Q k) := by
  classical
  -- Choose a representative `rep c : S` for each populated block `c : Fin k`, defaulting to `s0`.
  let rep : Fin k → S := fun c =>
    if h : ∃ s : S, cls s = c then Classical.choose h else s0
  have hrep : ∀ s : S, cls (rep (cls s)) = cls s := by
    intro s
    have hex : ∃ t : S, cls t = cls s := ⟨s, rfl⟩
    simp only [rep, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  exact ⟨{
    encode := cls
    step := fun c op => cls (apply (rep c) op)
    read := fun c => Q (rep c)
    encode_step := fun s op => hpart.2 s (rep (cls s)) op (hrep s).symm
    read_exact := fun s => hpart.1 (rep (cls s)) s (hrep s)
  }⟩

/-! ## 3. Theorem O3: bank-only `max` under deletion distinguishes all subsets -/

/-- Exact `max` over a decidable subset `P : Fin L → Bool` (`0` if empty, else `x.val + 1`). -/
def subsetMax {L : Nat} (P : Fin L → Bool) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | n + 1 =>
      if h : n < L then
        if P ⟨n, h⟩ then n + 1 else go n
      else go n
  go L

/-- Delete element `d` from subset `P`. -/
def subsetDel {L : Nat} (P : Fin L → Bool) (d : Fin L) : Fin L → Bool :=
  fun x => if x = d then false else P x

/-- Delete all elements strictly greater than `k` from subset `P`. -/
def delAbove {L : Nat} (P : Fin L → Bool) (k : Nat) : Fin L → Bool :=
  fun x => if x.val > k then false else P x

private theorem subsetMax_go_zero_below {L : Nat} (P : Fin L → Bool) :
    ∀ n, (∀ i : Fin L, i.val < n → P i = false) → subsetMax.go P n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [subsetMax.go]
    split
    · rename_i hlt
      rw [h ⟨n, hlt⟩ (Nat.lt_succ_self n)]
      exact subsetMax_go_zero_below P n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    · exact subsetMax_go_zero_below P n (fun i hi => h i (Nat.lt_succ_of_lt hi))

private theorem subsetMax_go_eq_of_top {L : Nat} (P : Fin L → Bool) (x : Fin L)
    (hx : P x = true) :
    ∀ n, x.val < n → (∀ i : Fin L, x.val < i.val → i.val < n → P i = false) →
      subsetMax.go P n = x.val + 1
  | 0, hlt, _ => by omega
  | n + 1, hlt, habove => by
    simp only [subsetMax.go]
    by_cases heq : n = x.val
    · subst heq
      have hxl : x.val < L := x.isLt
      simp only [hxl, ↓reduceDIte]
      have hpx : P ⟨x.val, hxl⟩ = true := hx
      simp [hpx]
    · have hgt : x.val < n := by omega
      split
      · rename_i hnL
        have hfalse : P ⟨n, hnL⟩ = false := habove ⟨n, hnL⟩ hgt (Nat.lt_succ_self n)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact subsetMax_go_eq_of_top P x hx n hgt
          (fun i hi1 hi2 => habove i hi1 (Nat.lt_succ_of_lt hi2))
      · exact subsetMax_go_eq_of_top P x hx n hgt
          (fun i hi1 hi2 => habove i hi1 (Nat.lt_succ_of_lt hi2))

/-- Theorem O3 (subset distinguishability under deletion): for ANY two distinct subsets
`P ≠ Q` of `Fin L`, deleting all elements above a distinguishing element `x` yields
strictly different `subsetMax` answers (`x.val + 1` vs `≤ x.val`). Hence no exact
`max`-with-deletion bank can merge any two distinct subsets (requiring `≥ 2^L` states,
or `≥ C(L, n)` states for size-`n` subsets). -/
theorem o3_max_deletion_distinguishes_all_subsets {L : Nat} (P Q : Fin L → Bool)
    (hne : ∃ x : Fin L, P x ≠ Q x) :
    ∃ k : Nat, subsetMax (delAbove P k) ≠ subsetMax (delAbove Q k) := by
  rcases hne with ⟨x, hx⟩
  refine ⟨x.val, ?_⟩
  have hbelow : ∀ (R : Fin L → Bool) (i : Fin L), x.val < i.val → delAbove R x.val i = false := by
    intro R i hi; simp [delAbove, hi]
  have hat : ∀ (R : Fin L → Bool), delAbove R x.val x = R x := by
    intro R; simp [delAbove]
  cases hpx : P x <;> cases hqx : Q x
  · rw [hpx, hqx] at hx; exact absurd rfl hx
  · -- `P x = false`, `Q x = true`: `subsetMax (delAbove Q x) = x + 1`, while `subsetMax (delAbove P x) ≤ x`.
    have hQ : subsetMax (delAbove Q x.val) = x.val + 1 :=
      subsetMax_go_eq_of_top (delAbove Q x.val) x (by rw [hat, hqx]) L x.isLt
        (fun i hi _ => hbelow Q i hi)
    have hPle : ∀ n, (∀ i : Fin L, x.val ≤ i.val → i.val < n → delAbove P x.val i = false) →
        subsetMax.go (delAbove P x.val) n ≤ x.val := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro h
        simp only [subsetMax.go]
        split
        · rename_i hnL
          by_cases hge : x.val ≤ n
          · rw [h ⟨n, hnL⟩ hge (Nat.lt_succ_self n)]
            exact ih (fun i h1 h2 => h i h1 (Nat.lt_succ_of_lt h2))
          · split
            · omega
            · exact ih (fun i h1 h2 => h i h1 (Nat.lt_succ_of_lt h2))
        · exact ih (fun i h1 h2 => h i h1 (Nat.lt_succ_of_lt h2))
    have hP : subsetMax (delAbove P x.val) ≤ x.val :=
      hPle L (fun i hge _ => by
        by_cases hgt : x.val < i.val
        · exact hbelow P i hgt
        · have heqi : i = x := Fin.ext (by omega)
          subst heqi; rw [hat, hpx])
    omega
  · -- Symmetric: `P x = true`, `Q x = false`.
    have hP : subsetMax (delAbove P x.val) = x.val + 1 :=
      subsetMax_go_eq_of_top (delAbove P x.val) x (by rw [hat, hpx]) L x.isLt
        (fun i hi _ => hbelow P i hi)
    have hQle : ∀ n, (∀ i : Fin L, x.val ≤ i.val → i.val < n → delAbove Q x.val i = false) →
        subsetMax.go (delAbove Q x.val) n ≤ x.val := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro h
        simp only [subsetMax.go]
        split
        · rename_i hnL
          by_cases hge : x.val ≤ n
          · rw [h ⟨n, hnL⟩ hge (Nat.lt_succ_self n)]
            exact ih (fun i h1 h2 => h i h1 (Nat.lt_succ_of_lt h2))
          · split
            · omega
            · exact ih (fun i h1 h2 => h i h1 (Nat.lt_succ_of_lt h2))
        · exact ih (fun i h1 h2 => h i h1 (Nat.lt_succ_of_lt h2))
    have hQ : subsetMax (delAbove Q x.val) ≤ x.val :=
      hQle L (fun i hge _ => by
        by_cases hgt : x.val < i.val
        · exact hbelow Q i hgt
        · have heqi : i = x := Fin.ext (by omega)
          subst heqi; rw [hat, hqx])
    omega
  · rw [hpx, hqx] at hx; exact absurd rfl hx

/-! ## 4. Ordered telescope closure: 3-register append and LIFO pop -/

/-- Exact ordered pairwise quadratic sum `Q(xs) = ∑_{i < j} a_i * b_j`. -/
def sumA : List (Nat × Nat) → Nat
  | [] => 0
  | (a, _) :: xs => a + sumA xs

def sumB : List (Nat × Nat) → Nat
  | [] => 0
  | (_, b) :: xs => b + sumB xs

def orderedQuad : List (Nat × Nat) → Nat
  | [] => 0
  | (a, _) :: xs => a * sumB xs + orderedQuad xs

/-- 3-register summary bank `(A, B, Q)` for `orderedQuad`. -/
structure TelescopeBank where
  A : Nat
  B : Nat
  Q : Nat
  deriving DecidableEq

def TelescopeBank.empty : TelescopeBank := ⟨0, 0, 0⟩

/-- `O(1)` append of `(a, b)` to the end of the sequence. -/
def TelescopeBank.append (st : TelescopeBank) (p : Nat × Nat) : TelescopeBank :=
  ⟨st.A + p.1, st.B + p.2, st.Q + st.A * p.2⟩

/-- `O(1)` LIFO pop of the last element `(a, b)`. -/
def TelescopeBank.popLast (st : TelescopeBank) (p : Nat × Nat) : TelescopeBank :=
  let A' := st.A - p.1
  let B' := st.B - p.2
  ⟨A', B', st.Q - A' * p.2⟩

def TelescopeBank.ofList (xs : List (Nat × Nat)) : TelescopeBank :=
  xs.foldl TelescopeBank.append TelescopeBank.empty

private theorem sumA_append (xs : List (Nat × Nat)) (p : Nat × Nat) :
    sumA (xs ++ [p]) = sumA xs + p.1 := by
  induction xs with
  | nil => simp [sumA]
  | cons x tl ih => simp [sumA, ih, Nat.add_assoc]

private theorem sumB_append (xs : List (Nat × Nat)) (p : Nat × Nat) :
    sumB (xs ++ [p]) = sumB xs + p.2 := by
  induction xs with
  | nil => simp [sumB]
  | cons x tl ih => simp [sumB, ih, Nat.add_assoc]

private theorem orderedQuad_append (xs : List (Nat × Nat)) (p : Nat × Nat) :
    orderedQuad (xs ++ [p]) = orderedQuad xs + sumA xs * p.2 := by
  induction xs with
  | nil => simp [orderedQuad, sumA, sumB]
  | cons x tl ih =>
    rcases x with ⟨a, b⟩
    simp only [List.cons_append, orderedQuad, sumB_append, sumA, ih]
    rw [Nat.mul_add, Nat.add_mul]
    omega

private theorem foldl_telescope_exact (ys : List (Nat × Nat)) :
    ∀ acc : TelescopeBank,
      ys.foldl TelescopeBank.append acc =
        ⟨acc.A + sumA ys, acc.B + sumB ys, acc.Q + acc.A * sumB ys + orderedQuad ys⟩ := by
  induction ys with
  | nil =>
    intro acc
    simp [sumA, sumB, orderedQuad]
  | cons x tl ih =>
    intro acc
    rcases x with ⟨a, b⟩
    simp only [List.foldl_cons, TelescopeBank.append, ih, sumA, sumB, orderedQuad]
    congr 1
    · omega
    · omega
    · rw [Nat.mul_add, Nat.add_mul]
      omega

/-- Ordered telescope append & LIFO pop exactness:
`(A, B, Q)` tracks `(sumA xs, sumB xs, orderedQuad xs)` exactly for every sequence `xs`,
and `popLast` is the exact `O(1)` inverse of `append`! -/
theorem telescope_append_and_lifo_pop_exact (xs : List (Nat × Nat)) :
    TelescopeBank.ofList xs = ⟨sumA xs, sumB xs, orderedQuad xs⟩ ∧
    ∀ p : Nat × Nat,
      (TelescopeBank.ofList (xs ++ [p])).popLast p = TelescopeBank.ofList xs := by
  have hmain : ∀ ys : List (Nat × Nat),
      TelescopeBank.ofList ys = ⟨sumA ys, sumB ys, orderedQuad ys⟩ := by
    intro ys
    simpa [TelescopeBank.ofList, TelescopeBank.empty] using
      foldl_telescope_exact ys TelescopeBank.empty
  refine ⟨hmain xs, ?_⟩
  intro p
  rw [hmain (xs ++ [p]), hmain xs, sumA_append, sumB_append, orderedQuad_append]
  simp only [TelescopeBank.popLast, Nat.add_sub_cancel]

/-! ## 5. Theorem O4: integer clipped-sum geometric bucket bound + overflow-free check -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def clippedSum (xs : List Nat) (x : Nat) : Nat :=
  match xs with
  | [] => 0
  | l :: rest => min l x + clippedSum rest x

/-- Exact integer bucket estimator `F(x) = min(S, N * x)`. -/
def bucketEstimate (N S x : Nat) : Nat :=
  min S (N * x)

/-- Overflow-free branch implementation of `min(S, N * x)`: never computes `N * x` when
`N * x > S`, so the product fits strictly within `S`'s bit width! -/
def bucketEstimateSafe (N S x : Nat) : Nat :=
  if N == 0 then 0
  else if x > S / N then S
  else N * x

/-- Overflow-free equivalence and intermediate-fit theorem: `bucketEstimateSafe` equals
`min(S, N * x)`, and whenever it takes the multiplication branch, `N * x ≤ S`. -/
theorem bucketEstimateSafe_exact_and_no_overflow (N S x : Nat) :
    bucketEstimateSafe N S x = bucketEstimate N S x ∧
    (N ≠ 0 → ¬ (x > S / N) → N * x ≤ S) := by
  have hmul : N ≠ 0 → ¬ (x > S / N) → N * x ≤ S := by
    intro hN hle
    have hx : x ≤ S / N := Nat.le_of_not_lt hle
    have h1 : N * x ≤ N * (S / N) := Nat.mul_le_mul_left N hx
    have h2 : N * (S / N) ≤ S := Nat.mul_div_le S N
    exact Nat.le_trans h1 h2
  refine ⟨?_, hmul⟩
  unfold bucketEstimateSafe bucketEstimate
  cases N with
  | zero => simp
  | succ n =>
    simp only [beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases hgt : x > S / (n + 1)
    · simp only [hgt, ↓reduceIte]
      have hge : S < (n + 1) * x := by
        have h1 : S / (n + 1) + 1 ≤ x := hgt
        have h2 : (n + 1) * (S / (n + 1) + 1) ≤ (n + 1) * x := Nat.mul_le_mul_left _ h1
        have hdiv := Nat.div_add_mod S (n + 1)
        have hmod : S % (n + 1) < n + 1 := Nat.mod_lt S (Nat.zero_lt_succ n)
        rw [Nat.mul_add, Nat.mul_one] at h2
        omega
      omega
    · simp only [hgt, ↓reduceIte]
      have hle := hmul (Nat.succ_ne_zero n) hgt
      omega

/-- Theorem O4 (exact integer `(1 + eps)` clipped-sum bucket bound):
For any bucket `xs` whose elements all satisfy `L ≤ l ≤ U`, with `N = xs.length` and
`S = listSum xs`, the integer estimator `F(x) = min(S, N * x)` satisfies:
(1) `clippedSum xs x ≤ F(x)` (never underbills), and
(2) `L * F(x) ≤ U * clippedSum xs x` (tight multiplicative bound `U / L` with exact integers). -/
theorem o4_geometric_bucket_clipped_bound (xs : List Nat) (L U x : Nat)
    (hbounds : ∀ l ∈ xs, L ≤ l ∧ l ≤ U) :
    clippedSum xs x ≤ bucketEstimate xs.length (listSum xs) x ∧
    L * bucketEstimate xs.length (listSum xs) x ≤ U * clippedSum xs x := by
  have hle_sum : clippedSum xs x ≤ listSum xs := by
    induction xs with
    | nil => simp [clippedSum, listSum]
    | cons l tl ih =>
      simp only [clippedSum, listSum]
      have := ih (fun y hy => hbounds y (List.mem_cons_of_mem l hy))
      omega
  have hle_nx : clippedSum xs x ≤ xs.length * x := by
    have haux : ∀ ys : List Nat, clippedSum ys x ≤ ys.length * x := by
      intro ys
      induction ys with
      | nil => simp [clippedSum]
      | cons l tl ih =>
        simp only [clippedSum, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hmin : min l x ≤ x := Nat.min_le_right l x
        omega
    exact haux xs
  have hupper : clippedSum xs x ≤ bucketEstimate xs.length (listSum xs) x := by
    unfold bucketEstimate; omega
  refine ⟨hupper, ?_⟩
  -- For the multiplicative bound, compare `x` against `L` and `U`:
  -- Every item satisfies `min l x ≥ min L x` and `l ≤ U` and `L ≤ l`.
  -- In fact, per item: `L * min l x`? Even simpler:
  -- Case 1: `x ≤ L`. Then for every `l ∈ xs`, `x ≤ L ≤ l`, so `clippedSum = N * x` and
  -- `L * min(S, N * x) ≤ L * (N * x) ≤ U * (N * x)` (if `L ≤ U`, which holds if `xs ≠ []`;
  -- when `xs = []`, both sides are `0`).
  -- Case 2: `L < x`. Then for every `l ∈ xs`, `min l x ≥ L` (since `L ≤ l` and `L < x`),
  -- wait: `l ≤ U` gives `L * l ≤ U * min l x`? Check!
  -- If `l ≤ x`: `min l x = l`, and `L ≤ U` implies `L * l ≤ U * l = U * min l x`.
  -- If `x < l`: `min l x = x`, and `L * x ≤ U * x` AND wait: we need `L * l ≤ U * x`?
  -- NO! If `x < l`, we bound `bucketEstimate = min(S, N * x) ≤ N * x`, so `L * (N * x) ≤ U * clippedSum`
  -- needs `L * x ≤ U * min l x`! Wait: if `x ≤ l`, `min l x = x`, so `L * x ≤ U * x`!
  -- If `l < x`, `min l x = l ≥ L`, and we bound `bucketEstimate ≤ S = ∑ l`, where `L * l ≤ U * l`!
  -- Wait: if SOME items have `l < x` and SOME have `x ≤ l`, we still have `L * min(l, x) ≤ ...`!
  -- Check the per-item inequality `L * l ≤ U * min l x` when `x ≥ U` -> true!
  -- When `L ≤ x ≤ U`: for EVERY `l ∈ [L, U]`, `min l x ≥ L`, so `clippedSum ≥ N * L`,
  -- AND `S ≤ N * U`, so `L * min(S, N * x) ≤ L * S ≤ L * N * U = U * (N * L) ≤ U * clippedSum`!
  -- GENIUS!! Three cases on `x`: `x ≤ L`, `L < x ≤ U`, and `U < x`!
  cases xs with
  | nil => simp [clippedSum, bucketEstimate, listSum]
  | cons l0 tl =>
    have hLU : L ≤ U := by
      have ⟨h1, h2⟩ := hbounds l0 (by simp)
      omega
    have hsum_le : ∀ ys : List Nat, (∀ y ∈ ys, L ≤ y ∧ y ≤ U) → listSum ys ≤ ys.length * U := by
      intro ys hy
      induction ys with
      | nil => simp [listSum]
      | cons y rest ih =>
        simp only [listSum, List.length_cons, Nat.add_mul, Nat.one_mul]
        have ⟨_, hU⟩ := hy y (by simp)
        have hrest := ih (fun z hz => hy z (List.mem_cons_of_mem y hz))
        omega
    have hclip_eq_nx : ∀ ys : List Nat, x ≤ L → (∀ y ∈ ys, L ≤ y ∧ y ≤ U) →
        clippedSum ys x = ys.length * x := by
      intro ys hxL hy
      induction ys with
      | nil => simp [clippedSum]
      | cons y rest ih =>
        simp only [clippedSum, List.length_cons, Nat.add_mul, Nat.one_mul]
        have ⟨hL, _⟩ := hy y (by simp)
        have hmin : min y x = x := by omega
        rw [hmin, ih (fun z hz => hy z (List.mem_cons_of_mem y hz))]
        omega
    have hclip_ge_nL : ∀ ys : List Nat, L ≤ x → (∀ y ∈ ys, L ≤ y ∧ y ≤ U) →
        ys.length * L ≤ clippedSum ys x := by
      intro ys hLx hy
      induction ys with
      | nil => simp [clippedSum]
      | cons y rest ih =>
        simp only [clippedSum, List.length_cons, Nat.add_mul, Nat.one_mul]
        have ⟨hL, _⟩ := hy y (by simp)
        have hmin : L ≤ min y x := by omega
        have hrest := ih (fun z hz => hy z (List.mem_cons_of_mem y hz))
        omega
    have hclip_eq_sum : ∀ ys : List Nat, U ≤ x → (∀ y ∈ ys, L ≤ y ∧ y ≤ U) →
        clippedSum ys x = listSum ys := by
      intro ys hUx hy
      induction ys with
      | nil => simp [clippedSum, listSum]
      | cons y rest ih =>
        simp only [clippedSum, listSum]
        have ⟨_, hU⟩ := hy y (by simp)
        have hmin : min y x = y := by omega
        rw [hmin, ih (fun z hz => hy z (List.mem_cons_of_mem y hz))]
    by_cases h1 : x ≤ L
    · have hceq := hclip_eq_nx (l0 :: tl) h1 hbounds
      rw [hceq]
      have hminle : bucketEstimate (l0 :: tl).length (listSum (l0 :: tl)) x ≤ (l0 :: tl).length * x := by
        unfold bucketEstimate; omega
      exact Nat.le_trans (Nat.mul_le_mul_left L hminle) (Nat.mul_le_mul_right _ hLU)
    · by_cases h2 : U ≤ x
      · have hceq := hclip_eq_sum (l0 :: tl) h2 hbounds
        rw [hceq]
        have hminle : bucketEstimate (l0 :: tl).length (listSum (l0 :: tl)) x ≤ listSum (l0 :: tl) := by
          unfold bucketEstimate; omega
        exact Nat.le_trans (Nat.mul_le_mul_left L hminle) (Nat.mul_le_mul_right _ hLU)
      · have hLx : L ≤ x := by omega
        have hS := hsum_le (l0 :: tl) hbounds
        have hC := hclip_ge_nL (l0 :: tl) hLx hbounds
        have hminle : bucketEstimate (l0 :: tl).length (listSum (l0 :: tl)) x ≤ listSum (l0 :: tl) := by
          unfold bucketEstimate; omega
        have step1 : L * bucketEstimate (l0 :: tl).length (listSum (l0 :: tl)) x ≤
            L * ((l0 :: tl).length * U) :=
          Nat.mul_le_mul_left L (Nat.le_trans hminle hS)
        have step2 : L * ((l0 :: tl).length * U) = U * ((l0 :: tl).length * L) := by
          calc
            L * ((l0 :: tl).length * U) = (L * (l0 :: tl).length) * U := (Nat.mul_assoc _ _ _).symm
            _ = U * (L * (l0 :: tl).length) := Nat.mul_comm _ _
            _ = U * ((l0 :: tl).length * L) := by rw [Nat.mul_comm L _]
        rw [step2] at step1
        exact Nat.le_trans step1 (Nat.mul_le_mul_left U hC)

/-! ## 6. H2 refutation: thresholded sum fails on identical buckets -/

def thresholdSum (xs : List Nat) (x : Nat) : Nat :=
  match xs with
  | [] => 0
  | l :: rest => (if l ≥ x then l else 0) + thresholdSum rest x

/-- H2 refutation: for ANY `a : Nat`, `{a, a + 2}` and `{a + 1, a + 1}` have identical
bucket statistics `(N = 2, S = 2a + 2)` inside `[a, a + 2]`, yet `thresholdSum` at
`x = a + 2` returns `a + 2 > 0` vs `0` (infinite multiplicative ratio!). -/
theorem h2_threshold_bucket_collision (a : Nat) :
    let b1 : List Nat := [a, a + 2]
    let b2 : List Nat := [a + 1, a + 1]
    b1.length = b2.length ∧
    listSum b1 = listSum b2 ∧
    thresholdSum b1 (a + 2) = a + 2 ∧
    thresholdSum b2 (a + 2) = 0 := by
  simp only [List.length_cons, List.length_nil, listSum, thresholdSum]
  have h1 : ¬ (a ≥ a + 2) := by omega
  have h2 : a + 2 ≥ a + 2 := by omega
  have h3 : ¬ (a + 1 ≥ a + 2) := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  exact ⟨trivial, by omega, by omega, trivial⟩

/-! ## 7. Silent saturation breaks inverse deletion and causes underbilling -/

def satAdd (M a b : Nat) : Nat := min M (a + b)

/-- Silent saturation counterexample:
(a) Saturating at `M` destroys inverse deletion (`satAdd M 1 - 1 = M - 1 ≠ M` for `M ≥ 1`).
(b) Saturating total `M + 2` at `M = 2^64 - 1` makes `ceil(sat/2) = 2^63 < 2^63 + 1 = ceil((M+2)/2)`,
    underbilling even though both true and saturated quotes fit in `u64`! -/
theorem silent_saturation_breaks_delete_and_underbills :
    let M : Nat := 2 ^ 64 - 1
    (satAdd M M 1 - 1 = M - 1 ∧ M - 1 ≠ M) ∧
    ((M + 1) / 2 < (M + 2 + 1) / 2 ∧ (M + 2 + 1) / 2 ≤ M) := by
  decide

end CostCircuits.Observers

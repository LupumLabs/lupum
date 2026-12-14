/-
The composition algebra of consistency-proof vectors (S636, ruling
R-184).

Three layers close the absorption over the S630 model. The
arithmetic layer proves the exact concatenation gate: the length
equation `L(m,n) + L(n,p) = L(m,p)` holds exactly when the shared
checkpoint `n` is a power of two, and every other join carries a
defect of at least two digest words. The transcript layer proves the
gate collision-independent in both directions: two accepted
transcripts concatenate into an accepted transcript at a power-of-two
join, for every node function and arbitrary digests, and are
wrong-length refused at every other join, for arbitrary claimed
heads. The schedule layer telescopes: the persisted mass of a
checkpoint chain is at least the direct proof length, with equality
exactly when every internal checkpoint is a power of two. R-171's
power-of-two preference is therefore an exact law, house policy for
the history.pin chain, never attributed to the RFC.

The engine is the defect recurrence on the generator's shape length,
rebuilt here as `shapeLen` over the S630 `subproofShape`, with the
false-flag adjustment `U = L + [pow2 m]` carrying the right-subtree
descent. The transcript half rides two transport lemmas over
`runWalk`: below a power-of-two boundary the walk takes the same arms
against the saturated all-ones counter and against any larger
counter, and at index zero the old-side accumulator is inert.

Collision extraction and source/tagged composition live in their dedicated
R-183 modules. The nonaligned interval-forest compositor remains consumer-gated
under R-184. No hash assumption, machine-width claim, or Rust-source claim
enters any statement here (rulings R-112 and R-133).
-/
import MinervaOrder.HistoryTreeCompleteness

namespace MinervaOrder.HistoryTree

/-! ## The shape length

The generator's proof length as a pure recursion on the prefix
boundary and the leaf count. `shapeLen m n whole` is the length of
`subproofShape 0 n m whole`; the three equation lemmas replay the
generator's arms, with the right arm passing through the translation
invariance of the shape. -/

/-- The length of the generator's shape. -/
def shapeLen (m n : ℕ) (whole : Bool) : ℕ := (subproofShape 0 n m whole).length

theorem shapeLen_base {m n : ℕ} {whole : Bool} (h : n ≤ m ∨ n ≤ 1) :
    shapeLen m n whole = if whole then 0 else 1 := by
  unfold shapeLen
  rw [subproofShape_base (by omega : n ≤ m ∨ n - 0 ≤ 1)]
  cases whole <;> simp

theorem shapeLen_left {m n : ℕ} {whole : Bool} (hg : ¬(n ≤ m ∨ n ≤ 1))
    (hb : m ≤ splitCount n) :
    shapeLen m n whole = shapeLen m (splitCount n) whole + 1 := by
  unfold shapeLen
  rw [subproofShape_left (lo := 0) (hi := n) (by omega) (by simpa using hb)]
  simp only [Nat.sub_zero, Nat.zero_add, List.length_append, List.length_singleton]

theorem shapeLen_right {m n : ℕ} {whole : Bool} (hg : ¬(n ≤ m ∨ n ≤ 1))
    (hb : splitCount n < m) :
    shapeLen m n whole = shapeLen (m - splitCount n) (n - splitCount n) false + 1 := by
  have hlt := splitCount_lt (size := n) (by omega)
  unfold shapeLen
  rw [subproofShape_right (lo := 0) (hi := n) (by omega) (by simpa using hb)]
  simp only [Nat.sub_zero, Nat.zero_add]
  have hshift : subproofShape (splitCount n) n m false =
      shiftShape (splitCount n)
        (subproofShape 0 (n - splitCount n) (m - splitCount n) false) := by
    have h := subproofShape_shift (splitCount n) 0 (n - splitCount n)
      (m - splitCount n) false
    have e1 : splitCount n + (n - splitCount n) = n := by omega
    have e2 : splitCount n + (m - splitCount n) = m := by omega
    rwa [Nat.add_zero, e1, e2] at h
  rw [hshift, List.length_append, List.length_singleton]
  simp [shiftShape]

theorem one_le_shapeLen {m n : ℕ} (h1 : 1 ≤ m) (h2 : m < n) (whole : Bool) :
    1 ≤ shapeLen m n whole := by
  have hg : ¬(n ≤ m ∨ n ≤ 1) := by omega
  by_cases hb : m ≤ splitCount n
  · rw [shapeLen_left hg hb]; omega
  · rw [shapeLen_right hg (by omega)]; omega

/-- The split is always a power of two. -/
theorem pow2_splitCount (size : ℕ) : pow2 (splitCount size) :=
  pow2_two_pow (Nat.log 2 (size - 1))

/-- The shape length is the verifier-forced length, through the
walk-shape equivalence. -/
theorem shapeLen_eq_consistencyLength {m n : ℕ} (h1 : 1 ≤ m) (h2 : m < n) :
    shapeLen m n true = consistencyLength m n := by
  unfold shapeLen consistencyLength
  rw [walkShape_eq_subproofShape n m true h1 h2]
  unfold verifierShape
  rw [List.length_append, walkShape_length]
  by_cases hp : pow2 m
  · rw [if_pos ⟨rfl, hp⟩, if_pos hp, List.length_nil]
  · rw [if_neg (fun hc => hp hc.2), if_neg hp, List.length_singleton]

/-! ## The false-flag adjustment

`SUBPROOF` with the false flag emits the anchor even for a
power-of-two prefix; every other pair is unchanged. This is the exact
adjustment the right-subtree descent of the defect recurrence
spends. -/

theorem shapeLen_false_eq : ∀ n m, 1 ≤ m → m < n →
    shapeLen m n false = shapeLen m n true + (if pow2 m then 1 else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m h1 h2
    have hg : ¬(n ≤ m ∨ n ≤ 1) := by omega
    have hkdef : splitCount n = 2 ^ Nat.log 2 (n - 1) := rfl
    have hklt := splitCount_lt (size := n) (by omega)
    have hkpos := splitCount_pos n
    have hk2 := le_two_mul_splitCount (size := n) (by omega)
    rcases lt_trichotomy m (splitCount n) with hlt | heq | hgt
    · rw [shapeLen_left (whole := false) hg (le_of_lt hlt),
        shapeLen_left (whole := true) hg (le_of_lt hlt),
        ih (splitCount n) hklt m h1 hlt]
      split_ifs <;> omega
    · have hpow : pow2 m := by rw [heq]; exact pow2_splitCount n
      rw [shapeLen_left (whole := false) hg (le_of_eq heq),
        shapeLen_left (whole := true) hg (le_of_eq heq),
        shapeLen_base (whole := false) (by omega : splitCount n ≤ m ∨ splitCount n ≤ 1),
        shapeLen_base (whole := true) (by omega : splitCount n ≤ m ∨ splitCount n ≤ 1)]
      simp [hpow]
    · have hp2 : (2 : ℕ) ^ (Nat.log 2 (n - 1) + 1) = 2 * 2 ^ Nat.log 2 (n - 1) := by
        rw [pow_succ]; ring
      have hnp : ¬pow2 m :=
        not_pow2_of_between (q := Nat.log 2 (n - 1)) (by omega) (by omega)
      rw [shapeLen_right (whole := false) hg hgt,
        shapeLen_right (whole := true) hg hgt]
      simp [hnp]

/-! ## The defect recurrence and the exact gate

For a strict triple `m < n < p` with `n` a power of two the lengths
add; this is S630's `consistencyLength_pow2_add`, transported to the
shape. For every other `n` the defect is at least two: the recurrence
descends the top split of `p`, and the shortfall is created either by
the anchor the nonaligned midpoint forces or by the doubled top
sibling of an aligned right-subtree image. -/

theorem shapeLen_add_of_pow2 {a b c : ℕ} (h1 : 1 ≤ a) (h2 : a < b) (h3 : b < c)
    (hb : pow2 b) :
    shapeLen a c true = shapeLen a b true + shapeLen b c true := by
  obtain ⟨q, rfl⟩ := pow2_def.mp hb
  have hq1 : 1 ≤ 2 ^ q := by
    have hpos : (0 : ℕ) < 2 ^ q := by positivity
    omega
  rw [shapeLen_eq_consistencyLength (m := a) (n := c) h1 (by omega),
    shapeLen_eq_consistencyLength (m := a) (n := 2 ^ q) h1 h2,
    shapeLen_eq_consistencyLength (m := 2 ^ q) (n := c) hq1 h3]
  exact consistencyLength_pow2_add c a q h1 h2 h3

theorem shapeLen_defect : ∀ p m n, 1 ≤ m → m < n → n < p → ¬pow2 n →
    shapeLen m p true + 2 ≤ shapeLen m n true + shapeLen n p true := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro m n h1 h2 h3 hn
    have hgp : ¬(p ≤ m ∨ p ≤ 1) := by omega
    have hgpn : ¬(p ≤ n ∨ p ≤ 1) := by omega
    have hkdef : splitCount p = 2 ^ Nat.log 2 (p - 1) := rfl
    have hklt := splitCount_lt (size := p) (by omega)
    have hkpos := splitCount_pos p
    have hk2 := le_two_mul_splitCount (size := p) (by omega)
    rcases lt_trichotomy n (splitCount p) with hlt | heq | hgt
    · -- the midpoint lies inside the left subtree
      rw [shapeLen_left hgp (by omega), shapeLen_left hgpn (le_of_lt hlt)]
      have := ih (splitCount p) hklt m n h1 h2 hlt hn
      omega
    · -- the midpoint is the split, which is a power of two
      have : pow2 n := by rw [heq]; exact pow2_splitCount p
      exact absurd this hn
    · -- the midpoint lies inside the right subtree
      have hp2 : (2 : ℕ) ^ (Nat.log 2 (p - 1) + 1) = 2 * 2 ^ Nat.log 2 (p - 1) := by
        rw [pow_succ]; ring
      have hsn : splitCount n = splitCount p := by
        rw [hkdef]
        exact splitCount_eq (by omega) (by omega)
      have hgn : ¬(n ≤ m ∨ n ≤ 1) := by omega
      by_cases hmle : m ≤ splitCount p
      · -- the old boundary stays in the left subtree
        have hLnp : shapeLen n p true =
            shapeLen (n - splitCount p) (p - splitCount p) false + 1 :=
          shapeLen_right hgpn hgt
        have hnp2 : 1 ≤ shapeLen (n - splitCount p) (p - splitCount p) false :=
          one_le_shapeLen (by omega) (by omega) false
        rw [shapeLen_left hgp hmle, shapeLen_left hgn (by rw [hsn]; omega),
          hsn, hLnp]
        omega
      · -- the whole triple translates into the right subtree
        have hmgt : splitCount p < m := by omega
        have hLmp : shapeLen m p true =
            shapeLen (m - splitCount p) (p - splitCount p) false + 1 :=
          shapeLen_right hgp hmgt
        have hLmn : shapeLen m n true =
            shapeLen (m - splitCount p) (n - splitCount p) false + 1 := by
          have h := shapeLen_right (m := m) (n := n) (whole := true) hgn
            (by rw [hsn]; omega)
          rwa [hsn] at h
        have hLnp : shapeLen n p true =
            shapeLen (n - splitCount p) (p - splitCount p) false + 1 :=
          shapeLen_right hgpn hgt
        have hUmp := shapeLen_false_eq (p - splitCount p) (m - splitCount p)
          (by omega) (by omega)
        have hUmn := shapeLen_false_eq (n - splitCount p) (m - splitCount p)
          (by omega) (by omega)
        have hUnp := shapeLen_false_eq (p - splitCount p) (n - splitCount p)
          (by omega) (by omega)
        rw [hLmp, hLmn, hLnp, hUmp, hUmn, hUnp]
        by_cases hy : pow2 (n - splitCount p)
        · -- an aligned image: exact additivity plus the doubled sibling
          have hadd := shapeLen_add_of_pow2 (a := m - splitCount p)
            (b := n - splitCount p) (c := p - splitCount p)
            (by omega) (by omega) (by omega) hy
          rw [if_pos hy]
          split_ifs <;> omega
        · -- a nonaligned image: the inner defect recurs
          have := ih (p - splitCount p) (by omega) (m - splitCount p)
            (n - splitCount p) (by omega) (by omega) (by omega) hy
          rw [if_neg hy]
          split_ifs <;> omega

/-- Every nonaligned join costs at least two extra digest words, for
every strict triple. -/
theorem consistencyLength_defect_ge_two {m n p : ℕ} (h1 : 1 ≤ m) (h2 : m < n)
    (h3 : n < p) (hn : ¬pow2 n) :
    consistencyLength m p + 2 ≤ consistencyLength m n + consistencyLength n p := by
  rw [← shapeLen_eq_consistencyLength (m := m) (n := p) h1 (by omega),
    ← shapeLen_eq_consistencyLength (m := m) (n := n) h1 h2,
    ← shapeLen_eq_consistencyLength (m := n) (n := p) (by omega) h3]
  exact shapeLen_defect p m n h1 h2 h3 hn

/-- The exact concatenation gate: the lengths add exactly when the
shared checkpoint is a power of two. There is no weaker alignment
condition. -/
theorem consistencyLength_additive_iff {m n p : ℕ} (h1 : 1 ≤ m) (h2 : m < n)
    (h3 : n < p) :
    consistencyLength m n + consistencyLength n p = consistencyLength m p ↔
      pow2 n := by
  constructor
  · intro h
    by_contra hn
    have := consistencyLength_defect_ge_two h1 h2 h3 hn
    omega
  · intro hp
    obtain ⟨q, rfl⟩ := pow2_def.mp hp
    exact (consistencyLength_pow2_add p m q h1 h2 h3).symm

/-- The robust zero-penalty join: a checkpoint size is additive
against every strict pair of neighbors exactly when it is a power of
two. This is the exact form of R-171's checkpoint preference. -/
theorem additive_at_every_join_iff_pow2 {n : ℕ} (hn : 2 ≤ n) :
    (∀ m p, 1 ≤ m → m < n → n < p →
      consistencyLength m n + consistencyLength n p = consistencyLength m p) ↔
      pow2 n := by
  constructor
  · intro h
    exact (consistencyLength_additive_iff (le_refl 1) (by omega)
      (Nat.lt_succ_self n)).mp (h 1 (n + 1) (le_refl 1) (by omega)
      (Nat.lt_succ_self n))
  · intro hp m p h1 h2 h3
    exact (consistencyLength_additive_iff h1 h2 h3).mpr hp

variable {α : Type*} (ε : α) (node : α → α → α)

/-- The canonical-vector gate: generated proofs concatenate into the
generated end-to-end proof exactly at a power-of-two checkpoint, for
every leaf sequence and every node function. The forward direction
is length arithmetic alone; the reverse is S630's aligned law. -/
theorem subproof_append_iff_pow2 (l : List α) {m n : ℕ} (h1 : 1 ≤ m) (h2 : m < n)
    (h3 : n < l.length) :
    subproof ε node (l.take n) m true ++ subproof ε node l n true =
        subproof ε node l m true ↔
      pow2 n := by
  constructor
  · intro h
    have hlen := congrArg List.length h
    rw [List.length_append] at hlen
    have hA : (subproof ε node (l.take n) m true).length = consistencyLength m n := by
      have hs := subproof_length ε node (l.take n) m h1
        (by rw [List.length_take]; omega)
      rwa [List.length_take, min_eq_left (by omega : n ≤ l.length)] at hs
    have hB := subproof_length ε node l n (by omega) h3
    have hC := subproof_length ε node l m h1 (by omega)
    rw [hA, hB, hC] at hlen
    exact (consistencyLength_additive_iff h1 h2 h3).mp hlen
  · intro hp
    obtain ⟨q, rfl⟩ := pow2_def.mp hp
    exact subproof_append_pow2 ε node l m q h1 h2 h3

/-! ## Walk transport

Two facts about the shipped loop, both digest-independent in their
control flow. First, a run that exhausts a saturated all-ones counter
below a power-of-two boundary takes exactly the same arms against any
counter at or beyond that boundary, because the saturated counter is
odd at every level while the prefix index stays strictly below it.
Second, a run whose prefix index is zero never touches the old-side
accumulator: every arm is a right combination. -/

theorem div_two_div_pow (x a : ℕ) : x / 2 / 2 ^ a = x / 2 ^ (a + 1) := by
  have h := div_pow_div x 1 a
  rw [pow_one, Nat.add_comm] at h
  exact h

/-- Composing a run: the loop over `A ++ B` is the loop over `A`
continued into `B` from the reached state. -/
theorem runWalk_append_of_run :
    ∀ (A : List α) (B : List α) (a1 a2 fe fl : α) (f s g e : ℕ),
      runWalk node (a1, a2) f s A = some (fe, fl, g, e) →
      runWalk node (a1, a2) f s (A ++ B) = runWalk node (fe, fl) g e B := by
  intro A
  induction A with
  | nil =>
    intro B a1 a2 fe fl f s g e h
    rw [runWalk_nil] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [List.nil_append]
  | cons sib rest ih =>
    intro B a1 a2 fe fl f s g e h
    rw [runWalk_cons] at h
    rw [List.cons_append, runWalk_cons]
    by_cases hs : s = 0
    · rw [if_pos hs] at h
      exact absurd h (by simp)
    · rw [if_neg hs] at h ⊢
      by_cases houter : f % 2 = 1 ∨ f = s
      · rw [if_pos houter] at h ⊢
        by_cases hinner : f % 2 = 0
        · rw [if_pos hinner] at h ⊢
          exact ih B _ _ _ _ _ _ _ _ h
        · rw [if_neg hinner] at h ⊢
          exact ih B _ _ _ _ _ _ _ _ h
      · rw [if_neg houter] at h ⊢
        exact ih B _ _ _ _ _ _ _ _ h

/-- The saturated-counter transport: a run that accepts against the
all-ones counter `2 ^ r - 1` with the prefix index below `2 ^ r`
reaches the same accumulators against any counter at or beyond
`2 ^ r`, with both indices shifted by `r`. -/
theorem runWalk_transport :
    ∀ (A : List α) (a1 a2 fe fl : α) (f r s' g : ℕ),
      f < 2 ^ r → 2 ^ r ≤ s' →
      runWalk node (a1, a2) f (2 ^ r - 1) A = some (fe, fl, g, 0) →
      runWalk node (a1, a2) f s' A = some (fe, fl, f / 2 ^ r, s' / 2 ^ r) := by
  intro A
  induction A with
  | nil =>
    intro a1 a2 fe fl f r s' g hf hs h
    rw [runWalk_nil] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, hr⟩ := h
    have hr0 : r = 0 := by
      by_contra hc
      have : (2 : ℕ) ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    subst hr0
    rw [runWalk_nil, pow_zero, Nat.div_one, Nat.div_one]
  | cons sib rest ih =>
    intro a1 a2 fe fl f r s' g hf hs h
    rcases r with _ | r'
    · rw [runWalk_cons, if_pos (by norm_num : (2 : ℕ) ^ 0 - 1 = 0)] at h
      exact absurd h (by simp)
    · have hX : (0 : ℕ) < 2 ^ r' := by positivity
      have hpow : (2 : ℕ) ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ]; ring
      have hs0 : 2 ^ (r' + 1) - 1 ≠ 0 := by omega
      have hs0' : s' ≠ 0 := by omega
      have hodd : (2 ^ (r' + 1) - 1) % 2 = 1 := by omega
      have hhalf : (2 ^ (r' + 1) - 1) / 2 = 2 ^ r' - 1 := by omega
      rw [runWalk_cons, if_neg hs0] at h
      rw [runWalk_cons, if_neg hs0']
      rcases Nat.mod_two_eq_zero_or_one f with hfe | hfo
      · -- an even index differs from both odd counters: right arms
        have hne1 : ¬(f % 2 = 1 ∨ f = 2 ^ (r' + 1) - 1) := by omega
        have hne2 : ¬(f % 2 = 1 ∨ f = s') := by omega
        rw [if_neg hne1] at h
        rw [if_neg hne2]
        rw [hhalf] at h
        have := ih a1 (node a2 sib) fe fl (f / 2) r' (s' / 2) g
          (by omega) (by omega) h
        rw [div_two_div_pow, div_two_div_pow] at this
        exact this
      · -- an odd index: the joint left arm in both runs
        have heq1 : f % 2 = 1 ∨ f = 2 ^ (r' + 1) - 1 := Or.inl hfo
        have heq2 : f % 2 = 1 ∨ f = s' := Or.inl hfo
        rw [if_pos heq1, if_neg (by omega : ¬f % 2 = 0)] at h
        rw [if_pos heq2, if_neg (by omega : ¬f % 2 = 0)]
        rw [hhalf] at h
        have := ih (node sib a1) (node sib a2) fe fl (f / 2) r' (s' / 2) g
          (by omega) (by omega) h
        rw [div_two_div_pow, div_two_div_pow] at this
        exact this

/-- At index zero the old-side accumulator is inert: every arm is a
right combination, so replacing it changes nothing else. -/
theorem runWalk_zero_left :
    ∀ (B : List α) (a b x fe fl : α) (s g e : ℕ),
      runWalk node (a, x) 0 s B = some (fe, fl, g, e) →
      runWalk node (b, x) 0 s B = some (b, fl, g, e) := by
  intro B
  induction B with
  | nil =>
    intro a b x fe fl s g e h
    rw [runWalk_nil] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [runWalk_nil]
  | cons sib rest ih =>
    intro a b x fe fl s g e h
    rw [runWalk_cons] at h
    rw [runWalk_cons]
    by_cases hs : s = 0
    · rw [if_pos hs] at h
      exact absurd h (by simp)
    · have hne : ¬((0 : ℕ) % 2 = 1 ∨ 0 = s) := by omega
      rw [if_neg hs, if_neg hne] at h
      rw [if_neg hs, if_neg hne]
      rw [Nat.zero_div] at h ⊢
      exact ih a b (node x sib) fe fl (s / 2) g e h

/-! ## The accepted-transcript gate

Both directions of the concatenation gate at the transcript level,
with no hash assumption. At a power-of-two join the first accepted
run replays unchanged against the longer counter and hands its
climbed head to the second run's seed position; at every other join
the forced lengths refuse the concatenation outright. -/

/-- Accepted transcripts concatenate at a power-of-two join: for every
node function, arbitrary digests, and arbitrary vectors, acceptance of
`m -> n` and `n -> p` with `n` a power of two yields acceptance of the
concatenation as an `m -> p` proof. -/
theorem verify_append_pow2 {m n p : ℕ} {e mid later : α} {A B : List α}
    (h1 : 1 ≤ m) (h2 : m < n) (h3 : n < p) (hn : pow2 n)
    (hA : verify node m n e mid A) (hB : verify node n p mid later B) :
    verify node m p e later (A ++ B) := by
  obtain ⟨q, rfl⟩ := pow2_def.mp hn
  have hqpos : (0 : ℕ) < 2 ^ q := by positivity
  -- the earlier boundary sits below the checkpoint's aligned subtree
  have ht2 : 2 ^ trailingOnes (m - 1) ≤ m := by
    have h := two_pow_trailingOnes_le (m - 1)
    omega
  have ht_le : trailingOnes (m - 1) ≤ q := by
    by_contra hc
    have : (2 : ℕ) ^ q ≤ 2 ^ trailingOnes (m - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hqt : trailingOnes (m - 1) + (q - trailingOnes (m - 1)) = q := by omega
  have hf : (m - 1) / 2 ^ trailingOnes (m - 1) < 2 ^ (q - trailingOnes (m - 1)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc m - 1 < 2 ^ q := by omega
      _ = 2 ^ (q - trailingOnes (m - 1)) * 2 ^ trailingOnes (m - 1) := by
        rw [← pow_add]
        congr 1
        omega
  have hs : 2 ^ (q - trailingOnes (m - 1)) ≤
      (p - 1) / 2 ^ trailingOnes (m - 1) := by
    have hd : (2 : ℕ) ^ q / 2 ^ trailingOnes (m - 1) =
        2 ^ (q - trailingOnes (m - 1)) := Nat.pow_div ht_le (by omega)
    rw [← hd]
    exact Nat.div_le_div_right (by omega)
  have hsplit : (p - 1) / 2 ^ trailingOnes (m - 1) /
      2 ^ (q - trailingOnes (m - 1)) = (p - 1) / 2 ^ q := by
    rw [div_pow_div, hqt]
  have hf0 : (m - 1) / 2 ^ trailingOnes (m - 1) /
      2 ^ (q - trailingOnes (m - 1)) = 0 := by
    rw [div_pow_div, hqt]
    exact Nat.div_eq_of_lt (by omega)
  -- the second run: aligned seed, zero index, right arms only
  unfold verify at hB
  rw [if_neg (by omega), if_neg (by omega), if_pos (pow2_two_pow q)] at hB
  unfold walkAccept at hB
  obtain ⟨cE, cL, fend, hrunB, hcE, hcL⟩ := hB
  rw [hcE, hcL] at hrunB
  rw [trailingOnes_pred_pow, Nat.div_eq_of_lt (by omega : 2 ^ q - 1 < 2 ^ q)]
    at hrunB
  -- the first run and the concatenated goal
  unfold verify at hA ⊢
  rw [if_neg (by omega), if_neg (by omega)] at hA
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases hm : pow2 m
  · rw [if_pos hm] at hA ⊢
    unfold walkAccept at hA ⊢
    obtain ⟨cE1, cL1, g, hrunA, hcE1, hcL1⟩ := hA
    rw [hcE1, hcL1] at hrunA
    rw [pred_pow_div ht_le] at hrunA
    have htrans := runWalk_transport node A e e e mid
      ((m - 1) / 2 ^ trailingOnes (m - 1)) (q - trailingOnes (m - 1))
      ((p - 1) / 2 ^ trailingOnes (m - 1)) g hf hs hrunA
    rw [hf0, hsplit] at htrans
    have happ := runWalk_append_of_run node A B e e e mid
      ((m - 1) / 2 ^ trailingOnes (m - 1))
      ((p - 1) / 2 ^ trailingOnes (m - 1)) 0 ((p - 1) / 2 ^ q) htrans
    have hzero := runWalk_zero_left node B mid e mid mid later
      ((p - 1) / 2 ^ q) fend 0 hrunB
    exact ⟨e, later, fend, happ.trans hzero, rfl, rfl⟩
  · rw [if_neg hm] at hA ⊢
    cases A with
    | nil => exact hA.elim
    | cons seed path =>
      have hA' : walkAccept node m (2 ^ q) e mid seed path := hA
      unfold walkAccept at hA'
      obtain ⟨cE1, cL1, g, hrunA, hcE1, hcL1⟩ := hA'
      rw [hcE1, hcL1] at hrunA
      rw [pred_pow_div ht_le] at hrunA
      have htrans := runWalk_transport node path seed seed e mid
        ((m - 1) / 2 ^ trailingOnes (m - 1)) (q - trailingOnes (m - 1))
        ((p - 1) / 2 ^ trailingOnes (m - 1)) g hf hs hrunA
      rw [hf0, hsplit] at htrans
      have happ := runWalk_append_of_run node path B seed seed e mid
        ((m - 1) / 2 ^ trailingOnes (m - 1))
        ((p - 1) / 2 ^ trailingOnes (m - 1)) 0 ((p - 1) / 2 ^ q) htrans
      have hzero := runWalk_zero_left node B mid e mid mid later
        ((p - 1) / 2 ^ q) fend 0 hrunB
      rw [List.cons_append]
      show walkAccept node m p e later seed (path ++ B)
      unfold walkAccept
      exact ⟨e, later, fend, happ.trans hzero, rfl, rfl⟩

/-- Deterministic refusal at every nonaligned join: the concatenation
of two accepted transcripts across a checkpoint that is not a power of
two is refused for every node function and every pair of claimed
heads, including heads unrelated to the accepted runs. -/
theorem verify_append_not_pow2 {m n p : ℕ} {e mid mid' later : α} {A B : List α}
    (h1 : 1 ≤ m) (h2 : m < n) (h3 : n < p) (hn : ¬pow2 n)
    (hA : verify node m n e mid A) (hB : verify node n p mid' later B)
    (e' later' : α) :
    ¬verify node m p e' later' (A ++ B) := by
  have hlA := verify_length node h1 h2 hA
  have hlB := verify_length node (by omega) h3 hB
  have hdefect := consistencyLength_defect_ge_two h1 h2 h3 hn
  refine verify_wrong_length node e' later' (A ++ B) h1 (by omega) ?_
  rw [List.length_append, hlA, hlB]
  omega

/-- The gate as one law: over any two accepted adjacent transcripts,
the concatenation is accepted exactly when the shared checkpoint is a
power of two. -/
theorem verify_append_iff_pow2 {m n p : ℕ} {e mid later : α} {A B : List α}
    (h1 : 1 ≤ m) (h2 : m < n) (h3 : n < p)
    (hA : verify node m n e mid A) (hB : verify node n p mid later B) :
    verify node m p e later (A ++ B) ↔ pow2 n := by
  constructor
  · intro hAB
    have hlA := verify_length node h1 h2 hA
    have hlB := verify_length node (by omega) h3 hB
    have hlAB := verify_length node h1 (by omega) hAB
    rw [List.length_append, hlA, hlB] at hlAB
    exact (consistencyLength_additive_iff h1 h2 h3).mp hlAB
  · intro hp
    exact verify_append_pow2 node h1 h2 h3 hp hA hB

/-! ## Schedule telescoping

The persisted mass of a checkpoint chain, the sum of its adjacent
proof lengths, telescopes against the direct end-to-end length. The
mass is never below the direct length, and meets it exactly when
every internal checkpoint is a power of two. This is the storage law
behind the history.pin schedule. -/

/-- The persisted proof mass of a checkpoint schedule. -/
def chainMass : List ℕ → ℕ
  | a :: b :: rest => consistencyLength a b + chainMass (b :: rest)
  | _ => 0

theorem chainMass_cons (a b : ℕ) (rest : List ℕ) :
    chainMass (a :: b :: rest) = consistencyLength a b + chainMass (b :: rest) :=
  rfl

theorem lt_of_isChain_concat :
    ∀ (l : List ℕ) (b z : ℕ), List.IsChain (· < ·) (b :: l ++ [z]) → b < z := by
  intro l
  induction l with
  | nil =>
    intro b z h
    exact (List.isChain_cons_cons.mp h).1
  | cons c l' ih =>
    intro b z h
    rw [List.cons_append] at h
    obtain ⟨hbc, hrest⟩ := List.isChain_cons_cons.mp h
    exact lt_trans hbc (ih c z hrest)

theorem chainMass_telescope :
    ∀ (rest : List ℕ) (a z : ℕ), 1 ≤ a →
      List.IsChain (· < ·) (a :: rest ++ [z]) →
      consistencyLength a z ≤ chainMass (a :: rest ++ [z]) ∧
        (chainMass (a :: rest ++ [z]) = consistencyLength a z ↔
          ∀ x ∈ rest, pow2 x) := by
  intro rest
  induction rest with
  | nil =>
    intro a z h1 hchain
    have h : chainMass [a, z] = consistencyLength a z := by
      simp [chainMass]
    exact ⟨le_of_eq h.symm, by simp [h]⟩
  | cons b rest' ih =>
    intro a z h1 hchain
    rw [List.cons_append] at hchain
    obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
    have hbz : b < z := lt_of_isChain_concat rest' b z hchain'
    obtain ⟨ihle, ihiff⟩ := ih b z (by omega) hchain'
    have hM : chainMass (a :: (b :: rest') ++ [z]) =
        consistencyLength a b + chainMass (b :: rest' ++ [z]) := rfl
    have hbound : consistencyLength a z ≤
        consistencyLength a b + consistencyLength b z := by
      by_cases hp : pow2 b
      · have := (consistencyLength_additive_iff h1 hab hbz).mpr hp
        omega
      · have := consistencyLength_defect_ge_two h1 hab hbz hp
        omega
    refine ⟨by omega, ?_, ?_⟩
    · intro heq
      rw [hM] at heq
      have hMeq : chainMass (b :: rest' ++ [z]) = consistencyLength b z := by
        omega
      have hadd : consistencyLength a b + consistencyLength b z =
          consistencyLength a z := by
        omega
      have hp : pow2 b := (consistencyLength_additive_iff h1 hab hbz).mp hadd
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hp
      · exact (ihiff.mp hMeq) x hx'
    · intro hall
      have hp : pow2 b := hall b (by simp)
      have hMeq : chainMass (b :: rest' ++ [z]) = consistencyLength b z :=
        ihiff.mpr fun x hx => hall x (by simp [hx])
      have hadd := (consistencyLength_additive_iff h1 hab hbz).mpr hp
      rw [hM]
      omega

/-- The mass bound: a checkpoint chain persists at least the direct
proof length. -/
theorem chainMass_direct_le (a z : ℕ) (rest : List ℕ) (h1 : 1 ≤ a)
    (hchain : List.IsChain (· < ·) (a :: rest ++ [z])) :
    consistencyLength a z ≤ chainMass (a :: rest ++ [z]) :=
  (chainMass_telescope rest a z h1 hchain).1

/-- The exact storage optimum: the mass meets the direct length
exactly when every internal checkpoint is a power of two. -/
theorem chainMass_eq_direct_iff_pow2 (a z : ℕ) (rest : List ℕ) (h1 : 1 ≤ a)
    (hchain : List.IsChain (· < ·) (a :: rest ++ [z])) :
    chainMass (a :: rest ++ [z]) = consistencyLength a z ↔
      ∀ x ∈ rest, pow2 x :=
  (chainMass_telescope rest a z h1 hchain).2

end MinervaOrder.HistoryTree

/-! The composition layer adds no axioms beyond the Mathlib baseline. -/

/-- info: 'MinervaOrder.HistoryTree.shapeLen_eq_consistencyLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shapeLen_eq_consistencyLength

/-- info: 'MinervaOrder.HistoryTree.shapeLen_false_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shapeLen_false_eq

/-- info: 'MinervaOrder.HistoryTree.shapeLen_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shapeLen_defect

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_defect_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_defect_ge_two

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_additive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_additive_iff

/-- info: 'MinervaOrder.HistoryTree.additive_at_every_join_iff_pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.additive_at_every_join_iff_pow2

/-- info: 'MinervaOrder.HistoryTree.subproof_append_iff_pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.subproof_append_iff_pow2

/-- info: 'MinervaOrder.HistoryTree.runWalk_append_of_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_append_of_run

/-- info: 'MinervaOrder.HistoryTree.runWalk_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_transport

/-- info: 'MinervaOrder.HistoryTree.runWalk_zero_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_zero_left

/-- info: 'MinervaOrder.HistoryTree.verify_append_pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verify_append_pow2

/-- info: 'MinervaOrder.HistoryTree.verify_append_not_pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verify_append_not_pow2

/-- info: 'MinervaOrder.HistoryTree.verify_append_iff_pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verify_append_iff_pow2

/-- info: 'MinervaOrder.HistoryTree.chainMass_direct_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.chainMass_direct_le

/-- info: 'MinervaOrder.HistoryTree.chainMass_eq_direct_iff_pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.chainMass_eq_direct_iff_pow2

/-- info: 'MinervaOrder.HistoryTree.shapeLen_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shapeLen_base

/-- info: 'MinervaOrder.HistoryTree.shapeLen_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shapeLen_left

/-- info: 'MinervaOrder.HistoryTree.shapeLen_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shapeLen_right

/-- info: 'MinervaOrder.HistoryTree.one_le_shapeLen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.one_le_shapeLen

/-- info: 'MinervaOrder.HistoryTree.pow2_splitCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.pow2_splitCount

/-- info: 'MinervaOrder.HistoryTree.shapeLen_add_of_pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shapeLen_add_of_pow2

/-- info: 'MinervaOrder.HistoryTree.div_two_div_pow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.div_two_div_pow

/-- info: 'MinervaOrder.HistoryTree.chainMass_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.chainMass_cons

/-- info: 'MinervaOrder.HistoryTree.lt_of_isChain_concat' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.lt_of_isChain_concat

/-- info: 'MinervaOrder.HistoryTree.chainMass_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.chainMass_telescope

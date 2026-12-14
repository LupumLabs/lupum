/-
The walk-shape equivalence (S630, ruling R-183): the R-171 centerpiece.

The generator's interval list and the verifier's interval list are one
list. `walkShape_eq_subproofShape` proves, for every prefix boundary
`1 ≤ m < n` and both generator modes, that the recursive `SUBPROOF`
shape equals the seeded fn/sn walk shape. The proof is a strong
recursion on the leaf count through two lift lemmas. A power-of-two
split extends the inner walk by exactly one right sibling
(`walkShape_split_extend`, from the general power-of-two prefix
continuation `walkShape_pow2_prefix`). A set top bit shifts a whole
sub-walk and closes with the complete left subtree
(`walkShape_top_extend`).

The length layer rides the same recursion: `walkShape_length` counts
the walk, so the verifier's forced proof length becomes a corollary of
the equivalence in `HistoryTreeCompleteness`.

Everything here is hash-free arithmetic over ℕ. No digest, no hash
assumption, and no machine-width claim enters any statement.
-/
import MinervaOrder.HistoryTree

namespace MinervaOrder.HistoryTree

/-! ## Shifted shapes -/

/-- Translate every interval of a shape by `c` leaves. -/
def shiftShape (c : ℕ) (shape : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  shape.map fun p => (c + p.1, c + p.2)

@[simp] theorem shiftShape_nil (c : ℕ) : shiftShape c [] = [] := rfl

@[simp] theorem shiftShape_cons (c : ℕ) (p : ℕ × ℕ) (shape : List (ℕ × ℕ)) :
    shiftShape c (p :: shape) = (c + p.1, c + p.2) :: shiftShape c shape := rfl

@[simp] theorem shiftShape_append (c : ℕ) (left right : List (ℕ × ℕ)) :
    shiftShape c (left ++ right) = shiftShape c left ++ shiftShape c right := by
  simp [shiftShape]

/-- The generator's shape is translation invariant. -/
theorem subproofShape_shift (c lo hi m : ℕ) (whole : Bool) :
    subproofShape (c + lo) (c + hi) (c + m) whole =
      shiftShape c (subproofShape lo hi m whole) := by
  by_cases hbase : hi ≤ m ∨ hi - lo ≤ 1
  · rw [subproofShape_base hbase, subproofShape_base (by omega)]
    cases whole <;> simp
  · have hsplit : (c + hi) - (c + lo) = hi - lo := by omega
    have hk := splitCount_pos (hi - lo)
    have hk2 := splitCount_lt (size := hi - lo) (by omega)
    have hlo : c + lo + splitCount (hi - lo) = c + (lo + splitCount (hi - lo)) := by omega
    by_cases hbranch : m ≤ lo + splitCount (hi - lo)
    · have hL := subproofShape_left (lo := c + lo) (hi := c + hi) (m := c + m)
        (whole := whole) (by omega) (by rw [hsplit]; omega)
      have hR := subproofShape_left (lo := lo) (hi := hi) (m := m)
        (whole := whole) hbase hbranch
      rw [hL, hR, hsplit, hlo,
        subproofShape_shift c lo (lo + splitCount (hi - lo)) m whole]
      simp
    · have hL := subproofShape_right (lo := c + lo) (hi := c + hi) (m := c + m)
        (whole := whole) (by omega) (by rw [hsplit]; omega)
      have hR := subproofShape_right (lo := lo) (hi := hi) (m := m)
        (whole := whole) hbase hbranch
      rw [hL, hR, hsplit, hlo,
        subproofShape_shift c (lo + splitCount (hi - lo)) hi m false]
      simp
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-! ## The power-of-two prefix continuation

In a tree whose leaf count exceeds `2 ^ q`, a walk that starts below
leaf `2 ^ q` behaves exactly like the walk inside the complete
`2 ^ q`-leaf subtree until that subtree closes, and then continues as
the walk of the `2 ^ q` prefix in the full tree. -/

theorem walkShape_pow2_prefix (q p m ℓ : ℕ) (hm : 1 ≤ m) (hmq : m ≤ 2 ^ q)
    (hp : 2 ^ q < p) (hℓ : ℓ ≤ q) :
    walkShape p ℓ ((m - 1) / 2 ^ ℓ) ((p - 1) / 2 ^ ℓ) =
      walkShape (2 ^ q) ℓ ((m - 1) / 2 ^ ℓ) ((2 ^ q - 1) / 2 ^ ℓ) ++
        walkShape p q 0 ((p - 1) / 2 ^ q) := by
  by_cases hq : ℓ = q
  · subst hq
    have hpos : (0 : ℕ) < 2 ^ ℓ := by positivity
    have hf : (m - 1) / 2 ^ ℓ = 0 := Nat.div_eq_of_lt (by omega)
    have hs : (2 ^ ℓ - 1) / 2 ^ ℓ = 0 := Nat.div_eq_of_lt (by omega)
    rw [hf, hs, walkShape_zero, List.nil_append]
  · have hlq : ℓ < q := by omega
    have hpos_l : (0 : ℕ) < 2 ^ ℓ := by positivity
    have hpow_split : (2 : ℕ) ^ q = 2 ^ (q - ℓ) * 2 ^ ℓ := by
      rw [← pow_add]; congr 1; omega
    have hpred : (2 ^ q - 1) / 2 ^ ℓ = 2 ^ (q - ℓ) - 1 := pred_pow_div (by omega)
    have hql2 : (2 : ℕ) ^ (q - ℓ) = 2 * 2 ^ (q - ℓ - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hqlpos : (0 : ℕ) < 2 ^ (q - ℓ - 1) := by positivity
    have hfle : (m - 1) / 2 ^ ℓ ≤ (2 ^ q - 1) / 2 ^ ℓ :=
      Nat.div_le_div_right (by omega)
    have hsout : 2 ^ (q - ℓ) ≤ (p - 1) / 2 ^ ℓ := by
      have hdivq : (2 : ℕ) ^ q / 2 ^ ℓ = 2 ^ (q - ℓ) := Nat.pow_div (by omega) (by omega)
      rw [← hdivq]
      exact Nat.div_le_div_right (by omega)
    have hs_in_ne : (2 ^ q - 1) / 2 ^ ℓ ≠ 0 := by rw [hpred]; omega
    have hs_out_ne : (p - 1) / 2 ^ ℓ ≠ 0 := by omega
    have hdivm : (m - 1) / 2 ^ ℓ / 2 = (m - 1) / 2 ^ (ℓ + 1) := div_pow_div_two _ _
    have hdivp : (p - 1) / 2 ^ ℓ / 2 = (p - 1) / 2 ^ (ℓ + 1) := div_pow_div_two _ _
    have hdivi : (2 ^ q - 1) / 2 ^ ℓ / 2 = (2 ^ q - 1) / 2 ^ (ℓ + 1) := div_pow_div_two _ _
    rcases Nat.mod_two_eq_zero_or_one ((m - 1) / 2 ^ ℓ) with hfe | hfo
    · -- even index: a right sibling in both trees, with the same end
      have hfs_in : (m - 1) / 2 ^ ℓ ≠ (2 ^ q - 1) / 2 ^ ℓ := by
        rw [hpred]
        intro heq
        rw [hpred] at hfle
        omega
      have hfs_out : (m - 1) / 2 ^ ℓ ≠ (p - 1) / 2 ^ ℓ := by
        rw [hpred] at hfle
        omega
      rw [walkShape_right hs_out_ne hfe hfs_out, walkShape_right hs_in_ne hfe hfs_in]
      have hle2 : (m - 1) / 2 ^ ℓ + 2 ≤ 2 ^ (q - ℓ) := by
        rw [hpred] at hfle
        omega
      have hprod : ((m - 1) / 2 ^ ℓ + 2) * 2 ^ ℓ ≤ 2 ^ q := by
        calc ((m - 1) / 2 ^ ℓ + 2) * 2 ^ ℓ ≤ 2 ^ (q - ℓ) * 2 ^ ℓ :=
              Nat.mul_le_mul_right _ hle2
          _ = 2 ^ q := hpow_split.symm
      have hmin_in : min (((m - 1) / 2 ^ ℓ + 2) * 2 ^ ℓ) (2 ^ q) =
          ((m - 1) / 2 ^ ℓ + 2) * 2 ^ ℓ := min_eq_left hprod
      have hmin_out : min (((m - 1) / 2 ^ ℓ + 2) * 2 ^ ℓ) p =
          ((m - 1) / 2 ^ ℓ + 2) * 2 ^ ℓ := min_eq_left (by omega)
      rw [hmin_in, hmin_out, List.cons_append]
      congr 1
      rw [hdivm, hdivp, hdivi]
      exact walkShape_pow2_prefix q p m (ℓ + 1) hm hmq hp (by omega)
    · -- odd index: a complete left sibling in both trees
      rw [walkShape_odd hs_out_ne hfo, walkShape_odd hs_in_ne hfo, List.cons_append]
      congr 1
      rw [hdivm, hdivp, hdivi]
      exact walkShape_pow2_prefix q p m (ℓ + 1) hm hmq hp (by omega)
termination_by q - ℓ
decreasing_by
  · omega
  · omega

/-- The split lift: when `2 ^ q < n ≤ 2 ^ (q + 1)`, the walk in the
`n`-leaf tree is the walk in the complete left subtree followed by one
right sibling covering `[2 ^ q, n)`. -/
theorem walkShape_split_extend (q n m ℓ : ℕ) (hm : 1 ≤ m) (hmq : m ≤ 2 ^ q)
    (hn1 : 2 ^ q < n) (hn2 : n ≤ 2 ^ (q + 1)) (hℓ : ℓ ≤ q) :
    walkShape n ℓ ((m - 1) / 2 ^ ℓ) ((n - 1) / 2 ^ ℓ) =
      walkShape (2 ^ q) ℓ ((m - 1) / 2 ^ ℓ) ((2 ^ q - 1) / 2 ^ ℓ) ++ [(2 ^ q, n)] := by
  rw [walkShape_pow2_prefix q n m ℓ hm hmq hn1 hℓ]
  congr 1
  have hp2 : (2 : ℕ) ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
  have hpos : (0 : ℕ) < 2 ^ q := by positivity
  have hs1 : (n - 1) / 2 ^ q = 1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hs1, walkShape_right (by omega) (by norm_num) (by omega)]
  rw [walkShape_zero]
  have hmin : min ((0 + 2) * 2 ^ q) n = n := min_eq_right (by omega)
  rw [hmin]
  norm_num

/-! ## The top-bit lift

When the prefix boundary lies inside the right subtree, the whole walk
is the shifted right-subtree walk followed by one left sibling: the
complete left subtree `[0, 2 ^ q)`. -/

theorem walkShape_top_extend (q p m ℓ : ℕ) (hm : 1 ≤ m) (hmp : m ≤ p)
    (hp : p ≤ 2 ^ q) (hℓ : ℓ ≤ q) :
    walkShape (2 ^ q + p) ℓ (2 ^ (q - ℓ) + (m - 1) / 2 ^ ℓ)
      (2 ^ (q - ℓ) + (p - 1) / 2 ^ ℓ) =
      shiftShape (2 ^ q) (walkShape p ℓ ((m - 1) / 2 ^ ℓ) ((p - 1) / 2 ^ ℓ)) ++
        [(0, 2 ^ q)] := by
  have hpos_l : (0 : ℕ) < 2 ^ ℓ := by positivity
  have hqlpow : (0 : ℕ) < 2 ^ (q - ℓ) := by positivity
  have hmul : 2 ^ (q - ℓ) * 2 ^ ℓ = 2 ^ q := by rw [← pow_add]; congr 1; omega
  by_cases hs0 : (p - 1) / 2 ^ ℓ = 0
  · have hf0 : (m - 1) / 2 ^ ℓ = 0 := by
      have hmono : (m - 1) / 2 ^ ℓ ≤ (p - 1) / 2 ^ ℓ :=
        Nat.div_le_div_right (by omega)
      rw [hs0] at hmono
      exact Nat.le_zero.mp hmono
    rw [hs0, hf0, walkShape_zero, shiftShape_nil, List.nil_append]
    simp only [Nat.add_zero]
    by_cases hlq : ℓ = q
    · subst hlq
      rw [Nat.sub_self, pow_zero]
      rw [walkShape_odd (by norm_num) (by norm_num)]
      norm_num [walkShape_zero]
    · have hlq' : ℓ < q := by omega
      have hql2 : (2 : ℕ) ^ (q - ℓ) = 2 * 2 ^ (q - ℓ - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hqlpos : (0 : ℕ) < 2 ^ (q - ℓ - 1) := by positivity
      have htz : trailingZeros (2 ^ (q - ℓ)) = q - ℓ := trailingZeros_two_pow _
      rw [walkShape_even_eq (by omega) (by omega) rfl, htz]
      have hdiv0 : 2 ^ (q - ℓ) / 2 ^ (q - ℓ + 1) = 0 := Nat.div_eq_of_lt (by
        have hp2 : (2 : ℕ) ^ (q - ℓ + 1) = 2 * 2 ^ (q - ℓ) := by rw [pow_succ]; ring
        omega)
      rw [hdiv0, walkShape_zero]
      have hsub : 2 ^ (q - ℓ) - 2 ^ (q - ℓ) = 0 := by omega
      rw [hsub, zero_mul, hmul]
  · have hlow : 2 ^ ℓ ≤ p - 1 := by
      by_contra hcon
      exact hs0 (Nat.div_eq_of_lt (by omega))
    have hlq : ℓ < q := by
      by_contra hcon
      have hle : (2 : ℕ) ^ q ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hql2 : (2 : ℕ) ^ (q - ℓ) = 2 * 2 ^ (q - ℓ - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hqlpos : (0 : ℕ) < 2 ^ (q - ℓ - 1) := by positivity
    -- shielded arithmetic over plain variables
    have hstep : ∀ x : ℕ, (2 ^ (q - ℓ) + x) / 2 = 2 ^ (q - ℓ - 1) + x / 2 := by
      intro x
      rw [hql2, Nat.mul_add_div (by norm_num)]
    have hparity : ∀ x : ℕ, (2 ^ (q - ℓ) + x) % 2 = x % 2 := by
      intro x
      rw [hql2, Nat.mul_add_mod]
    have hglobne : ∀ x : ℕ, 2 ^ (q - ℓ) + x ≠ 0 := fun x => by omega
    have hfle : (m - 1) / 2 ^ ℓ ≤ (p - 1) / 2 ^ ℓ := Nat.div_le_div_right (by omega)
    have hsle : (p - 1) / 2 ^ ℓ ≤ 2 ^ (q - ℓ) - 1 := by
      have h1 : (p - 1) / 2 ^ ℓ ≤ (2 ^ q - 1) / 2 ^ ℓ :=
        Nat.div_le_div_right (by omega)
      rwa [pred_pow_div (by omega)] at h1
    have hdivm : (m - 1) / 2 ^ ℓ / 2 = (m - 1) / 2 ^ (ℓ + 1) := div_pow_div_two _ _
    have hdivp : (p - 1) / 2 ^ ℓ / 2 = (p - 1) / 2 ^ (ℓ + 1) := div_pow_div_two _ _
    have hexp1 : q - ℓ - 1 = q - (ℓ + 1) := by omega
    rcases Nat.mod_two_eq_zero_or_one ((m - 1) / 2 ^ ℓ) with hfe | hfo
    · by_cases hfs : (m - 1) / 2 ^ ℓ = (p - 1) / 2 ^ ℓ
      · -- the equal-index realignment arm, in both walks
        have hfne : (m - 1) / 2 ^ ℓ ≠ 0 := by rw [hfs]; exact hs0
        have hzle : 2 ^ trailingZeros ((m - 1) / 2 ^ ℓ) ≤ (m - 1) / 2 ^ ℓ :=
          two_pow_trailingZeros_le hfne
        have hflt : (m - 1) / 2 ^ ℓ < 2 ^ (q - ℓ) := by
          have := hfs ▸ hsle
          omega
        have hzlt : trailingZeros ((m - 1) / 2 ^ ℓ) < q - ℓ := by
          by_contra hcon
          have hge : (2 : ℕ) ^ (q - ℓ) ≤ 2 ^ trailingZeros ((m - 1) / 2 ^ ℓ) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hchain := le_trans hge hzle
          omega
        have hzval : trailingZeros (2 ^ (q - ℓ) + (m - 1) / 2 ^ ℓ) =
            trailingZeros ((m - 1) / 2 ^ ℓ) :=
          trailingZeros_pow_add hfne hflt
        rw [walkShape_even_eq (s := 2 ^ (q - ℓ) + (p - 1) / 2 ^ ℓ) (hglobne _)
          (by rw [hparity]; exact hfe) (by rw [hfs]), hzval,
          walkShape_even_eq (s := (p - 1) / 2 ^ ℓ) hs0 hfe hfs,
          shiftShape_cons, List.cons_append]
        congr 1
        · -- the emitted sibling is the shifted sibling
          have hsub : ∀ x y : ℕ, y ≤ x →
              2 ^ (q - ℓ) + x - y = 2 ^ (q - ℓ) + (x - y) := by
            intro x y hyx
            omega
          rw [hsub _ _ hzle, Nat.add_mul, Nat.add_mul, hmul]
        · -- the realigned continuation is the lifted sub-walk
          have hzq : trailingZeros ((m - 1) / 2 ^ ℓ) + 1 ≤ q - ℓ := by omega
          have hshiftm := pow_add_div (q := q - ℓ)
            (ℓ := trailingZeros ((m - 1) / 2 ^ ℓ) + 1) ((m - 1) / 2 ^ ℓ) hzq
          have hshiftp := pow_add_div (q := q - ℓ)
            (ℓ := trailingZeros ((m - 1) / 2 ^ ℓ) + 1) ((p - 1) / 2 ^ ℓ) hzq
          have hdm : (m - 1) / 2 ^ ℓ / 2 ^ (trailingZeros ((m - 1) / 2 ^ ℓ) + 1) =
              (m - 1) / 2 ^ (ℓ + (trailingZeros ((m - 1) / 2 ^ ℓ) + 1)) :=
            div_pow_div _ _ _
          have hdp : (p - 1) / 2 ^ ℓ / 2 ^ (trailingZeros ((m - 1) / 2 ^ ℓ) + 1) =
              (p - 1) / 2 ^ (ℓ + (trailingZeros ((m - 1) / 2 ^ ℓ) + 1)) :=
            div_pow_div _ _ _
          have hexp : q - ℓ - (trailingZeros ((m - 1) / 2 ^ ℓ) + 1) =
              q - (ℓ + (trailingZeros ((m - 1) / 2 ^ ℓ) + 1)) := by omega
          have harr : ℓ + trailingZeros ((m - 1) / 2 ^ ℓ) + 1 =
              ℓ + (trailingZeros ((m - 1) / 2 ^ ℓ) + 1) := by omega
          rw [hshiftm, hshiftp, hdm, hdp, hexp, harr]
          exact walkShape_top_extend q p m
            (ℓ + (trailingZeros ((m - 1) / 2 ^ ℓ) + 1)) hm hmp hp (by omega)
      · -- an even, unequal index: a right sibling in both walks
        have harr2 : ∀ x : ℕ, 2 ^ (q - ℓ) + x + 2 = 2 ^ (q - ℓ) + (x + 2) := by
          intro x
          omega
        have harr1 : ∀ x : ℕ, 2 ^ (q - ℓ) + x + 1 = 2 ^ (q - ℓ) + (x + 1) := by
          intro x
          omega
        have hprod2 : (2 ^ (q - ℓ) + (m - 1) / 2 ^ ℓ + 2) * 2 ^ ℓ =
            2 ^ q + ((m - 1) / 2 ^ ℓ + 2) * 2 ^ ℓ := by
          rw [harr2, Nat.add_mul, hmul]
        have hprod1 : (2 ^ (q - ℓ) + (m - 1) / 2 ^ ℓ + 1) * 2 ^ ℓ =
            2 ^ q + ((m - 1) / 2 ^ ℓ + 1) * 2 ^ ℓ := by
          rw [harr1, Nat.add_mul, hmul]
        have hne : 2 ^ (q - ℓ) + (m - 1) / 2 ^ ℓ ≠ 2 ^ (q - ℓ) + (p - 1) / 2 ^ ℓ :=
          fun h => hfs (Nat.add_left_cancel h)
        rw [walkShape_right (s := 2 ^ (q - ℓ) + (p - 1) / 2 ^ ℓ) (hglobne _)
          (by rw [hparity]; exact hfe) hne,
          walkShape_right (s := (p - 1) / 2 ^ ℓ) hs0 hfe hfs,
          shiftShape_cons, List.cons_append]
        congr 1
        · rw [hprod1, hprod2]
          have hminshift : ∀ x : ℕ, min (2 ^ q + x) (2 ^ q + p) = 2 ^ q + min x p := by
            intro x
            omega
          rw [hminshift]
        · rw [hstep, hstep, hdivm, hdivp, hexp1]
          exact walkShape_top_extend q p m (ℓ + 1) hm hmp hp (by omega)
    · -- an odd index: a complete left sibling in both walks
      have harro : ∀ x : ℕ, x % 2 = 1 →
          2 ^ (q - ℓ) + x - 1 = 2 ^ (q - ℓ) + (x - 1) := by
        intro x hx
        omega
      have hprodo : (2 ^ (q - ℓ) + (m - 1) / 2 ^ ℓ - 1) * 2 ^ ℓ =
          2 ^ q + ((m - 1) / 2 ^ ℓ - 1) * 2 ^ ℓ := by
        rw [harro _ hfo, Nat.add_mul, hmul]
      have hprod0 : (2 ^ (q - ℓ) + (m - 1) / 2 ^ ℓ) * 2 ^ ℓ =
          2 ^ q + (m - 1) / 2 ^ ℓ * 2 ^ ℓ := by
        rw [Nat.add_mul, hmul]
      rw [walkShape_odd (s := 2 ^ (q - ℓ) + (p - 1) / 2 ^ ℓ) (hglobne _)
          (by rw [hparity]; exact hfo),
        walkShape_odd (s := (p - 1) / 2 ^ ℓ) hs0 hfo,
        shiftShape_cons, List.cons_append]
      congr 1
      · rw [hprodo, hprod0]
      · rw [hstep, hstep, hdivm, hdivp, hexp1]
        exact walkShape_top_extend q p m (ℓ + 1) hm hmp hp (by omega)
termination_by q - ℓ
decreasing_by
  · omega
  · omega
  · omega

/-! ## The centerpiece -/

/-- The R-171 walk-shape equivalence: for every strict prefix boundary
and both generator modes, the `SUBPROOF` interval list is the seeded
fn/sn walk interval list. Every construct a faithful port can get
wrong, the power-of-two seed, the `m - 1`/`n - 1` encodings, the
trailing-one strip, the equal-index realignment, and the final
sibling order, passes through this equation. -/
theorem walkShape_eq_subproofShape (n m : ℕ) (whole : Bool) (h1 : 1 ≤ m)
    (h2 : m < n) :
    subproofShape 0 n m whole = verifierShape m n whole := by
  have hn2 : 2 ≤ n := by omega
  have hq1 : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
  have hq2 : n - 1 < 2 ^ (Nat.log 2 (n - 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (n - 1)
  have hsplitn : splitCount n = 2 ^ Nat.log 2 (n - 1) := rfl
  have hguard : ¬(n ≤ m ∨ n - 0 ≤ 1) := by omega
  by_cases hm : m ≤ 2 ^ Nat.log 2 (n - 1)
  · have hL := subproofShape_left (lo := 0) (hi := n) (m := m) (whole := whole)
      hguard (by simp only [Nat.sub_zero, Nat.zero_add]; rw [hsplitn]; omega)
    rw [hL]
    simp only [Nat.sub_zero, Nat.zero_add]
    rw [hsplitn]
    by_cases hmk : m = 2 ^ Nat.log 2 (n - 1)
    · -- the prefix is the complete left subtree
      have hbase := subproofShape_base (lo := 0) (hi := 2 ^ Nat.log 2 (n - 1))
        (m := m) (whole := whole) (by omega)
      rw [hbase]
      unfold verifierShape
      have hpow2 : pow2 m := hmk ▸ pow2_two_pow _
      have ht : trailingOnes (m - 1) = Nat.log 2 (n - 1) := by
        rw [hmk, trailingOnes_pred_pow]
      have hposq : (0 : ℕ) < 2 ^ Nat.log 2 (n - 1) := by positivity
      have hf0 : (m - 1) / 2 ^ trailingOnes (m - 1) = 0 := by
        rw [ht]
        exact Nat.div_eq_of_lt (by omega)
      have hs1 : (n - 1) / 2 ^ trailingOnes (m - 1) = 1 := by
        rw [ht]
        have hp2 : (2 : ℕ) ^ (Nat.log 2 (n - 1) + 1) = 2 * 2 ^ Nat.log 2 (n - 1) := by
          rw [pow_succ]; ring
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hf0, hs1, ht]
      rw [walkShape_right (by omega) (by norm_num) (by omega)]
      rw [walkShape_zero]
      have hmin : min ((0 + 2) * 2 ^ Nat.log 2 (n - 1)) n = n := min_eq_right (by
        have hp2 : (2 : ℕ) ^ (Nat.log 2 (n - 1) + 1) = 2 * 2 ^ Nat.log 2 (n - 1) := by
          rw [pow_succ]; ring
        omega)
      rw [hmin]
      rcases whole with _ | _
      · simp [hmk, pow2_two_pow]
      · simp [hmk, pow2_two_pow]
    · -- the prefix lies strictly inside the left subtree
      have hrec := walkShape_eq_subproofShape (2 ^ Nat.log 2 (n - 1)) m whole h1
        (by omega)
      rw [hrec]
      unfold verifierShape
      have ht_le : trailingOnes (m - 1) ≤ Nat.log 2 (n - 1) := by
        have hle := two_pow_trailingOnes_le (m - 1)
        by_contra hcon
        have hge : (2 : ℕ) ^ (Nat.log 2 (n - 1) + 1) ≤ 2 ^ trailingOnes (m - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [List.append_assoc]
      congr 1
      exact (walkShape_split_extend (Nat.log 2 (n - 1)) n m (trailingOnes (m - 1))
        h1 hm (by omega) (by omega) ht_le).symm
  · -- the prefix reaches into the right subtree
    have hR := subproofShape_right (lo := 0) (hi := n) (m := m) (whole := whole)
      hguard (by simp only [Nat.sub_zero, Nat.zero_add]; rw [hsplitn]; omega)
    rw [hR]
    simp only [Nat.sub_zero, Nat.zero_add]
    rw [hsplitn]
    have hshift : subproofShape (2 ^ Nat.log 2 (n - 1)) n m false =
        shiftShape (2 ^ Nat.log 2 (n - 1))
          (subproofShape 0 (n - 2 ^ Nat.log 2 (n - 1)) (m - 2 ^ Nat.log 2 (n - 1))
            false) := by
      have := subproofShape_shift (2 ^ Nat.log 2 (n - 1)) 0
        (n - 2 ^ Nat.log 2 (n - 1)) (m - 2 ^ Nat.log 2 (n - 1)) false
      rw [Nat.add_zero] at this
      have harr1 : 2 ^ Nat.log 2 (n - 1) + (n - 2 ^ Nat.log 2 (n - 1)) = n := by omega
      have harr2 : 2 ^ Nat.log 2 (n - 1) + (m - 2 ^ Nat.log 2 (n - 1)) = m := by omega
      rwa [harr1, harr2] at this
    have hrec := walkShape_eq_subproofShape (n - 2 ^ Nat.log 2 (n - 1))
      (m - 2 ^ Nat.log 2 (n - 1)) false (by omega) (by omega)
    rw [hshift, hrec]
    unfold verifierShape
    have hposq : (0 : ℕ) < 2 ^ Nat.log 2 (n - 1) := by positivity
    have hp2 : (2 : ℕ) ^ (Nat.log 2 (n - 1) + 1) = 2 * 2 ^ Nat.log 2 (n - 1) := by
      rw [pow_succ]; ring
    -- the sub-prefix is small enough that trailing ones agree
    have hmsub : m - 2 ^ Nat.log 2 (n - 1) - 1 + 1 < 2 ^ Nat.log 2 (n - 1) := by omega
    have harrm : 2 ^ Nat.log 2 (n - 1) + (m - 2 ^ Nat.log 2 (n - 1) - 1) = m - 1 := by
      omega
    have ht_eq : trailingOnes (m - 1) = trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1) := by
      rw [← harrm, trailingOnes_pow_add hmsub]
    have ht_le : trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1) ≤ Nat.log 2 (n - 1) := by
      have hle := two_pow_trailingOnes_le (m - 2 ^ Nat.log 2 (n - 1) - 1)
      by_contra hcon
      have hge : (2 : ℕ) ^ (Nat.log 2 (n - 1) + 1) ≤
          2 ^ trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hnot : ¬pow2 m :=
      not_pow2_of_between (q := Nat.log 2 (n - 1)) (by omega) (by omega)
    have hlift := walkShape_top_extend (Nat.log 2 (n - 1))
      (n - 2 ^ Nat.log 2 (n - 1)) (m - 2 ^ Nat.log 2 (n - 1))
      (trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1)) (by omega) (by omega)
      (by omega) ht_le
    -- identify the lifted walk with the full walk
    have harrn : 2 ^ Nat.log 2 (n - 1) + (n - 2 ^ Nat.log 2 (n - 1)) = n := by omega
    have hdm : (m - 1) / 2 ^ trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1) =
        2 ^ (Nat.log 2 (n - 1) - trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1)) +
          (m - 2 ^ Nat.log 2 (n - 1) - 1) /
            2 ^ trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1) := by
      have h := pow_add_div (q := Nat.log 2 (n - 1))
        (ℓ := trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1))
        (m - 2 ^ Nat.log 2 (n - 1) - 1) ht_le
      rwa [harrm] at h
    have harrn1 : 2 ^ Nat.log 2 (n - 1) + (n - 2 ^ Nat.log 2 (n - 1) - 1) = n - 1 := by
      omega
    have hdn : (n - 1) / 2 ^ trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1) =
        2 ^ (Nat.log 2 (n - 1) - trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1)) +
          (n - 2 ^ Nat.log 2 (n - 1) - 1) /
            2 ^ trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1) := by
      have h := pow_add_div (q := Nat.log 2 (n - 1))
        (ℓ := trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1))
        (n - 2 ^ Nat.log 2 (n - 1) - 1) ht_le
      rwa [harrn1] at h
    -- the seeds coincide once the top bit distributes over the product
    have hseed : 2 ^ Nat.log 2 (n - 1) +
        (m - 2 ^ Nat.log 2 (n - 1) - 1) /
          2 ^ trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1) *
          2 ^ trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1) =
        (2 ^ (Nat.log 2 (n - 1) - trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1)) +
          (m - 2 ^ Nat.log 2 (n - 1) - 1) /
            2 ^ trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1)) *
          2 ^ trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1) := by
      rw [Nat.add_mul, ← pow_add]
      have hexp : Nat.log 2 (n - 1) - trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1) +
          trailingOnes (m - 2 ^ Nat.log 2 (n - 1) - 1) = Nat.log 2 (n - 1) := by omega
      rw [hexp]
    rw [harrn] at hlift
    have hfalse : ¬(false = true ∧ pow2 (m - 2 ^ Nat.log 2 (n - 1))) :=
      fun hcontra => Bool.false_ne_true hcontra.1
    have hwhole : ¬(whole = true ∧ pow2 m) := fun hcontra => hnot hcontra.2
    rw [if_neg hfalse, shiftShape_append, List.append_assoc, ← hlift]
    rw [ht_eq, hdm, hdn, if_neg hwhole, shiftShape_cons, shiftShape_nil, hseed]
    have hm2 : 2 ^ Nat.log 2 (n - 1) + (m - 2 ^ Nat.log 2 (n - 1)) = m := by omega
    rw [hm2]
termination_by n
decreasing_by
  · omega
  · omega

/-! ## The walk length -/

/-- The walk shape's length is the index-driven loop count. -/
theorem walkShape_length (n ℓ f s : ℕ) :
    (walkShape n ℓ f s).length = walkLen f s := by
  by_cases hs : s = 0
  · subst hs
    rw [walkShape_zero, walkLen_zero, List.length_nil]
  · rcases Nat.mod_two_eq_zero_or_one f with hfe | hfo
    · by_cases hfs : f = s
      · rw [walkShape_even_eq hs hfe hfs, walkLen_even_eq hs hfe hfs,
          List.length_cons, walkShape_length]
      · rw [walkShape_right hs hfe hfs, walkLen_right hs hfe hfs,
          List.length_cons, walkShape_length]
    · rw [walkShape_odd hs hfo, walkLen_odd hs hfo, List.length_cons,
        walkShape_length]
termination_by s
decreasing_by
  · subst f
    exact shiftRight_trailingZeros_succ_lt (by omega)
  · omega
  · omega

end MinervaOrder.HistoryTree

/-! The equivalence layer adds no axioms beyond the Mathlib baseline. -/

/-- info: 'MinervaOrder.HistoryTree.shiftShape_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shiftShape_nil

/-- info: 'MinervaOrder.HistoryTree.shiftShape_cons' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shiftShape_cons

/-- info: 'MinervaOrder.HistoryTree.shiftShape_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.shiftShape_append

/-- info: 'MinervaOrder.HistoryTree.subproofShape_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.subproofShape_shift

/-- info: 'MinervaOrder.HistoryTree.walkShape_pow2_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkShape_pow2_prefix

/-- info: 'MinervaOrder.HistoryTree.walkShape_split_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkShape_split_extend

/-- info: 'MinervaOrder.HistoryTree.walkShape_top_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkShape_top_extend

/-- info: 'MinervaOrder.HistoryTree.walkShape_eq_subproofShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkShape_eq_subproofShape

/-- info: 'MinervaOrder.HistoryTree.walkShape_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkShape_length

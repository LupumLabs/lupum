/-!
# The Lemma 18 recurrence and its exact-base bound

 G12 (intake lines 113-136; report lines 223-248), audited. Source: the 2026
geometric-dimension paper in two versions, arXiv 2602.15483v1 (Lemma 18 pp. 12-13,
Theorem 14 p. 11) and ICALP 2026, LIPIcs 374:177 (177:12-13, 177:11). The recurrence of
Lemma 18, with `n'` controls, `d` counters, displacement bound `M` and largest target
coordinate `Y`:

`K 0 = n' - 1`, `K i = n' d^i ∏ (j < i) (Y + M K j) + K (i - 1)`.

`K` is computed with the running product (`KP`); `K_succ` states the recurrence with the
product over `List.range`. The ordering factor `d^i` is part of the recurrence.

`K_le_pow` is our exact-base statement: with `B = 2 n' d (M + Y + 1)` and
`h i = 2^(i+1) - 1`, `K i ≤ B ^ h i` for `1 ≤ n'` and `1 ≤ d`. It implies Theorem 14 and
the polynomial-base Claim 19 of the paper, whose printed proof has slips. The explicit
constant `A = 4ndM(Y+1)` occurs in the arXiv proof, not in the Claim 19 statement, and it
holds for `M ≥ 1`. The proof here is a direct induction with no division, and it does not
use `a + b ≤ 2 a b`. It holds when `n' = 1`, `Y = 0` or `M = 0`.
`K_le_pow_of_dim_zero_false` shows that `1 ≤ d` is necessary.

The pins record three slips of the text (report lines 230-236):
- `orderedCount_eq` (slip 1, Claim 16 count): with thresholds `(1, 2)` and no fixed order of
  the coordinates, three vectors are bounded, not `1 * 2 = 2`; the bound `g! ∏ C_i = 4`
  holds. The slip is in the proof in both versions; the printed statement survives through
  the `d^g` slack. defines C-bounded (its report lines 1974-1982); that definition is
  equivalent to `orderedBounded` and gives the same three vectors for thresholds `(1, 2)`.
- `add_le_two_mul_false` (slip 4): `a + b ≤ 2 a b` is false at `(0, 1)`.
- `prod_pow_two_eq` (slip 5): `∏ (j < g) A^(2^(j+1)) = A^(2^(g+1) - 2)`, not
  `A^(2^(g+1) - 1)`.
Slips 4 and 5 are in the arXiv v1 proof only; the ICALP version omits the Claim 19 proof.

This file makes no claim about runs; it is arithmetic only.
-/

namespace Minerva.Experiments.FutureEvidence.VectorRunRecurrence

/-- The product of a list of naturals. -/
def prod (l : List Nat) : Nat := l.foldr (· * ·) 1

private theorem foldr_mul (l : List Nat) (a : Nat) :
    l.foldr (· * ·) a = l.foldr (· * ·) 1 * a := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons, ih, Nat.mul_assoc]

private theorem prod_append_singleton (l : List Nat) (a : Nat) :
    prod (l ++ [a]) = prod l * a := by
  simp only [prod, List.foldr_append, List.foldr_cons, List.foldr_nil, Nat.mul_one]
  exact foldr_mul l a

/-- The pair `(K i, ∏ (j ≤ i) (Y + M K j))`. -/
def KP (n' d M Y : Nat) : Nat → Nat × Nat
  | 0 => (n' - 1, Y + M * (n' - 1))
  | i + 1 =>
    let p := KP n' d M Y i
    let k := n' * d ^ (i + 1) * p.2 + p.1
    (k, p.2 * (Y + M * k))

/-- The Lemma 18 recurrence. -/
def K (n' d M Y i : Nat) : Nat := (KP n' d M Y i).1

theorem K_zero (n' d M Y : Nat) : K n' d M Y 0 = n' - 1 := rfl

private theorem KP_snd (n' d M Y i : Nat) :
    (KP n' d M Y i).2 = prod ((List.range (i + 1)).map fun j => Y + M * K n' d M Y j) := by
  induction i with
  | zero => simp [KP, K, prod]
  | succ i ih =>
    rw [List.range_succ (n := i + 1)]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [prod_append_singleton, ← ih]
    rfl

/-- The recurrence step: `K (i+1) = n' d^(i+1) ∏ (j < i+1) (Y + M K j) + K i`. -/
theorem K_succ (n' d M Y i : Nat) :
    K n' d M Y (i + 1) =
      n' * d ^ (i + 1) * prod ((List.range (i + 1)).map fun j => Y + M * K n' d M Y j) +
        K n' d M Y i := by
  rw [← KP_snd]
  rfl

/-- `B = 2 n' d (M + Y + 1)`. -/
def B (n' d M Y : Nat) : Nat := 2 * n' * d * (M + Y + 1)

/-- `h i = 2^(i+1) - 1`. -/
def h (i : Nat) : Nat := 2 ^ (i + 1) - 1

/-! ## The direct induction -/

private def E : Nat → Nat
  | 0 => h 0
  | i + 1 => E i + h (i + 1)

private theorem h_succ (i : Nat) : h (i + 1) + 1 = 2 * (h i + 1) := by
  have p : 2 ^ (i + 1 + 1) = 2 ^ (i + 1) * 2 := Nat.pow_succ 2 (i + 1)
  have q : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
  simp only [h]
  omega

private theorem E_add (i : Nat) : E i + i + 2 = h (i + 1) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have s := h_succ (i + 1)
    simp only [E]
    omega

private theorem factor_le {M Y k q : Nat} (hk : k ≤ q) (hq : 1 ≤ q) :
    Y + M * k ≤ (M + Y + 1) * q := by
  have a : M * k ≤ M * q := Nat.mul_le_mul_left M hk
  have b : Y ≤ Y * q := Nat.le_mul_of_pos_right Y hq
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

private theorem coeff_le {n' d M Y : Nat} (hn : 1 ≤ n') (i : Nat) :
    n' * d ^ (i + 1) * (M + Y + 1) ^ (i + 1) ≤ B n' d M Y ^ (i + 1) := by
  have a : n' ≤ n' ^ (i + 1) := by
    calc n' = n' ^ 1 := (Nat.pow_one n').symm
      _ ≤ n' ^ (i + 1) := Nat.pow_le_pow_right hn (by omega)
  have b : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
  calc n' * d ^ (i + 1) * (M + Y + 1) ^ (i + 1)
      ≤ 2 ^ (i + 1) * n' ^ (i + 1) * d ^ (i + 1) * (M + Y + 1) ^ (i + 1) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul ?_ (Nat.le_refl _)) (Nat.le_refl _)
        calc n' = 1 * n' := (Nat.one_mul n').symm
          _ ≤ 2 ^ (i + 1) * n' ^ (i + 1) := Nat.mul_le_mul b a
    _ = B n' d M Y ^ (i + 1) := by simp only [B, Nat.mul_pow]

private theorem bound (n' d M Y : Nat) (hn : 1 ≤ n') (hd : 1 ≤ d) (i : Nat) :
    K n' d M Y i ≤ B n' d M Y ^ h i ∧
      (KP n' d M Y i).2 ≤ (M + Y + 1) ^ (i + 1) * B n' d M Y ^ E i := by
  have hB : 2 ≤ B n' d M Y := by
    have a : 1 * 1 ≤ n' * d := Nat.mul_le_mul hn hd
    have b : 1 * 1 ≤ n' * d * (M + Y + 1) := Nat.mul_le_mul (by omega) (by omega)
    have : B n' d M Y = 2 * (n' * d * (M + Y + 1)) := by
      simp only [B, Nat.mul_assoc]
    omega
  have pos : ∀ e, 1 ≤ B n' d M Y ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  induction i with
  | zero =>
    have k0 : K n' d M Y 0 ≤ B n' d M Y ^ h 0 := by
      have a : n' ≤ n' * d := Nat.le_mul_of_pos_right n' hd
      have b : n' * d ≤ n' * d * (M + Y + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have c : B n' d M Y = 2 * (n' * d * (M + Y + 1)) := by
        simp only [B, Nat.mul_assoc]
      have e : h 0 = 1 := rfl
      rw [K_zero, e, Nat.pow_one]
      omega
    refine ⟨k0, ?_⟩
    have f := factor_le (M := M) (Y := Y) k0 (pos _)
    simpa [KP, E, K] using f
  | succ i ih =>
    obtain ⟨hK, ihP⟩ := ih
    have step := E_add i
    have hle : h i ≤ E i + i + 1 := by
      have s := h_succ i
      omega
    have prodTerm : n' * d ^ (i + 1) * (KP n' d M Y i).2 ≤ B n' d M Y ^ (E i + i + 1) := by
      calc n' * d ^ (i + 1) * (KP n' d M Y i).2
          ≤ n' * d ^ (i + 1) * ((M + Y + 1) ^ (i + 1) * B n' d M Y ^ E i) :=
            Nat.mul_le_mul_left _ ihP
        _ = n' * d ^ (i + 1) * (M + Y + 1) ^ (i + 1) * B n' d M Y ^ E i := by
            simp only [Nat.mul_assoc]
        _ ≤ B n' d M Y ^ (i + 1) * B n' d M Y ^ E i :=
            Nat.mul_le_mul_right _ (coeff_le hn i)
        _ = B n' d M Y ^ (E i + i + 1) := by
            rw [← Nat.pow_add]
            congr 1
            omega
    have prev : K n' d M Y i ≤ B n' d M Y ^ (E i + i + 1) :=
      Nat.le_trans hK (Nat.pow_le_pow_right (by omega) hle)
    have kS : K n' d M Y (i + 1) ≤ B n' d M Y ^ h (i + 1) := by
      have e : K n' d M Y (i + 1) = n' * d ^ (i + 1) * (KP n' d M Y i).2 + K n' d M Y i :=
        rfl
      have p : B n' d M Y ^ h (i + 1) = B n' d M Y ^ (E i + i + 1) * B n' d M Y := by
        rw [← step, Nat.pow_succ]
      have m : 2 * B n' d M Y ^ (E i + i + 1) ≤ B n' d M Y ^ (E i + i + 1) * B n' d M Y := by
        rw [Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ hB
      omega
    refine ⟨kS, ?_⟩
    have f := factor_le (M := M) (Y := Y) kS (pos _)
    have e : (KP n' d M Y (i + 1)).2 = (KP n' d M Y i).2 * (Y + M * K n' d M Y (i + 1)) :=
      rfl
    rw [e]
    calc (KP n' d M Y i).2 * (Y + M * K n' d M Y (i + 1))
        ≤ ((M + Y + 1) ^ (i + 1) * B n' d M Y ^ E i) *
            ((M + Y + 1) * B n' d M Y ^ h (i + 1)) := Nat.mul_le_mul ihP f
      _ = (M + Y + 1) ^ (i + 1 + 1) * B n' d M Y ^ E (i + 1) := by
          simp only [E, Nat.pow_succ, Nat.pow_add]
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Our exact-base bound: `K i ≤ B ^ h i` with `B = 2 n' d (M + Y + 1)` and
`h i = 2^(i+1) - 1`, for `1 ≤ n'` and `1 ≤ d`. `M` and `Y` can be zero. It implies
Theorem 14 and the polynomial-base Claim 19 of the paper, whose printed proof has slips. -/
theorem K_le_pow {n' d : Nat} (M Y : Nat) (hn : 1 ≤ n') (hd : 1 ≤ d) (i : Nat) :
    K n' d M Y i ≤ B n' d M Y ^ h i :=
  (bound n' d M Y hn hd i).1

/-- With `d = 0` the bound fails: `K 2 0 0 0 0 = 1` and `B = 0`. -/
theorem K_le_pow_of_dim_zero_false : ¬ K 2 0 0 0 0 ≤ B 2 0 0 0 ^ h 0 := by decide

/-! ## Pins of the slips -/

/-- Slip 4: `a + b ≤ 2 a b` is false at `(0, 1)`. -/
theorem add_le_two_mul_false : ¬ ∀ a b : Nat, a + b ≤ 2 * a * b :=
  fun h => absurd (h 0 1) (by decide)

/-- Thresholds `(1, 2)` with no fixed coordinate order: some order puts one coordinate
below `1` and the other below `2`. -/
def orderedBounded (x : Nat × Nat) : Bool :=
  (decide (x.1 < 1) && decide (x.2 < 2)) || (decide (x.2 < 1) && decide (x.1 < 2))

/-- Every bounded vector lies in `{0, 1}^2`, so the enumeration below is complete. -/
theorem orderedBounded_lt {x : Nat × Nat} (hx : orderedBounded x = true) :
    x.1 < 2 ∧ x.2 < 2 := by
  simp only [orderedBounded, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
  omega

/-- Slip 1: three bounded vectors `(0,0)`, `(0,1)`, `(1,0)`, not `1 * 2`; the bound with the
ordering factor `2! * (1 * 2) = 4` holds. -/
theorem orderedCount_eq :
    (((List.range 2).flatMap fun a => (List.range 2).map fun b => (a, b)).filter
        orderedBounded) = [(0, 0), (0, 1), (1, 0)] ∧
      3 ≠ 1 * 2 ∧ 3 ≤ 2 * (1 * 2) := by
  decide

/-- Slip 5: `∏ (j < g) A^(2^(j+1)) = A^(2^(g+1) - 2)`. -/
theorem prod_pow_two_eq (A g : Nat) :
    prod ((List.range g).map fun j => A ^ 2 ^ (j + 1)) = A ^ (2 ^ (g + 1) - 2) := by
  induction g with
  | zero => simp [prod]
  | succ g ih =>
    rw [List.range_succ (n := g)]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [prod_append_singleton, ih, ← Nat.pow_add]
    congr 1
    have p : 2 ^ (g + 1 + 1) = 2 ^ (g + 1) * 2 := Nat.pow_succ 2 (g + 1)
    have q : 2 ≤ 2 ^ (g + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (g + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- The written exponent `2^(g+1) - 1` is false at `A = 2`, `g = 1`. -/
theorem prod_pow_two_ne : prod ((List.range 1).map fun j => 2 ^ 2 ^ (j + 1)) ≠
    2 ^ (2 ^ (1 + 1) - 1) := by
  decide

end Minerva.Experiments.FutureEvidence.VectorRunRecurrence

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.prod' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.prod

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.KP' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.KP

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.K' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.K

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.K_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.K_zero

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.K_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.K_succ

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.B' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.B

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.h' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.h

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.K_le_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.K_le_pow

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.K_le_pow_of_dim_zero_false' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.K_le_pow_of_dim_zero_false

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.add_le_two_mul_false' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.add_le_two_mul_false

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.orderedBounded' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.orderedBounded

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.orderedBounded_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.orderedBounded_lt

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.orderedCount_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.orderedCount_eq

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.prod_pow_two_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.prod_pow_two_eq

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRunRecurrence.prod_pow_two_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRunRecurrence.prod_pow_two_ne

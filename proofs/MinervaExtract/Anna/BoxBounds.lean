import Anna.Encodings

/-! Peeling an integer interval frees whole low digits, varies one
    more and keeps the higher digits fixed. The remaining lower
    bound gains alignment or leaves a strictly shorter suffix. -/

set_option autoImplicit false

namespace Anna.BoxBounds

def digit (n d : Nat) := n / 256 ^ d % 256

structure Selected (width lo hi d : Nat) : Prop where
  small : d < width
  aligned : lo % 256 ^ d = 0
  room : lo + (256 ^ d - 1) ≤ hi
  maximal : d + 1 < width → lo % 256 ^ (d + 1) = 0 → hi < lo + (256 ^ (d + 1) - 1)

def extra (lo hi d : Nat) :=
  min ((hi - lo - (256 ^ d - 1)) / 256 ^ d) (255 - digit lo d)

def last (lo hi d : Nat) := lo + extra lo hi d * 256 ^ d + (256 ^ d - 1)

variable {w lo hi d : Nat}

theorem limits (sel : Selected w lo hi d) :
    lo ≤ last lo hi d ∧ last lo hi d ≤ hi ∧ digit lo d + extra lo hi d ≤ 255 := by
  have high : digit lo d < 256 := Nat.mod_lt _ (by decide)
  have cnt : extra lo hi d ≤ 255 - digit lo d := min_le_right _ _
  have room := sel.room
  have fits : extra lo hi d * 256 ^ d ≤ hi - lo - (256 ^ d - 1) :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 256 ^ d)).mp (min_le_left _ _)
  unfold last
  omega

/-- info: 'Anna.BoxBounds.limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms limits

private theorem factor (sel : Selected w lo hi d) :
    last lo hi d + 1 = (lo / 256 ^ d + extra lo hi d + 1) * 256 ^ d := by
  have split : lo / 256 ^ d * 256 ^ d = lo := Nat.div_mul_cancel
    (Nat.dvd_of_mod_eq_zero sel.aligned)
  have pos : 0 < 256 ^ d := by positivity
  rw [Nat.add_mul, Nat.add_mul, split, Nat.one_mul, last]
  omega

private theorem block (sel : Selected w lo hi d) (x : Nat) :
    lo ≤ x ∧ x ≤ last lo hi d ↔
    lo / 256 ^ d ≤ x / 256 ^ d ∧ x / 256 ^ d ≤ lo / 256 ^ d + extra lo hi d := by
  have pos : 0 < 256 ^ d := by positivity
  have split : lo / 256 ^ d * 256 ^ d = lo := Nat.div_mul_cancel
    (Nat.dvd_of_mod_eq_zero sel.aligned)
  rw [Nat.le_div_iff_mul_le pos, split,
    show x / 256 ^ d ≤ lo / 256 ^ d + extra lo hi d ↔ _ from Nat.lt_succ_iff.symm,
    Nat.div_lt_iff_lt_mul pos, ← factor sel]
  omega

theorem digits (sel : Selected w lo hi d) (x : Nat) :
    lo ≤ x ∧ x ≤ last lo hi d ↔
      x / 256 ^ (d + 1) = last lo hi d / 256 ^ (d + 1) ∧
      digit lo d ≤ digit x d ∧ digit x d ≤ digit lo d + extra lo hi d := by
  obtain ⟨ge, _, cap⟩ := limits sel
  have endAt := (block sel (last lo hi d)).mp ⟨ge, le_rfl⟩
  rw [block sel, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  unfold digit at *
  omega

/-- info: 'Anna.BoxBounds.digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digits

/-- At alignment k, at most w-k upward steps remain. If fewer
    than 256^k values remain, each step lowers the free digit count. -/
def Fuel (w lo hi n : Nat) : Prop :=
  ∃ k ≤ w, lo % 256 ^ k = 0 ∧
    (2 * w ≤ k + n ∨ (k ≤ n ∧ hi < lo + (256 ^ k - 1)))

theorem start (w lo hi : Nat) : Fuel w lo hi (2 * w) :=
  ⟨0, Nat.zero_le _, by simpa using Nat.mod_one lo, .inl (by omega)⟩

/-- info: 'Anna.BoxBounds.start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms start

theorem positive {n : Nat} (bound : Fuel w lo hi n) (ord : lo ≤ hi) (width : 0 < w) :
    0 < n := by
  obtain ⟨k, _, _, more | ⟨le, less⟩⟩ := bound
  · omega
  · cases k with
    | zero => simp [Nat.not_lt_of_ge ord] at less
    | succ => omega

/-- info: 'Anna.BoxBounds.positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms positive

private theorem aligned_below {i k n : Nat} (le : i ≤ k) (alignment : n % 256 ^ k = 0) :
    n % 256 ^ i = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow 256 le) (Nat.dvd_of_mod_eq_zero alignment))

-- If at least one more complete suffix fits, the varied digit
-- must have reached 255. The next lower bound is then aligned one byte higher.
private theorem carry (sel : Selected w lo hi d) (fit : hi < 256 ^ w)
    (more : last lo hi d + 1 + (256 ^ d - 1) ≤ hi) :
    (last lo hi d + 1) % 256 ^ (d + 1) = 0 ∧ lo % 256 ^ (d + 1) ≠ 0 := by
  have pos : 0 < 256 ^ d := by positivity
  have full : extra lo hi d + 1 ≤ (hi - lo - (256 ^ d - 1)) / 256 ^ d := by
    rw [Nat.le_div_iff_mul_le pos, Nat.add_mul, Nat.one_mul]
    unfold last at more
    omega
  have eq : extra lo hi d = 255 - digit lo d := by unfold extra at *; omega
  have next : (last lo hi d + 1) % 256 ^ (d + 1) = 0 := by
    rw [factor sel, pow_succ, Nat.mul_comm (256 ^ d)]
    apply Nat.mod_eq_zero_of_dvd
    apply Nat.mul_dvd_mul_right
    apply Nat.dvd_of_mod_eq_zero
    unfold digit at eq
    omega
  by_cases aligned : lo % 256 ^ (d + 1) = 0
  · have zero : digit lo d = 0 := by
      have dv := Nat.dvd_of_mod_eq_zero aligned
      rw [pow_succ] at dv
      exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_div_iff_mul_dvd
        (Nat.dvd_of_mod_eq_zero sel.aligned)).mpr dv)
    rw [zero] at eq
    rw [last, eq] at more
    have past : lo + 256 ^ (d + 1) ≤ hi := by rw [pow_succ]; omega
    have small := sel.small
    by_cases top : d + 1 = w
    · rw [top] at past
      omega
    · have := sel.maximal (by omega) aligned
      omega
  · exact ⟨next, aligned⟩

theorem progress {n : Nat} (sel : Selected w lo hi d) (fit : hi < 256 ^ w)
    (bound : Fuel w lo hi (n + 1)) : Fuel w (last lo hi d + 1) hi n := by
  obtain ⟨k, cap, aligned, count⟩ := bound
  have small := sel.small
  have room := sel.room
  have below : d < k ∨ 2 * w ≤ k + (n + 1) := by
    rcases count with c | ⟨_, fewer⟩
    · exact .inr c
    · left
      by_contra! le
      have : 256 ^ k ≤ 256 ^ d := Nat.pow_le_pow_right (by decide) le
      omega
  by_cases more : last lo hi d + 1 + (256 ^ d - 1) ≤ hi
  · obtain ⟨next, early⟩ := carry sel fit more
    have le : k ≤ d := by
      by_contra! lt
      exact early (aligned_below lt aligned)
    exact ⟨d + 1, small, next, .inl (by omega)⟩
  · have next : (last lo hi d + 1) % 256 ^ d = 0 := by
      rw [factor sel, Nat.mul_mod_left]
    exact ⟨d, small.le, next, .inr ⟨by omega, by omega⟩⟩

/-- info: 'Anna.BoxBounds.progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms progress

end Anna.BoxBounds

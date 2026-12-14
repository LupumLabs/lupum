/- Bitset lemmas and total specifications of the pure helpers of `Adapter.Funs`.

   A state set is one `u64`; bit `p` holds product id `p`. Every specification here
   is total under `Static`: the generated helper returns `ok`, and its result is
   characterized by `Nat.testBit`. -/
import Minerva.Verification.Adapter.Semantics

open Aeneas Aeneas.Std Result ControlFlow Error WP

namespace Minerva.Verification.Adapter

/-! ## Generic loops -/

/-- A loop over `(acc, index)` that advances the index below `n` and stops at `n`. -/
theorem fold_spec {σ : Type} (n : ℕ) (inv : σ → ℕ → Prop)
    (body : σ × Std.Usize → Result (ControlFlow (σ × Std.Usize) σ))
    (hstep : ∀ (acc : σ) (i : Std.Usize), i.val < n → inv acc i.val →
      ∃ (acc' : σ) (i1 : Std.Usize), i1.val = i.val + 1 ∧ body (acc, i) = ok (cont (acc', i1)) ∧
        inv acc' (i.val + 1))
    (hdone : ∀ (acc : σ) (i : Std.Usize), n ≤ i.val → body (acc, i) = ok (done acc))
    (acc : σ) (i : Std.Usize) (hi : i.val ≤ n) (h : inv acc i.val) :
    ∃ r, loop body (acc, i) = ok r ∧ inv r n := by
  apply spec_imp_exists
  apply loop.spec_decr_nat (measure := fun st => n - st.2.val)
    (inv := fun st => st.2.val ≤ n ∧ inv st.1 st.2.val)
  · rintro ⟨acc', i'⟩ ⟨hle, hinv⟩
    simp only at hle hinv
    by_cases hlt : i'.val < n
    · obtain ⟨acc'', i1, hi1, hb, hinv'⟩ := hstep acc' i' hlt hinv
      rw [hb, spec_ok]
      refine ⟨⟨by simp only; omega, by simp only; rw [hi1]; exact hinv'⟩, by simp only; omega⟩
    · rw [hdone acc' i' (by omega), spec_ok]
      have : i'.val = n := by omega
      rw [← this]; exact hinv
  · exact ⟨hi, h⟩

theorem scan_spec {δ : Type} (n : ℕ) (P : ℕ → Prop) (F : ℕ → δ → Prop)
    (body : Option δ × Std.Usize × Bool →
      Result (ControlFlow (Option δ × Std.Usize × Bool) (Option δ)))
    (hstep : ∀ (found : Option δ) (i : Std.Usize), i.val < n →
      (P i.val ∧ ∃ i1 : Std.Usize, i1.val = i.val + 1 ∧
          body (found, i, false) = ok (cont (found, i1, false))) ∨
        (¬ P i.val ∧ ∃ d, F i.val d ∧ body (found, i, false) = ok (cont (some d, i, true))))
    (hstop : ∀ (found : Option δ) (i : Std.Usize), i.val < n →
      body (found, i, true) = ok (done found))
    (hdone : ∀ (found : Option δ) (i : Std.Usize) stop, n ≤ i.val →
      body (found, i, stop) = ok (done found)) :
    ∃ r, loop body (none, 0#usize, false) = ok r ∧
      (r = none ↔ ∀ j < n, P j) ∧
      ∀ d, r = some d → ∃ j < n, (∀ j' < j, P j') ∧ ¬ P j ∧ F j d := by
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun st => 2 * (n - st.2.1.val) + if st.2.2 then 0 else 1)
    (inv := fun st => st.2.1.val ≤ n ∧
      (st.2.2 = false → st.1 = none ∧ ∀ j < st.2.1.val, P j) ∧
      (st.2.2 = true → st.2.1.val < n ∧ ∃ d, st.1 = some d ∧
        (∀ j' < st.2.1.val, P j') ∧ ¬ P st.2.1.val ∧ F st.2.1.val d))
  · rintro ⟨found, i, stop⟩ ⟨hle, hfalse, htrue⟩
    simp only at hle hfalse htrue
    by_cases hlt : i.val < n
    · cases stop with
      | true =>
        obtain ⟨_, d, rfl, hprev, hnot, hF⟩ := htrue rfl
        rw [hstop _ i hlt, spec_ok]
        dsimp only
        refine ⟨⟨(fun h => nomatch h), fun h => absurd (h _ hlt) hnot⟩, fun d' h => ?_⟩
        cases h
        exact ⟨i.val, hlt, hprev, hnot, hF⟩
      | false =>
        obtain ⟨rfl, hprev⟩ := hfalse rfl
        rcases hstep none i hlt with ⟨hP, i1, hi1, hb⟩ | ⟨hnP, d, hF, hb⟩
        · rw [hb, spec_ok]; dsimp only
          refine ⟨⟨by omega, fun _ => ⟨rfl, fun j hj => ?_⟩, fun h => nomatch h⟩, ?_⟩
          rotate_left
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          rw [hi1] at hj
          rcases Nat.lt_or_ge j i.val with h | h
          · exact hprev j h
          · have : j = i.val := by omega
            rw [this]; exact hP
        · rw [hb, spec_ok]; dsimp only
          refine ⟨⟨hle, (fun h => nomatch h), fun _ => ⟨hlt, d, rfl, hprev, hnP, hF⟩⟩, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [hdone found i stop (by omega), spec_ok]; dsimp only
      cases stop with
      | true => exact absurd (htrue rfl).1 hlt
      | false =>
        obtain ⟨rfl, hprev⟩ := hfalse rfl
        refine ⟨⟨fun _ j hj => hprev j (by omega), fun _ => rfl⟩, fun d h => nomatch h⟩
  · refine ⟨by simp, fun _ => ⟨rfl, fun j hj => by simp at hj⟩, fun h => nomatch h⟩


/-! ## Scalars -/

/-- Membership in a state set. -/
def bits (x : Std.U64) (p : ℕ) : Prop := x.val.testBit p = true

theorem vec_index {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨_, hr, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  exact hr

theorem usize_succ (i : Std.Usize) (h : i.val < Usize.max) :
    ∃ i1 : Std.Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
  obtain ⟨i1, hi1, hv⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
  exact ⟨i1, hi1, by simpa using hv⟩

theorem cast_usize (x : Std.U16) : (UScalar.cast .Usize x).val = x.val := by simp

theorem cast_u16 (x : Std.Usize) (h : x.val < 65536) : (UScalar.cast .U16 x).val = x.val := by
  simp; omega

theorem le_usize_max {n : ℕ} (h : n ≤ 65536) : n ≤ Usize.max := by scalar_tac

theorem lift_ok {α : Type} (x : α) : lift x = ok x := rfl

theorem u64_lt (x : Std.U64) : x.val < 2 ^ 64 := by
  have := x.hBounds; simpa using this

theorem u64_size : Std.U64.size = 2 ^ 64 := by simp [Std.U64.size, Std.U64.numBits]

theorem u64_max_val : core.num.U64.MAX.val = 2 ^ 64 - 1 := by
  simp [core.num.U64.MAX, Std.U64.rMax]

theorem max_states_val : adapter.MAX_STATES.val = 64 := by simp [adapter.MAX_STATES]

theorem max_letters_val : adapter.MAX_LETTERS.val = 65536 := by simp [adapter.MAX_LETTERS]

theorem testBit_ge (x : Std.U64) {p : ℕ} (h : 64 ≤ p) : x.val.testBit p = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (u64_lt x) (Nat.pow_le_pow_right (by norm_num) h))

theorem bits_lt {x : Std.U64} {p : ℕ} (h : bits x p) : p < 64 := by
  by_contra hp
  rw [bits, testBit_ge x (by omega)] at h
  exact Bool.false_ne_true h

theorem u64_eq_iff (x y : Std.U64) : x = y ↔ ∀ p, x.val.testBit p = y.val.testBit p := by
  rw [UScalar.eq_equiv]
  exact ⟨fun h p => by rw [h], Nat.eq_of_testBit_eq⟩

theorem u64_zero_iff (x : Std.U64) : x = 0#u64 ↔ ∀ p, ¬ bits x p := by
  rw [u64_eq_iff]
  simp [bits]

theorem testBit_and (x y : Std.U64) (p : ℕ) :
    (x &&& y).val.testBit p = (x.val.testBit p && y.val.testBit p) := by
  rw [UScalar.val_and, Nat.testBit_land]

theorem testBit_or (x y : Std.U64) (p : ℕ) :
    (x ||| y).val.testBit p = (x.val.testBit p || y.val.testBit p) := by
  rw [UScalar.val_or, Nat.testBit_lor]

theorem testBit_xor (x y : Std.U64) (p : ℕ) :
    (x ^^^ y).val.testBit p = (x.val.testBit p ^^ y.val.testBit p) := by
  rw [UScalar.val_xor, Nat.testBit_xor]

theorem testBit_zero (p : ℕ) : (0#u64 : Std.U64).val.testBit p = false := by simp

theorem div_eq_iff_bounds {p k c : ℕ} (hk : 0 < k) : p / k = c ↔ c * k ≤ p ∧ p < c * k + k := by
  rw [Nat.div_eq_iff hk]; omega

/-- The block of plant state `state`: its `k` product ids. -/
theorem block_spec (state k : Std.Usize) (hk : 0 < k.val) (hs : (state.val + 1) * k.val ≤ 64) :
    ∃ b, adapter.block state k = ok b ∧
      ∀ p, b.val.testBit p = decide (p / k.val = state.val) := by
  have hk64 : k.val ≤ 64 := by nlinarith
  have hsk : state.val * k.val + k.val ≤ 64 := by nlinarith
  unfold adapter.block
  obtain ⟨i, hi, hiv, _⟩ := spec_imp_exists
    (Usize.sub_spec (x := adapter.MAX_STATES) (y := k) (by rw [max_states_val]; omega))
  rw [max_states_val] at hiv
  obtain ⟨i1, hi1, hi1v, _⟩ := spec_imp_exists
    (U64.ShiftRight_spec core.num.U64.MAX i (by omega))
  obtain ⟨i2, hi2, hi2v⟩ := spec_imp_exists
    (Usize.mul_spec (x := state) (y := k) (by scalar_tac))
  obtain ⟨b, hb, hbv, _⟩ := spec_imp_exists
    (U64.ShiftLeft_spec i1 i2 (by rw [hi2v]; omega))
  refine ⟨b, by simp only [hi, hi1, hi2, hb, bind_tc_ok], fun p => ?_⟩
  rw [hbv, u64_size, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hi1v, hi2v,
    Nat.testBit_shiftRight, u64_max_val, Nat.testBit_two_pow_sub_one, hiv]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  rw [div_eq_iff_bounds hk]
  omega

/-- One product id. -/
theorem bit_spec (state memory k : Std.Usize)
    (h : state.val * k.val + memory.val < 64) :
    ∃ b, adapter.bit state memory k = ok b ∧ b.val = 2 ^ (state.val * k.val + memory.val) := by
  unfold adapter.bit
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists
    (Usize.mul_spec (x := state) (y := k) (by scalar_tac))
  obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists
    (Usize.add_spec (x := i) (y := memory) (by rw [hiv]; scalar_tac))
  obtain ⟨b, hb, hbv, _⟩ := spec_imp_exists
    (U64.ShiftLeft_spec 1#u64 i1 (by rw [hi1v, hiv]; omega))
  refine ⟨b, by simp only [hi, hi1, hb, bind_tc_ok], ?_⟩
  rw [hbv, hi1v, hiv, u64_size]
  have h1 : (1#u64 : Std.U64).val = 1 := by simp
  rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)

theorem testBit_pow (n p : ℕ) : (2 ^ n).testBit p = decide (p = n) := by
  rw [Nat.testBit_two_pow]
  exact decide_eq_decide.mpr eq_comm

/-- A loop that joins one set per index below `n` into an accumulator. -/
theorem union_spec (n : ℕ) (R : ℕ → ℕ → Prop)
    (body : Std.U64 × Std.Usize → Result (ControlFlow (Std.U64 × Std.Usize) Std.U64))
    (hstep : ∀ (acc : Std.U64) (j : Std.Usize), j.val < n → ∃ x : Std.U64,
      (∀ q, bits x q ↔ R j.val q) ∧
        ∃ j1 : Std.Usize, j1.val = j.val + 1 ∧ body (acc, j) = ok (cont (acc ||| x, j1)))
    (hdone : ∀ (acc : Std.U64) (j : Std.Usize), n ≤ j.val → body (acc, j) = ok (done acc))
    (init : Std.U64) :
    ∃ r, loop body (init, 0#usize) = ok r ∧ ∀ q, bits r q ↔ bits init q ∨ ∃ j < n, R j q := by
  obtain ⟨r, hr, hinv⟩ := fold_spec n
    (fun acc j => ∀ q, bits acc q ↔ bits init q ∨ ∃ j' < j, R j' q) body
    (fun acc j hj hinv => by
      obtain ⟨x, hx, j1, hj1, hb⟩ := hstep acc j hj
      refine ⟨acc ||| x, j1, hj1, hb, fun q => ?_⟩
      rw [bits, testBit_or, Bool.or_eq_true, ← bits, ← bits, hinv q, hx q]
      constructor
      · rintro ((h | ⟨j', hj', h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨j', by omega, h⟩
        · exact Or.inr ⟨j.val, by omega, h⟩
      · rintro (h | ⟨j', hj', h⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_ge j' j.val with h' | h'
          · exact Or.inl (Or.inr ⟨j', h', h⟩)
          · have : j' = j.val := by omega
            subst this
            exact Or.inr h)
    hdone init 0#usize (by simp) (fun q => by simp)
  exact ⟨r, hr, hinv⟩

theorem or_zero (x : Std.U64) : x ||| 0#u64 = x := by
  rw [u64_eq_iff]; intro p; rw [testBit_or, testBit_zero, Bool.or_false]

/-! ## Product ids -/

theorem pid_div {k c m : ℕ} (hm : m < k) : (c * k + m) / k = c := by
  rw [div_eq_iff_bounds (by omega)]; omega

theorem pid_mod {k c m : ℕ} (hm : m < k) : (c * k + m) % k = m := by
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hm]

theorem stateOf_pid {k c m : ℕ} (hm : m < k) : stateOf k (pid k c m) = c := pid_div hm

theorem memOf_pid {k c m : ℕ} (hm : m < k) : memOf k (pid k c m) = m := pid_mod hm

theorem pid_split (k p : ℕ) : pid k (stateOf k p) (memOf k p) = p := Nat.div_add_mod' p k

theorem memOf_lt {k : ℕ} (hk : 0 < k) (p : ℕ) : memOf k p < k := Nat.mod_lt p hk

theorem pid_lt {k c m n : ℕ} (hc : c < n) (hm : m < k) : pid k c m < n * k := by
  unfold pid
  have : (c + 1) * k ≤ n * k := Nat.mul_le_mul_right k hc
  rw [Nat.succ_mul] at this
  omega

/-! ## Consequences of the static checks -/

namespace Static

variable {i : Inst}

theorem mems_pos (hs : Static i) (s : adapter.Side) : 0 < mems s i := by
  cases s
  · simp [mems]
  · exact hs.memories

theorem envelope (hs : Static i) (s : adapter.Side) :
    (plant s i).states.val * mems s i ≤ 64 := by
  cases s
  · simpa [plant, mems] using hs.canonical_envelope
  · exact hs.candidate_envelope

theorem mems_le (hs : Static i) (s : adapter.Side) : mems s i ≤ 64 := by
  cases s
  · simp [mems]
  · exact hs.memories_envelope

theorem states_le (hs : Static i) (s : adapter.Side) : (plant s i).states.val ≤ 64 := by
  have h1 := hs.envelope s
  have h2 := hs.mems_pos s
  nlinarith

theorem row_ok (hs : Static i) {s : adapter.Side} {r : adapter.Row}
    (hr : r ∈ (plant s i).rows.val) : RowOK i.alphabet (plant s i) s r := hs.rows s r hr

theorem source_lt (hs : Static i) {s : adapter.Side} {r : adapter.Row}
    (hr : r ∈ (plant s i).rows.val) : r.source.val < (plant s i).states.val :=
  (hs.row_ok hr).1

theorem block_le (hs : Static i) (s : adapter.Side) {c : ℕ} (hc : c < (plant s i).states.val) :
    (c + 1) * mems s i ≤ 64 :=
  le_trans (Nat.mul_le_mul_right _ hc) (hs.envelope s)

theorem pid_lt64 (hs : Static i) (s : adapter.Side) {c m : ℕ}
    (hc : c < (plant s i).states.val) (hm : m < mems s i) : pid (mems s i) c m < 64 :=
  lt_of_lt_of_le (pid_lt hc hm) (hs.envelope s)

theorem letter_target_lt (hs : Static i) {s : adapter.Side} {r : adapter.Row}
    (hr : r ∈ (plant s i).rows.val) {a t : ℕ} (ht : letterTarget a r.kind = some t) :
    t < (plant s i).states.val ∧ a < i.alphabet.letters.val := by
  have hok := (hs.row_ok hr).2
  revert ht hok
  cases r.kind with
  | Letter l t' =>
    intro ht hok
    simp only [letterTarget] at ht
    split at ht
    · cases ht
      rename_i hl
      exact ⟨hok.2, hl ▸ hok.1⟩
    · cases ht
  | _ => intro ht; simp [letterTarget] at ht

theorem letterStep_lt (hs : Static i) {s : adapter.Side} {a p q : ℕ}
    (h : LetterStep i s a p q) : a < i.alphabet.letters.val := by
  obtain ⟨r, hr, -, t, ht, -⟩ := h
  exact (hs.letter_target_lt hr ht).2

end Static

/-! ## Letter steps -/

theorem u16_eq_iff (x y : Std.U16) : x = y ↔ x.val = y.val := UScalar.eq_equiv x y

theorem letter_target_spec (kind : adapter.Kind) (letter : Std.U16) :
    ∃ o, adapter.letter_target kind letter = ok o ∧
      o.map (·.val) = letterTarget letter.val kind := by
  cases kind with
  | Letter l t =>
    simp only [adapter.letter_target, letterTarget]
    by_cases h : l = letter
    · rw [if_pos h, if_pos ((u16_eq_iff _ _).mp h)]
      exact ⟨_, rfl, by simp⟩
    · rw [if_neg h, if_neg (fun h' => h ((u16_eq_iff _ _).mpr h'))]
      exact ⟨_, rfl, rfl⟩
  | Silent _ => exact ⟨_, rfl, rfl⟩
  | Observe _ _ => exact ⟨_, rfl, rfl⟩
  | Choose _ _ _ => exact ⟨_, rfl, rfl⟩
  | Receipt _ _ => exact ⟨_, rfl, rfl⟩

/-- Row `r` steps `p` to `q` on letter `a`. -/
def RowLetter (k : ℕ) (r : adapter.Row) (a p q : ℕ) : Prop :=
  r.source.val = stateOf k p ∧ ∃ t, letterTarget a r.kind = some t ∧ q = pid k t (memOf k p)

theorem letterStep_iff (i : Inst) (s : adapter.Side) (a p q : ℕ) :
    LetterStep i s a p q ↔ ∃ r ∈ (plant s i).rows.val, RowLetter (mems s i) r a p q :=
  Iff.rfl

theorem letter_step_spec {i : Inst} (hs : Static i) (s : adapter.Side) (k : Std.Usize)
    (hk : k.val = mems s i) (r : adapter.Row) (hr : r ∈ (plant s i).rows.val)
    (set : Std.U64) (letter : Std.U16) :
    ∃ x, adapter.letter_step r k set letter = ok x ∧
      ∀ q, bits x q ↔ ∃ p, bits set p ∧ RowLetter k.val r letter.val p q := by
  have hk0 : 0 < k.val := hk ▸ hs.mems_pos s
  have hsrc := hs.source_lt hr
  have hsb : (r.source.val + 1) * k.val ≤ 64 := hk ▸ hs.block_le s hsrc
  unfold adapter.letter_step
  obtain ⟨o, ho, hov⟩ := letter_target_spec r.kind letter
  simp only [lift_ok, bind_tc_ok, ho]
  cases o with
  | none =>
    refine ⟨_, rfl, fun q => ⟨fun h => ?_, fun ⟨p, _, _, t, ht, _⟩ => ?_⟩⟩
    · simp [bits] at h
    · simp [← hov] at ht
  | some target =>
    simp only [Option.map_some] at hov
    have htl := (hs.letter_target_lt hr hov.symm).1
    have htb : (target.val + 1) * k.val ≤ 64 := hk ▸ hs.block_le s htl
    obtain ⟨b, hb, hbv⟩ := block_spec (UScalar.cast .Usize r.source) k hk0
      (by rw [cast_usize]; exact hsb)
    rw [cast_usize] at hbv
    obtain ⟨i2, hi2, hi2v⟩ := spec_imp_exists
      (Usize.mul_spec (x := UScalar.cast .Usize r.source) (y := k)
        (by rw [cast_usize]; exact le_usize_max (by nlinarith)))
    rw [cast_usize] at hi2v
    have hsk : r.source.val * k.val + k.val ≤ 64 := by rw [← Nat.succ_mul]; exact hsb
    have htk : target.val * k.val + k.val ≤ 64 := by rw [← Nat.succ_mul]; exact htb
    obtain ⟨i3, hi3, hi3v, _⟩ := spec_imp_exists
      (U64.ShiftRight_spec (set &&& b) i2 (by rw [hi2v]; omega))
    obtain ⟨i4, hi4, hi4v⟩ := spec_imp_exists
      (Usize.mul_spec (x := target) (y := k) (le_usize_max (by nlinarith)))
    obtain ⟨x, hx, hxv, _⟩ := spec_imp_exists
      (U64.ShiftLeft_spec i3 i4 (by rw [hi4v]; omega))
    refine ⟨x, by simp only [hb, hi2, hi3, hi4, hx, bind_tc_ok], fun q => ?_⟩
    rw [bits, hxv, u64_size, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hi3v, hi4v,
      Nat.testBit_shiftRight, testBit_and, hbv, hi2v]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    constructor
    · rintro ⟨hq64, hqt, hset, hdiv⟩
      rw [div_eq_iff_bounds hk0] at hdiv
      refine ⟨r.source.val * k.val + (q - target.val * k.val), hset, ?_, target.val, hov.symm, ?_⟩
      · unfold stateOf; rw [pid_div (by omega)]
      · unfold pid memOf; rw [pid_mod (by omega)]; omega
    · rintro ⟨p, hp, hsrcp, t, ht, rfl⟩
      rw [← hov] at ht
      cases ht
      have hm := memOf_lt hk0 p
      have hpid := pid_split k.val p
      unfold pid at hpid ⊢
      rw [← hsrcp] at hpid
      refine ⟨by omega, by omega, ?_, ?_⟩
      · have : r.source.val * k.val + (target.val * k.val + memOf k.val p - target.val * k.val) = p := by
          omega
        rw [this]; exact hp
      · rw [div_eq_iff_bounds hk0]; omega

theorem letter_targets_spec {i : Inst} (hs : Static i) (s : adapter.Side) (k : Std.Usize)
    (hk : k.val = mems s i) (set : Std.U64) (letter : Std.U16) :
    ∃ x, adapter.letter_targets (plant s i) k set letter = ok x ∧
      ∀ q, bits x q ↔ ∃ p, bits set p ∧ LetterStep i s letter.val p q := by
  unfold adapter.letter_targets adapter.letter_targets_loop
  obtain ⟨x, hx, hxv⟩ := union_spec (plant s i).rows.val.length
    (fun j q => ∃ h : j < (plant s i).rows.val.length,
      ∃ p, bits set p ∧ RowLetter k.val (plant s i).rows.val[j] letter.val p q)
    (fun (next1, index1) => adapter.letter_targets_loop.body (plant s i) k set letter next1 index1)
    (fun acc j hj => by
      obtain ⟨y, hy, hyv⟩ := letter_step_spec hs s k hk _ (List.getElem_mem hj) set letter
      obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
      refine ⟨y, fun q => ⟨fun h => ⟨hj, (hyv q).mp h⟩, fun ⟨_, h⟩ => (hyv q).mpr h⟩, j1, hj1v, ?_⟩
      simp only [adapter.letter_targets_loop.body]
      rw [if_pos (by scalar_tac), vec_index _ _ hj]
      simp only [bind_tc_ok, hy, lift_ok, hj1])
    (fun acc j hj => by
      simp only [adapter.letter_targets_loop.body]
      rw [if_neg (by scalar_tac)])
    0#u64
  refine ⟨x, hx, fun q => ?_⟩
  rw [hxv q]
  simp only [bits, testBit_zero, Bool.false_eq_true, false_or, letterStep_iff, hk]
  constructor
  · rintro ⟨j, hj, _, p, hp, hrl⟩
    exact ⟨p, hp, _, List.getElem_mem hj, hrl⟩
  · rintro ⟨p, hp, r, hr, hrl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨j, hj, hj, p, hp, hrl⟩

/-! ## Silent steps -/

theorem index_lt2 {m k a n : ℕ} (hm : m < k) (ha : a < n) : m * n + a < k * n := by
  have : (m + 1) * n ≤ k * n := Nat.mul_le_mul_right n hm
  rw [Nat.succ_mul] at this
  omega

theorem getD_eq {α : Type} {l : List α} {j : ℕ} (d : α) (h : j < l.length) :
    l.getD j d = l[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem silent_move_spec {i : Inst} (hs : Static i) (s : adapter.Side) (k : Std.Usize)
    (hk : k.val = mems s i) (r : adapter.Row) (hr : r ∈ (plant s i).rows.val)
    (m : Std.Usize) (hm : m.val < k.val) :
    ∃ x, adapter.silent_move i.alphabet k i.adapter r.kind m = ok x ∧
      ∀ q, bits x q ↔ silentTarget i k.val r.kind m.val = some q := by
  obtain ⟨hsrc, hok⟩ := hs.row_ok hr
  have hpl := hs.envelope s
  rw [← hk] at hpl
  have hbit : ∀ (t n : Std.Usize), t.val < (plant s i).states.val → n.val < k.val →
      ∃ x, adapter.bit t n k = ok x ∧ ∀ q, bits x q ↔ some (pid k.val t.val n.val) = some q := by
    intro t n ht hn
    have h64 : t.val * k.val + n.val < 64 := lt_of_lt_of_le (pid_lt ht hn) hpl
    obtain ⟨x, hx, hxv⟩ := bit_spec t n k h64
    refine ⟨x, hx, fun q => ?_⟩
    rw [bits, hxv, testBit_pow, decide_eq_true_eq, Option.some_inj, pid, eq_comm]
  revert hok
  cases hkind : r.kind with
  | Letter l t =>
    intro _
    refine ⟨0#u64, rfl, fun q => ?_⟩
    simp [bits, silentTarget]
  | Silent t =>
    intro hok
    obtain ⟨x, hx, hxv⟩ := hbit (UScalar.cast .Usize t) m (by rw [cast_usize]; exact hok.1) hm
    rw [cast_usize] at hxv
    exact ⟨x, by simp only [adapter.silent_move, lift_ok, bind_tc_ok, hx], hxv⟩
  | Observe d t =>
    rintro ⟨rfl, hd, ht⟩
    have hkm : k.val = i.adapter.memories.val := hk
    have hidx : m.val * i.alphabet.deliveries.val + d.val < i.adapter.observe.val.length := by
      rw [hs.observe_length, ← hkm]; exact index_lt2 hm hd
    obtain ⟨i0, hi0, hi0v⟩ := spec_imp_exists
      (Usize.mul_spec (x := m) (y := i.alphabet.deliveries) (by scalar_tac))
    obtain ⟨i2, hi2, hi2v⟩ := spec_imp_exists
      (Usize.add_spec (x := i0) (y := UScalar.cast .Usize d) (by rw [cast_usize, hi0v]; scalar_tac))
    rw [cast_usize, hi0v] at hi2v
    have hnext := hs.observe_entries _ (List.getElem_mem (hi2v ▸ hidx))
    obtain ⟨x, hx, hxv⟩ := hbit (UScalar.cast .Usize t)
      (UScalar.cast .Usize i.adapter.observe.val[i2.val]) (by rw [cast_usize]; exact ht.1)
      (by rw [cast_usize, hkm]; exact hnext)
    refine ⟨x, ?_, fun q => ?_⟩
    · simp only [adapter.silent_move, lift_ok, bind_tc_ok, hi0, hi2,
        vec_index _ _ (hi2v ▸ hidx), hx]
    · rw [hxv q]
      simp only [silentTarget, cast_usize, getD_eq _ hidx, hi2v]
  | Choose v z ts =>
    rintro ⟨rfl, hv, hz, hlen, hts⟩
    have hkm : k.val = i.adapter.memories.val := hk
    have h1 : m.val * i.alphabet.views.val + v.val < k.val * i.alphabet.views.val :=
      index_lt2 hm hv
    have hidx : (m.val * i.alphabet.views.val + v.val) * i.alphabet.privates.val + z.val <
        i.adapter.choose.val.length := by
      rw [hs.choose_length, ← hkm, ← Nat.mul_assoc]; exact index_lt2 h1 hz
    have hz0 : 1 ≤ i.alphabet.privates.val := by omega
    have hmv : m.val * i.alphabet.views.val + v.val ≤
        (m.val * i.alphabet.views.val + v.val) * i.alphabet.privates.val :=
      Nat.le_mul_of_pos_right _ hz0
    obtain ⟨i0, hi0, hi0v⟩ := spec_imp_exists
      (Usize.mul_spec (x := m) (y := i.alphabet.views) (by scalar_tac))
    obtain ⟨i2, hi2, hi2v⟩ := spec_imp_exists
      (Usize.add_spec (x := i0) (y := UScalar.cast .Usize v) (by rw [cast_usize, hi0v]; scalar_tac))
    rw [cast_usize, hi0v] at hi2v
    obtain ⟨i3, hi3, hi3v⟩ := spec_imp_exists
      (Usize.mul_spec (x := i2) (y := i.alphabet.privates) (by rw [hi2v]; scalar_tac))
    obtain ⟨i5, hi5, hi5v⟩ := spec_imp_exists
      (Usize.add_spec (x := i3) (y := UScalar.cast .Usize z) (by rw [cast_usize, hi3v, hi2v]; scalar_tac))
    rw [cast_usize, hi3v, hi2v] at hi5v
    have hpick := hs.choose_entries _ (List.getElem_mem (hi5v ▸ hidx))
    set pick := i.adapter.choose.val[i5.val]'(hi5v ▸ hidx) with hpickdef
    have henc : pick.encoding.val < ts.val.length := by rw [hlen]; exact hpick.1
    have ht := hts _ (List.getElem_mem henc)
    obtain ⟨x, hx, hxv⟩ := hbit (UScalar.cast .Usize ts.val[pick.encoding.val])
      (UScalar.cast .Usize pick.next) (by rw [cast_usize]; exact ht.1)
      (by rw [cast_usize, hkm]; exact hpick.2)
    refine ⟨x, ?_, fun q => ?_⟩
    · simp only [adapter.silent_move, lift_ok, bind_tc_ok, hi0, hi2, hi3, hi5,
        vec_index _ _ (hi5v ▸ hidx)]
      rw [← hpickdef, vec_index _ _ (by rw [cast_usize]; exact henc)]
      simp only [cast_usize]
      exact hx
    · have hgd : i.adapter.choose.val.getD
          ((m.val * i.alphabet.views.val + v.val) * i.alphabet.privates.val + z.val) noPick =
          pick := by
        rw [getD_eq _ hidx, hpickdef]; simp only [hi5v]
      rw [hxv q]
      simp only [silentTarget, cast_usize]
      rw [hgd, getD_eq _ henc]
  | Receipt d t =>
    rintro ⟨rfl, hd, ht⟩
    have hkm : k.val = i.adapter.memories.val := hk
    have hidx : m.val * i.alphabet.receipts.val + d.val < i.adapter.receipt.val.length := by
      rw [hs.receipt_length, ← hkm]; exact index_lt2 hm hd
    obtain ⟨i0, hi0, hi0v⟩ := spec_imp_exists
      (Usize.mul_spec (x := m) (y := i.alphabet.receipts) (by scalar_tac))
    obtain ⟨i2, hi2, hi2v⟩ := spec_imp_exists
      (Usize.add_spec (x := i0) (y := UScalar.cast .Usize d) (by rw [cast_usize, hi0v]; scalar_tac))
    rw [cast_usize, hi0v] at hi2v
    have hnext := hs.receipt_entries _ (List.getElem_mem (hi2v ▸ hidx))
    obtain ⟨x, hx, hxv⟩ := hbit (UScalar.cast .Usize t)
      (UScalar.cast .Usize i.adapter.receipt.val[i2.val]) (by rw [cast_usize]; exact ht.1)
      (by rw [cast_usize, hkm]; exact hnext)
    refine ⟨x, ?_, fun q => ?_⟩
    · simp only [adapter.silent_move, lift_ok, bind_tc_ok, hi0, hi2,
        vec_index _ _ (hi2v ▸ hidx), hx]
    · rw [hxv q]
      simp only [silentTarget, cast_usize, getD_eq _ hidx, hi2v]

theorem and_pow_ne_zero (x b : Std.U64) {n : ℕ} (hb : b.val = 2 ^ n) :
    (x &&& b) != 0#u64 ↔ bits x n := by
  rw [bne_iff_ne, ne_eq, u64_zero_iff]
  simp only [bits, testBit_and, hb, testBit_pow, Bool.and_eq_true, decide_eq_true_eq, not_forall,
    not_not]
  exact ⟨fun ⟨p, hp, hpn⟩ => hpn ▸ hp, fun h => ⟨n, h, rfl⟩⟩

theorem silent_from_spec {i : Inst} (hs : Static i) (s : adapter.Side) (k : Std.Usize)
    (hk : k.val = mems s i) (r : adapter.Row) (hr : r ∈ (plant s i).rows.val)
    (set : Std.U64) (m : Std.Usize) (hm : m.val < k.val) :
    ∃ x, adapter.silent_from i.alphabet k i.adapter r set m = ok x ∧
      ∀ q, bits x q ↔
        bits set (pid k.val r.source.val m.val) ∧ silentTarget i k.val r.kind m.val = some q := by
  have hsrc := hs.source_lt hr
  have hpl := hs.envelope s
  rw [← hk] at hpl
  obtain ⟨b, hb, hbv⟩ := bit_spec (UScalar.cast .Usize r.source) m k
    (by rw [cast_usize]; exact lt_of_lt_of_le (pid_lt hsrc hm) hpl)
  rw [cast_usize] at hbv
  unfold adapter.silent_from
  simp only [lift_ok, bind_tc_ok, hb]
  by_cases hin : bits set (pid k.val r.source.val m.val)
  · rw [if_pos ((and_pow_ne_zero set b hbv).mpr hin)]
    obtain ⟨x, hx, hxv⟩ := silent_move_spec hs s k hk r hr m hm
    exact ⟨x, hx, fun q => by rw [hxv q]; exact ⟨fun h => ⟨hin, h⟩, fun h => h.2⟩⟩
  · rw [if_neg (fun h => hin ((and_pow_ne_zero set b hbv).mp h))]
    exact ⟨_, rfl, fun q => ⟨fun h => by simp [bits] at h, fun h => absurd h.1 hin⟩⟩

/-- Row `r` moves `p` to `q` silently. -/
def RowSilent (i : Inst) (k : ℕ) (r : adapter.Row) (p q : ℕ) : Prop :=
  r.source.val = stateOf k p ∧ silentTarget i k r.kind (memOf k p) = some q

theorem silent_row_spec {i : Inst} (hs : Static i) (s : adapter.Side) (k : Std.Usize)
    (hk : k.val = mems s i) (r : adapter.Row) (hr : r ∈ (plant s i).rows.val)
    (set : Std.U64) :
    ∃ x, adapter.silent_row i.alphabet k i.adapter r set = ok x ∧
      ∀ q, bits x q ↔ ∃ p, bits set p ∧ RowSilent i k.val r p q := by
  have hk0 : 0 < k.val := hk ▸ hs.mems_pos s
  have hk64 : k.val ≤ 64 := hk ▸ hs.mems_le s
  unfold adapter.silent_row adapter.silent_row_loop
  obtain ⟨x, hx, hxv⟩ := union_spec k.val
    (fun m q => bits set (pid k.val r.source.val m) ∧ silentTarget i k.val r.kind m = some q)
    (fun (next1, memory1) => adapter.silent_row_loop.body i.alphabet k i.adapter r set next1 memory1)
    (fun acc m hm => by
      obtain ⟨y, hy, hyv⟩ := silent_from_spec hs s k hk r hr set m hm
      obtain ⟨m1, hm1, hm1v⟩ := usize_succ m (by scalar_tac)
      refine ⟨y, hyv, m1, hm1v, ?_⟩
      simp only [adapter.silent_row_loop.body]
      rw [if_pos (by scalar_tac)]
      simp only [bind_tc_ok, hy, lift_ok, hm1])
    (fun acc m hm => by
      simp only [adapter.silent_row_loop.body]
      rw [if_neg (by scalar_tac)])
    0#u64
  refine ⟨x, hx, fun q => ?_⟩
  rw [hxv q]
  simp only [bits, testBit_zero, Bool.false_eq_true, false_or, RowSilent]
  constructor
  · rintro ⟨m, hm, hp, ht⟩
    refine ⟨pid k.val r.source.val m, hp, (stateOf_pid hm).symm, ?_⟩
    rw [memOf_pid hm]; exact ht
  · rintro ⟨p, hp, hsrc, ht⟩
    refine ⟨memOf k.val p, memOf_lt hk0 p, ?_, ht⟩
    rw [hsrc, pid_split]; exact hp

theorem silent_pass_spec {i : Inst} (hs : Static i) (s : adapter.Side) (k : Std.Usize)
    (hk : k.val = mems s i) (set : Std.U64) :
    ∃ x, adapter.silent_pass i.alphabet (plant s i) k i.adapter set = ok x ∧
      ∀ q, bits x q ↔ bits set q ∨ ∃ p, bits set p ∧ SilentStep i s p q := by
  unfold adapter.silent_pass adapter.silent_pass_loop
  obtain ⟨x, hx, hxv⟩ := union_spec (plant s i).rows.val.length
    (fun j q => ∃ h : j < (plant s i).rows.val.length,
      ∃ p, bits set p ∧ RowSilent i k.val (plant s i).rows.val[j] p q)
    (fun (next1, index1) =>
      adapter.silent_pass_loop.body i.alphabet (plant s i) k i.adapter set next1 index1)
    (fun acc j hj => by
      obtain ⟨y, hy, hyv⟩ := silent_row_spec hs s k hk _ (List.getElem_mem hj) set
      obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
      refine ⟨y, fun q => ⟨fun h => ⟨hj, (hyv q).mp h⟩, fun ⟨_, h⟩ => (hyv q).mpr h⟩, j1, hj1v, ?_⟩
      simp only [adapter.silent_pass_loop.body]
      rw [if_pos (by scalar_tac), vec_index _ _ hj]
      simp only [bind_tc_ok, hy, lift_ok, hj1])
    (fun acc j hj => by
      simp only [adapter.silent_pass_loop.body]
      rw [if_neg (by scalar_tac)])
    set
  refine ⟨x, hx, fun q => ?_⟩
  rw [hxv q]
  constructor
  · rintro (h | ⟨j, hj, _, p, hp, hrs⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, _, List.getElem_mem hj, hk ▸ hrs⟩
  · rintro (h | ⟨p, hp, r, hr, hrs⟩)
    · exact Or.inl h
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      exact Or.inr ⟨j, hj, hj, p, hp, hk ▸ hrs⟩

/-- The silent closure of a side: zero or more silent steps. -/
abbrev SilentStar (i : Inst) (s : adapter.Side) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (SilentStep i s)

theorem u64_lt_of_subset {x y : Std.U64} (hsub : ∀ p, bits x p → bits y p) (hne : y ≠ x) :
    x.val < y.val := by
  have hle : x.val ≤ y.val := Nat.le_of_testBit (fun p h => hsub p h)
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact h
  · exact absurd ((UScalar.eq_equiv y x).mpr h.symm) hne

/-- `closure` returns the least superset of `set` closed under silent steps. -/
theorem closure_spec {i : Inst} (hs : Static i) (s : adapter.Side) (k : Std.Usize)
    (hk : k.val = mems s i) (t : adapter.Transducer) (ht : t = i.adapter) (set : Std.U64) :
    ∃ x, adapter.closure i.alphabet (plant s i) k t set = ok x ∧
      ∀ q, bits x q ↔ ∃ p, bits set p ∧ SilentStar i s p q := by
  subst ht
  unfold adapter.closure adapter.closure_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun st : Std.U64 × Bool => 2 * (2 ^ 64 - st.1.val) + if st.2 then 0 else 1)
    (inv := fun st => (∀ q, bits set q → bits st.1 q) ∧
      (∀ q, bits st.1 q → ∃ p, bits set p ∧ SilentStar i s p q) ∧
      (st.2 = true → ∀ p q, bits st.1 p → SilentStep i s p q → bits st.1 q))
  · rintro ⟨cur, stop⟩ ⟨hsub, hsound, hclosed⟩
    simp only at hsub hsound hclosed
    simp only [adapter.closure_loop.body]
    cases stop with
    | true =>
      simp only [↓reduceIte, spec_ok]
      intro q
      refine ⟨hsound q, ?_⟩
      rintro ⟨p, hp, hstar⟩
      induction hstar with
      | refl => exact hsub p hp
      | tail _ hstep ih => exact hclosed rfl _ _ ih hstep
    | false =>
      obtain ⟨nx, hnx, hnxv⟩ := silent_pass_spec hs s k hk cur
      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, hnx]
      by_cases heq : nx = cur
      · rw [if_pos heq, spec_ok]
        dsimp only
        refine ⟨⟨hsub, hsound, fun _ p q hp hpq => ?_⟩, by simp only [↓reduceIte]; omega⟩
        rw [← heq]
        exact (hnxv q).mpr (Or.inr ⟨p, hp, hpq⟩)
      · rw [if_neg heq, spec_ok]
        dsimp only
        have hsub' : ∀ q, bits cur q → bits nx q := fun q h => (hnxv q).mpr (Or.inl h)
        have hlt := u64_lt_of_subset hsub' heq
        have hbound := u64_lt nx
        refine ⟨⟨fun q h => hsub' q (hsub q h), fun q h => ?_, fun h => nomatch h⟩, ?_⟩
        · rcases (hnxv q).mp h with h' | ⟨p, hp, hpq⟩
          · exact hsound q h'
          · obtain ⟨p0, hp0, hstar⟩ := hsound p hp
            exact ⟨p0, hp0, hstar.tail hpq⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · exact ⟨fun q h => h, fun q h => ⟨q, h, Relation.ReflTransGen.refl⟩, fun h => nomatch h⟩

/-! ## Enabled and quiescent states -/

theorem letter_source_spec {i : Inst} (hs : Static i) (s : adapter.Side) (k : Std.Usize)
    (hk : k.val = mems s i) (r : adapter.Row) (hr : r ∈ (plant s i).rows.val)
    (set : Std.U64) (letter : Std.U16) :
    ∃ x, adapter.letter_source r k set letter = ok x ∧
      ∀ p, bits x p ↔ bits set p ∧ r.source.val = stateOf k.val p ∧
        (letterTarget letter.val r.kind).isSome = true := by
  have hk0 : 0 < k.val := hk ▸ hs.mems_pos s
  have hsb : (r.source.val + 1) * k.val ≤ 64 := hk ▸ hs.block_le s (hs.source_lt hr)
  unfold adapter.letter_source
  obtain ⟨o, ho, hov⟩ := letter_target_spec r.kind letter
  simp only [bind_tc_ok, ho]
  cases o with
  | none =>
    refine ⟨_, rfl, fun p => ⟨fun h => by simp [bits] at h, fun ⟨_, _, h⟩ => ?_⟩⟩
    simp [← hov] at h
  | some t =>
    obtain ⟨b, hb, hbv⟩ := block_spec (UScalar.cast .Usize r.source) k hk0
      (by rw [cast_usize]; exact hsb)
    rw [cast_usize] at hbv
    refine ⟨set &&& b, by simp only [lift_ok, bind_tc_ok, hb], fun p => ?_⟩
    rw [bits, testBit_and, hbv, ← hov]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.map_some, Option.isSome_some, and_true,
      stateOf]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩

theorem enables_iff (i : Inst) (s : adapter.Side) (p x : ℕ) :
    Enables i s p x ↔ ∃ r ∈ (plant s i).rows.val, r.source.val = stateOf (mems s i) p ∧
      (letterTarget x r.kind).isSome = true := by
  constructor
  · rintro ⟨q, r, hr, hsrc, t, ht, -⟩
    exact ⟨r, hr, hsrc, by rw [ht]; rfl⟩
  · rintro ⟨r, hr, hsrc, ht⟩
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ht
    exact ⟨_, r, hr, hsrc, t, ht, rfl⟩

theorem letter_sources_spec {i : Inst} (hs : Static i) (s : adapter.Side) (k : Std.Usize)
    (hk : k.val = mems s i) (set : Std.U64) (letter : Std.U16) :
    ∃ x, adapter.letter_sources (plant s i) k set letter = ok x ∧
      ∀ p, bits x p ↔ bits set p ∧ Enables i s p letter.val := by
  unfold adapter.letter_sources adapter.letter_sources_loop
  obtain ⟨x, hx, hxv⟩ := union_spec (plant s i).rows.val.length
    (fun j p => ∃ h : j < (plant s i).rows.val.length,
      bits set p ∧ (plant s i).rows.val[j].source.val = stateOf k.val p ∧
        (letterTarget letter.val (plant s i).rows.val[j].kind).isSome = true)
    (fun (found1, index1) =>
      adapter.letter_sources_loop.body (plant s i) k set letter found1 index1)
    (fun acc j hj => by
      obtain ⟨y, hy, hyv⟩ := letter_source_spec hs s k hk _ (List.getElem_mem hj) set letter
      obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
      refine ⟨y, fun q => ⟨fun h => ⟨hj, (hyv q).mp h⟩, fun ⟨_, h⟩ => (hyv q).mpr h⟩, j1, hj1v, ?_⟩
      simp only [adapter.letter_sources_loop.body]
      rw [if_pos (by scalar_tac), vec_index _ _ hj]
      simp only [bind_tc_ok, hy, lift_ok, hj1])
    (fun acc j hj => by
      simp only [adapter.letter_sources_loop.body]
      rw [if_neg (by scalar_tac)])
    0#u64
  refine ⟨x, hx, fun p => ?_⟩
  rw [hxv p, enables_iff]
  simp only [bits, testBit_zero, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨j, hj, _, hp, hsrc, ht⟩
    exact ⟨hp, _, List.getElem_mem hj, hk ▸ hsrc, ht⟩
  · rintro ⟨hp, r, hr, hsrc, ht⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨j, hj, hj, hp, hk ▸ hsrc, ht⟩

theorem is_letter_eq (kind : adapter.Kind) : adapter.is_letter kind = ok (isLetter kind) := by
  cases kind <;> rfl

theorem shift_one_spec (v : Std.Usize) (hv : v.val < 64) :
    ∃ x : Std.U64, (1#u64 <<< v : Result Std.U64) = ok x ∧ x.val = 2 ^ v.val := by
  obtain ⟨x, hx, hxv, _⟩ := spec_imp_exists (U64.ShiftLeft_spec 1#u64 v hv)
  refine ⟨x, hx, ?_⟩
  rw [hxv, u64_size]
  have h1 : (1#u64 : Std.U64).val = 1 := by simp
  rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hv)

theorem busy_bit_spec (r : adapter.Row) (hr : r.source.val < 64) :
    ∃ x, adapter.busy_bit r = ok x ∧
      ∀ c, bits x c ↔ isLetter r.kind = false ∧ r.source.val = c := by
  unfold adapter.busy_bit
  rw [is_letter_eq]
  simp only [bind_tc_ok]
  cases hl : isLetter r.kind
  · obtain ⟨x, hx, hxv⟩ := shift_one_spec (UScalar.cast .Usize r.source) (by rw [cast_usize]; exact hr)
    rw [cast_usize] at hxv
    refine ⟨x, by simp only [Bool.false_eq_true, ↓reduceIte, lift_ok, bind_tc_ok, hx], fun c => ?_⟩
    rw [bits, hxv, testBit_pow]
    simp only [decide_eq_true_eq, true_and]
    exact eq_comm
  · refine ⟨0#u64, by simp only [↓reduceIte], fun c => ?_⟩
    simp [bits]

/-- `busy` holds the plant states with a non-Letter row, when every source is below 64. -/
theorem busy_plant_spec (pl : adapter.Plant) (hsrc : ∀ r ∈ pl.rows.val, r.source.val < 64) :
    ∃ x, adapter.busy pl = ok x ∧
      ∀ c, bits x c ↔ ∃ r ∈ pl.rows.val, isLetter r.kind = false ∧ r.source.val = c := by
  unfold adapter.busy adapter.busy_loop
  obtain ⟨x, hx, hxv⟩ := union_spec pl.rows.val.length
    (fun j c => ∃ h : j < pl.rows.val.length,
      isLetter pl.rows.val[j].kind = false ∧ pl.rows.val[j].source.val = c)
    (fun (found1, index1) => adapter.busy_loop.body pl found1 index1)
    (fun acc j hj => by
      obtain ⟨y, hy, hyv⟩ := busy_bit_spec _ (hsrc _ (List.getElem_mem hj))
      obtain ⟨j1, hj1, hj1v⟩ := usize_succ j (by scalar_tac)
      refine ⟨y, fun q => ⟨fun h => ⟨hj, (hyv q).mp h⟩, fun ⟨_, h⟩ => (hyv q).mpr h⟩, j1, hj1v, ?_⟩
      simp only [adapter.busy_loop.body]
      rw [if_pos (by scalar_tac), vec_index _ _ hj]
      simp only [bind_tc_ok, hy, lift_ok, hj1])
    (fun acc j hj => by
      simp only [adapter.busy_loop.body]
      rw [if_neg (by scalar_tac)])
    0#u64
  refine ⟨x, hx, fun c => ?_⟩
  rw [hxv c]
  simp only [bits, testBit_zero, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨j, hj, _, h1, h2⟩
    exact ⟨_, List.getElem_mem hj, h1, h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨j, hj, hj, h1, h2⟩

theorem busy_spec {i : Inst} (hs : Static i) (s : adapter.Side) :
    ∃ x, adapter.busy (plant s i) = ok x ∧
      ∀ c, bits x c ↔ ∃ r ∈ (plant s i).rows.val, isLetter r.kind = false ∧ r.source.val = c :=
  busy_plant_spec _ fun _ hr => lt_of_lt_of_le (hs.source_lt hr) (hs.states_le s)

theorem quiescent_iff (i : Inst) (s : adapter.Side) (p : ℕ) :
    Quiescent i s p ↔ ¬ ∃ r ∈ (plant s i).rows.val, isLetter r.kind = false ∧
      r.source.val = stateOf (mems s i) p := by
  simp only [Quiescent, not_exists, not_and]
  constructor
  · intro h r hr hl hsrc
    rw [h r hr hsrc] at hl
    exact Bool.noConfusion hl
  · intro h r hr hsrc
    cases hl : isLetter r.kind
    · exact absurd hsrc (h r hr hl)
    · rfl

/-- `quiet` holds exactly the product ids of quiescent plant states in range. -/
theorem quiet_spec {i : Inst} (hs : Static i) (s : adapter.Side) (k : Std.Usize)
    (hk : k.val = mems s i) :
    ∃ x, adapter.quiet (plant s i) k = ok x ∧
      ∀ p, bits x p ↔ stateOf k.val p < (plant s i).states.val ∧ Quiescent i s p := by
  have hk0 : 0 < k.val := hk ▸ hs.mems_pos s
  obtain ⟨b, hb, hbv⟩ := busy_spec hs s
  unfold adapter.quiet adapter.quiet_loop
  simp only [bind_tc_ok, hb]
  obtain ⟨x, hx, hxv⟩ := union_spec (plant s i).states.val
    (fun c p => ¬ bits b c ∧ stateOf k.val p = c)
    (fun (found1, state1) => adapter.quiet_loop.body (plant s i) k b found1 state1)
    (fun acc c hc => by
      have h64 : c.val < 64 := lt_of_lt_of_le hc (hs.states_le s)
      obtain ⟨c1, hc1, hc1v⟩ := usize_succ c (by scalar_tac)
      obtain ⟨e, he, hev⟩ := shift_one_spec c h64
      by_cases hbusy : bits b c.val
      · refine ⟨0#u64, fun p => ⟨fun h => by simp [bits] at h, fun h => absurd hbusy h.1⟩, c1, hc1v, ?_⟩
        simp only [adapter.quiet_loop.body]
        rw [if_pos (by scalar_tac)]
        have hne : ¬ (b &&& e) = 0#u64 := bne_iff_ne.mp ((and_pow_ne_zero b e hev).mpr hbusy)
        simp only [bind_tc_ok, he, lift_ok, hne, ↓reduceIte, hc1, or_zero]
      · obtain ⟨y, hy, hyv⟩ := block_spec c k hk0 (hk ▸ hs.block_le s hc)
        refine ⟨y, fun p => ?_, c1, hc1v, ?_⟩
        · rw [bits, hyv]; simp only [decide_eq_true_eq, stateOf]; exact ⟨fun h => ⟨hbusy, h⟩, fun h => h.2⟩
        · simp only [adapter.quiet_loop.body]
          rw [if_pos (by scalar_tac)]
          have heq : (b &&& e) = 0#u64 := by
            by_contra h
            exact hbusy ((and_pow_ne_zero b e hev).mp (bne_iff_ne.mpr h))
          simp only [bind_tc_ok, he, lift_ok, heq, ↓reduceIte, hy, hc1])
    (fun acc c hc => by
      simp only [adapter.quiet_loop.body]
      rw [if_neg (by scalar_tac)])
    0#u64
  refine ⟨x, hx, fun p => ?_⟩
  rw [hxv p, quiescent_iff, ← hk]
  simp only [bits, testBit_zero, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨c, hc, hnb, rfl⟩
    exact ⟨hc, fun ⟨r, hr, hl, hsrc⟩ => hnb ((hbv _).mpr ⟨r, hr, hl, hsrc⟩)⟩
  · rintro ⟨hc, hq⟩
    exact ⟨_, hc, fun h => hq ((hbv _).mp h), rfl⟩

/-- The lowest id of a nonempty set. -/
theorem lowest_spec (mask : Std.U64) (h : ∃ p, bits mask p) :
    ∃ x : Std.U16, adapter.lowest mask = ok x ∧ bits mask x.val := by
  unfold adapter.lowest adapter.lowest_loop
  have hl : ∃ r, loop (fun (index1, stop1) => adapter.lowest_loop.body mask index1 stop1)
      (0#usize, false) = ok r ∧ r.val < 64 ∧ bits mask r.val := by
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (measure := fun st : Std.Usize × Bool => 2 * (64 - st.1.val) + if st.2 then 0 else 1)
      (inv := fun st => st.1.val ≤ 64 ∧ (∀ j < st.1.val, ¬ bits mask j) ∧
        (st.2 = true → st.1.val < 64 ∧ bits mask st.1.val))
    · rintro ⟨idx, stop⟩ ⟨hle, hnone, hfound⟩
      simp only at hle hnone hfound
      simp only [adapter.lowest_loop.body]
      by_cases hlt : idx.val < 64
      · rw [if_pos (by rw [UScalar.lt_equiv, max_states_val]; exact hlt)]
        cases stop with
        | true =>
          simp only [↓reduceIte, spec_ok]
          exact hfound rfl
        | false =>
          obtain ⟨e, he, hev⟩ := shift_one_spec idx hlt
          simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, he, lift_ok]
          by_cases hb : bits mask idx.val
          · rw [if_pos ((and_pow_ne_zero mask e hev).mpr hb), spec_ok]
            dsimp only
            exact ⟨⟨hle, hnone, fun _ => ⟨hlt, hb⟩⟩, by simp only [↓reduceIte]; omega⟩
          · rw [if_neg (fun h' => hb ((and_pow_ne_zero mask e hev).mp h'))]
            obtain ⟨i1, hi1, hi1v⟩ := usize_succ idx (by scalar_tac)
            simp only [bind_tc_ok, hi1, spec_ok]
            refine ⟨⟨by omega, fun j hj => ?_, fun h => nomatch h⟩, ?_⟩
            · rcases Nat.lt_or_ge j idx.val with h' | h'
              · exact hnone j h'
              · have : j = idx.val := by omega
                rw [this]; exact hb
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · rw [if_neg (by rw [UScalar.lt_equiv, max_states_val]; exact hlt), spec_ok]
        obtain ⟨p, hp⟩ := h
        exact absurd hp (hnone p (by have := bits_lt hp; omega))
    · exact ⟨by simp, fun j hj => by simp at hj, fun h => nomatch h⟩
  obtain ⟨r, hr, hr64, hrb⟩ := hl
  refine ⟨UScalar.cast .U16 r, by simp only [bind_tc_ok, hr], ?_⟩
  rw [cast_u16 r (by omega)]
  exact hrb

/-! ## Marks -/

/-- The bit of a mark in the mark byte. -/
def markIdx : adapter.Mark → ℕ
  | .Success => 0
  | .Deadlock => 1
  | .BlockedPending => 2

theorem markIdx_inj {m m' : adapter.Mark} (h : markIdx m = markIdx m') : m = m' := by
  cases m <;> cases m' <;> simp_all [markIdx]

theorem testBit_or8 (x y : Std.U8) (j : ℕ) :
    (x ||| y).val.testBit j = (x.val.testBit j || y.val.testBit j) := by
  rw [UScalar.val_or, Nat.testBit_lor]

theorem mark_bit_spec (o : Option adapter.Mark) :
    ∃ y, adapter.mark_bit o = ok y ∧
      ∀ j, y.val.testBit j = true ↔ ∃ m, o = some m ∧ j = markIdx m := by
  rcases o with _ | m
  · exact ⟨0#u8, rfl, fun j => by simp⟩
  · cases m
    · refine ⟨1#u8, rfl, fun j => ?_⟩
      have : (1#u8 : Std.U8).val = 2 ^ 0 := by simp
      rw [this, testBit_pow]; simp [markIdx]
    · refine ⟨2#u8, rfl, fun j => ?_⟩
      have : (2#u8 : Std.U8).val = 2 ^ 1 := by simp
      rw [this, testBit_pow]; simp [markIdx]
    · refine ⟨4#u8, rfl, fun j => ?_⟩
      have : (4#u8 : Std.U8).val = 2 ^ 2 := by simp
      rw [this, testBit_pow]; simp [markIdx]

/-- `marks` holds the mark bit of each marked plant state that `set` meets. -/
theorem marks_spec {i : Inst} (hs : Static i) (s : adapter.Side) (k : Std.Usize)
    (hk : k.val = mems s i) (set : Std.U64) :
    ∃ x : Std.U8, adapter.marks (plant s i) k set = ok x ∧
      ∀ m, x.val.testBit (markIdx m) = true ↔
        ∃ p, bits set p ∧ stateOf k.val p < (plant s i).states.val ∧ markOf i s p = some m := by
  have hk0 : 0 < k.val := hk ▸ hs.mems_pos s
  have hend := hs.endpoints s
  unfold adapter.marks adapter.marks_loop
  obtain ⟨x, hx, hxv⟩ := fold_spec (plant s i).states.val
    (fun (acc : Std.U8) c => ∀ j, acc.val.testBit j = true ↔
      ∃ c' < c, (∃ p, bits set p ∧ stateOf k.val p = c') ∧
        ∃ m, (plant s i).endpoint.val.getD c' none = some m ∧ j = markIdx m)
    (fun (found1, state1) => adapter.marks_loop.body (plant s i) k set found1 state1)
    (fun acc c hc hinv => by
      obtain ⟨c1, hc1, hc1v⟩ := usize_succ c (by scalar_tac)
      obtain ⟨b, hb, hbv⟩ := block_spec c k hk0 (hk ▸ hs.block_le s hc)
      have hmeet : (set &&& b) != 0#u64 ↔ ∃ p, bits set p ∧ stateOf k.val p = c.val := by
        rw [bne_iff_ne, ne_eq, u64_zero_iff]
        simp only [bits, testBit_and, hbv, Bool.and_eq_true, decide_eq_true_eq, not_forall,
          not_not, stateOf]
      have hstep : ∀ acc' : Std.U8, (∀ j, acc'.val.testBit j = true ↔
          ∃ c' < c.val + 1, (∃ p, bits set p ∧ stateOf k.val p = c') ∧
            ∃ m, (plant s i).endpoint.val.getD c' none = some m ∧ j = markIdx m) →
          adapter.marks_loop.body (plant s i) k set acc c = ok (cont (acc', c1)) →
          ∃ acc'' c1', c1'.val = c.val + 1 ∧
            adapter.marks_loop.body (plant s i) k set acc c = ok (cont (acc'', c1')) ∧
            ∀ j, acc''.val.testBit j = true ↔ ∃ c' < c.val + 1,
              (∃ p, bits set p ∧ stateOf k.val p = c') ∧
                ∃ m, (plant s i).endpoint.val.getD c' none = some m ∧ j = markIdx m :=
        fun acc' h hb' => ⟨acc', c1, hc1v, hb', h⟩
      have hext : ∀ j, (∃ c' < c.val + 1, (∃ p, bits set p ∧ stateOf k.val p = c') ∧
            ∃ m, (plant s i).endpoint.val.getD c' none = some m ∧ j = markIdx m) ↔
          (∃ c' < c.val, (∃ p, bits set p ∧ stateOf k.val p = c') ∧
            ∃ m, (plant s i).endpoint.val.getD c' none = some m ∧ j = markIdx m) ∨
          ((∃ p, bits set p ∧ stateOf k.val p = c.val) ∧
            ∃ m, (plant s i).endpoint.val.getD c.val none = some m ∧ j = markIdx m) := by
        intro j
        constructor
        · rintro ⟨c', hc', h⟩
          rcases Nat.lt_or_ge c' c.val with h' | h'
          · exact Or.inl ⟨c', h', h⟩
          · have : c' = c.val := by omega
            subst this; exact Or.inr h
        · rintro (⟨c', hc', h⟩ | h)
          · exact ⟨c', by omega, h⟩
          · exact ⟨c.val, by omega, h⟩
      by_cases hm : ∃ p, bits set p ∧ stateOf k.val p = c.val
      · obtain ⟨y, hy, hyv⟩ := mark_bit_spec ((plant s i).endpoint.val[c.val]'(by omega))
        refine hstep (acc ||| y) (fun j => ?_) ?_
        · rw [testBit_or8, Bool.or_eq_true, hinv j, hyv j, hext j]
          refine or_congr Iff.rfl ⟨fun ⟨m, hm', hj⟩ => ⟨hm, m, by rw [getD_eq _ (by omega)]; exact hm', hj⟩,
            fun ⟨_, m, hm', hj⟩ => ⟨m, by rw [getD_eq _ (by omega)] at hm'; exact hm', hj⟩⟩
        · simp only [adapter.marks_loop.body]
          rw [if_pos (by scalar_tac)]
          simp only [bind_tc_ok, hb, lift_ok, hmeet.mpr hm, ↓reduceIte,
            vec_index _ _ (show c.val < (plant s i).endpoint.val.length by omega), hy, hc1]
      · refine hstep acc (fun j => ?_) ?_
        · rw [hinv j, hext j]
          exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h'.1 hm)⟩
        · simp only [adapter.marks_loop.body]
          rw [if_pos (by scalar_tac)]
          have hz : ¬ ((set &&& b) != 0#u64) = true := fun h => hm (hmeet.mp h)
          simp only [bind_tc_ok, hb, lift_ok, hz, Bool.false_eq_true, ↓reduceIte, hc1])
    (fun acc c hc => by
      simp only [adapter.marks_loop.body]
      rw [if_neg (by scalar_tac)])
    0#u8 0#usize (by simp) (fun j => by simp)
  refine ⟨x, hx, fun m => ?_⟩
  rw [hxv]
  constructor
  · rintro ⟨c', hc', ⟨p, hp, rfl⟩, m', hm', hj⟩
    exact ⟨p, hp, hc', by rw [markIdx_inj hj]; simp only [markOf, ← hk]; exact hm'⟩
  · rintro ⟨p, hp, hc', hm'⟩
    exact ⟨_, hc', ⟨p, hp, rfl⟩, m, by simp only [markOf, ← hk] at hm'; exact hm', rfl⟩

theorem u8_and_ne (x b : Std.U8) {n : ℕ} (hb : b.val = 2 ^ n) :
    (x &&& b) != 0#u8 ↔ x.val.testBit n = true := by
  rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.val_and, hb, Nat.and_two_pow]
  have h0 : (0#u8 : Std.U8).val = 0 := by simp
  rw [h0]
  cases x.val.testBit n <;> simp

theorem xor_false {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem holder_eq (b : Bool) :
    adapter.holder b = ok (if b then .Canonical else .Candidate) := by
  cases b <;> rfl

/-- The side that holds a one-sided bit. -/
def Holds (s : adapter.Side) (c d : Bool) : Prop :=
  (s = .Canonical ∧ c = true ∧ d = false) ∨ (s = .Candidate ∧ c = false ∧ d = true)

theorem mark_mismatch_spec (c d : Std.U8) :
    ∃ r, adapter.mark_mismatch c d = ok r ∧
      (r = none ↔ ∀ m, c.val.testBit (markIdx m) = d.val.testBit (markIdx m)) ∧
      ∀ mm, r = some mm → ∃ m s, mm = .Mark m s ∧
        Holds s (c.val.testBit (markIdx m)) (d.val.testBit (markIdx m)) := by
  have h1 : (1#u8 : Std.U8).val = 2 ^ 0 := by simp
  have h2 : (2#u8 : Std.U8).val = 2 ^ 1 := by simp
  have h4 : (4#u8 : Std.U8).val = 2 ^ 2 := by simp
  have hx : ∀ n, (c ^^^ d).val.testBit n = (c.val.testBit n ^^ d.val.testBit n) := fun n => by
    rw [UScalar.val_xor, Nat.testBit_xor]
  have hold : ∀ (m : adapter.Mark) (b : Bool), (b = (c.val.testBit (markIdx m))) →
      c.val.testBit (markIdx m) ≠ d.val.testBit (markIdx m) →
      Holds (if b then .Canonical else .Candidate) (c.val.testBit (markIdx m))
        (d.val.testBit (markIdx m)) := by
    intro m b hb hne
    subst hb
    cases hc : c.val.testBit (markIdx m) <;> cases hd : d.val.testBit (markIdx m) <;>
      simp_all [Holds]
  unfold adapter.mark_mismatch
  simp only [lift_ok, bind_tc_ok, holder_eq]
  by_cases hs : ((c ^^^ d) &&& 1#u8) != 0#u8
  · rw [if_pos hs]
    rw [u8_and_ne _ _ h1, hx] at hs
    refine ⟨_, rfl, ⟨(fun h => nomatch h), fun h => ?_⟩, fun mm h => ?_⟩
    · have := h .Success; simp only [markIdx] at this; simp [this] at hs
    · cases h
      exact ⟨.Success, _, rfl, hold .Success _ (Bool.eq_iff_iff.mpr (u8_and_ne _ _ h1))
        (by simp only [markIdx]; intro he; simp [he] at hs)⟩
  rw [if_neg hs]
  rw [u8_and_ne _ _ h1, hx, Bool.not_eq_true] at hs
  replace hs := xor_false hs
  by_cases hd : ((c ^^^ d) &&& 2#u8) != 0#u8
  · rw [if_pos hd]
    rw [u8_and_ne _ _ h2, hx] at hd
    refine ⟨_, rfl, ⟨(fun h => nomatch h), fun h => ?_⟩, fun mm h => ?_⟩
    · have := h .Deadlock; simp only [markIdx] at this; simp [this] at hd
    · cases h
      exact ⟨.Deadlock, _, rfl, hold .Deadlock _ (Bool.eq_iff_iff.mpr (u8_and_ne _ _ h2))
        (by simp only [markIdx]; intro he; simp [he] at hd)⟩
  rw [if_neg hd]
  rw [u8_and_ne _ _ h2, hx, Bool.not_eq_true] at hd
  replace hd := xor_false hd
  by_cases hb : ((c ^^^ d) &&& 4#u8) != 0#u8
  · rw [if_pos hb]
    rw [u8_and_ne _ _ h4, hx] at hb
    refine ⟨_, rfl, ⟨(fun h => nomatch h), fun h => ?_⟩, fun mm h => ?_⟩
    · have := h .BlockedPending; simp only [markIdx] at this; simp [this] at hb
    · cases h
      exact ⟨.BlockedPending, _, rfl, hold .BlockedPending _ (Bool.eq_iff_iff.mpr (u8_and_ne _ _ h4))
        (by simp only [markIdx]; intro he; simp [he] at hb)⟩
  rw [if_neg hb]
  rw [u8_and_ne _ _ h4, hx, Bool.not_eq_true] at hb
  replace hb := xor_false hb
  refine ⟨_, rfl, ⟨fun _ m => ?_, fun _ => rfl⟩, fun mm h => nomatch h⟩
  cases m
  · exact hs
  · exact hd
  · exact hb

/-! ## The three checks at one pair -/

/-- All states of `R` agree on input `x`. -/
def AgreeOn (i : Inst) (s : adapter.Side) (R : ℕ → Prop) (x : ℕ) : Prop :=
  ∀ p q, R p → R q → (Enables i s p x ↔ Enables i s q x)

/-- `sp` names input `x`, a state of `R` that enables it, and one that refuses it. -/
def SplitOn (i : Inst) (s : adapter.Side) (R : ℕ → Prop) (x : ℕ) (sp : adapter.Split) :
    Prop :=
  sp.input.val = x ∧ R sp.enabled.val ∧ R sp.refused.val ∧
    Enables i s sp.enabled.val x ∧ ¬ Enables i s sp.refused.val x

theorem u64_ne_iff (x y : Std.U64) : (x != y) = true ↔ x ≠ y := bne_iff_ne

/-- Check 1 on one side: the first input on which the `resting` states disagree. -/
theorem enabling_spec {i : Inst} (hs : Static i) (s : adapter.Side) (k : Std.Usize)
    (hk : k.val = mems s i) (resting : Std.U64) :
    ∃ r, adapter.enabling (plant s i) k i.alphabet.inputs resting = ok r ∧
      (r = none ↔ ∀ x < i.alphabet.inputs.val, AgreeOn i s (bits resting) x) ∧
      ∀ sp, r = some sp → ∃ x < i.alphabet.inputs.val,
        (∀ x' < x, AgreeOn i s (bits resting) x') ∧ ¬ AgreeOn i s (bits resting) x ∧
          SplitOn i s (bits resting) x sp := by
  have hin : i.alphabet.inputs.val ≤ 65536 := le_trans hs.inputs hs.letters
  unfold adapter.enabling adapter.enabling_loop
  obtain ⟨r, hr, hnone, hsome⟩ := scan_spec i.alphabet.inputs.val (AgreeOn i s (bits resting))
    (fun x sp => SplitOn i s (bits resting) x sp)
    (fun (found1, input1, stop1) => adapter.enabling_loop.body (plant s i) k i.alphabet.inputs
      resting found1 input1 stop1)
    (fun found x hx => by
      have hcast : (UScalar.cast .U16 x).val = x.val := cast_u16 x (by omega)
      obtain ⟨e, he, hev⟩ := letter_sources_spec hs s k hk resting (UScalar.cast .U16 x)
      rw [hcast] at hev
      obtain ⟨x1, hx1, hx1v⟩ := usize_succ x (by scalar_tac)
      have hbody : adapter.enabling_loop.body (plant s i) k i.alphabet.inputs resting found x false =
          if e != 0#u64 then
            if e != resting then do
              let i2 ← adapter.lowest e
              let i4 ← adapter.lowest (resting ^^^ e)
              ok (cont (some { input := UScalar.cast .U16 x, enabled := i2, refused := i4 }, x, true))
            else ok (cont (found, x1, false))
          else ok (cont (found, x1, false)) := by
        simp only [adapter.enabling_loop.body]
        rw [if_pos (by scalar_tac)]
        simp only [Bool.false_eq_true, ↓reduceIte, lift_ok, bind_tc_ok, he, hx1]
      by_cases hz : e = 0#u64
      · left
        refine ⟨fun p q hp hq => ?_, x1, hx1v, ?_⟩
        · rw [u64_zero_iff] at hz
          exact ⟨fun h => absurd ((hev p).mpr ⟨hp, h⟩) (hz p),
            fun h => absurd ((hev q).mpr ⟨hq, h⟩) (hz q)⟩
        · refine hbody.trans ?_
          rw [if_neg (by rw [u64_ne_iff, not_not]; exact hz)]
      by_cases hall : e = resting
      · left
        refine ⟨fun p q hp hq => ?_, x1, hx1v, ?_⟩
        · rw [hall] at hev
          exact ⟨fun _ => ((hev q).mp hq).2, fun _ => ((hev p).mp hp).2⟩
        · refine hbody.trans ?_
          rw [if_pos ((u64_ne_iff _ _).mpr hz), if_neg (by rw [u64_ne_iff, not_not]; exact hall)]
      · right
        have hne : ∃ p, bits e p := by
          by_contra h; simp only [not_exists] at h; exact hz ((u64_zero_iff e).mpr h)
        have hsub : ∀ p, bits e p → bits resting p := fun p h => ((hev p).mp h).1
        have hne2 : ∃ p, bits (resting ^^^ e) p := by
          by_contra h
          simp only [not_exists] at h
          apply hall
          rw [u64_eq_iff]
          intro p
          have := h p
          simp only [bits, testBit_xor] at this
          cases h1 : e.val.testBit p <;> cases h2 : resting.val.testBit p <;> simp_all
        have hxor : ∀ p, bits (resting ^^^ e) p ↔ bits resting p ∧ ¬ Enables i s p x.val := by
          intro p
          simp only [bits, testBit_xor]
          have := hev p
          simp only [bits] at this
          cases h1 : e.val.testBit p <;> cases h2 : resting.val.testBit p <;> simp_all
        obtain ⟨en, hen, henv⟩ := lowest_spec e hne
        obtain ⟨rf, hrf, hrfv⟩ := lowest_spec (resting ^^^ e) hne2
        have hen' := (hev _).mp henv
        have hrf' := (hxor _).mp hrfv
        refine ⟨fun hagree => hrf'.2 ((hagree _ _ hen'.1 hrf'.1).mp hen'.2),
          { input := UScalar.cast .U16 x, enabled := en, refused := rf },
          ⟨hcast, hen'.1, hrf'.1, hen'.2, hrf'.2⟩, ?_⟩
        refine hbody.trans ?_
        rw [if_pos ((u64_ne_iff _ _).mpr hz), if_pos ((u64_ne_iff _ _).mpr hall)]
        simp only [bind_tc_ok, hen, hrf])
    (fun found x hx => by
      simp only [adapter.enabling_loop.body]
      rw [if_pos (by scalar_tac)]
      rfl)
    (fun found x stop hx => by
      simp only [adapter.enabling_loop.body]
      rw [if_neg (by scalar_tac)])
  exact ⟨r, hr, hnone, fun sp h => hsome sp h⟩

/-- The set `R` enables letter `a` on side `s`. -/
def Hits (i : Inst) (s : adapter.Side) (R : ℕ → Prop) (a : ℕ) : Prop :=
  ∃ p q, R p ∧ LetterStep i s a p q

/-- The set `R` holds a terminal state marked `m`. -/
def MarkIn (i : Inst) (s : adapter.Side) (R : ℕ → Prop) (m : adapter.Mark) : Prop :=
  ∃ p, R p ∧ markOf i s p = some m

/-- The set of side `s` in a pair of sets. -/
def sideSet (s : adapter.Side) (S T : ℕ → Prop) : ℕ → Prop :=
  match s with
  | .Canonical => S
  | .Candidate => T

/-- Check 1 on side `s`: the quiescent states of `R` agree on every input. -/
def Agree (i : Inst) (s : adapter.Side) (R : ℕ → Prop) : Prop :=
  ∀ x < i.alphabet.inputs.val, ∀ p q, R p → R q → Quiescent i s p → Quiescent i s q →
    (Enables i s p x ↔ Enables i s q x)

/-- Check 2: each letter is enabled on both sides or on neither. -/
def LettersAgree (i : Inst) (S T : ℕ → Prop) : Prop :=
  ∀ l < i.alphabet.letters.val, (Hits i .Canonical S l ↔ Hits i .Candidate T l)

/-- Check 3: the terminal marks of the two sets are equal. -/
def MarksAgree (i : Inst) (S T : ℕ → Prop) : Prop :=
  ∀ m, MarkIn i .Canonical S m ↔ MarkIn i .Candidate T m

/-- The pair `(S, T)` passes the three checks. -/
def Passes (i : Inst) (S T : ℕ → Prop) : Prop :=
  Agree i .Canonical S ∧ Agree i .Candidate T ∧ LettersAgree i S T ∧ MarksAgree i S T

/-- A receptiveness split among the quiescent states of `R`. -/
def SplitAt (i : Inst) (s : adapter.Side) (R : ℕ → Prop) (sp : adapter.Split) : Prop :=
  sp.input.val < i.alphabet.inputs.val ∧ R sp.enabled.val ∧ R sp.refused.val ∧
    Quiescent i s sp.enabled.val ∧ Quiescent i s sp.refused.val ∧
    Enables i s sp.enabled.val sp.input.val ∧ ¬ Enables i s sp.refused.val sp.input.val

/-- What a failure of `check_pair` states, with every earlier check passed. -/
def Fails (i : Inst) (S T : ℕ → Prop) : adapter.Failure → Prop
  | .Enabling .Canonical sp => SplitAt i .Canonical S sp
  | .Enabling .Candidate sp => Agree i .Canonical S ∧ SplitAt i .Candidate T sp
  | .Mismatch (.Letter l s) =>
    Agree i .Canonical S ∧ Agree i .Candidate T ∧ l.val < i.alphabet.letters.val ∧
      (∀ l' < l.val, (Hits i .Canonical S l' ↔ Hits i .Candidate T l')) ∧
      Hits i s (sideSet s S T) l.val ∧ ¬ Hits i (other s) (sideSet (other s) S T) l.val
  | .Mismatch (.Mark m s) =>
    Agree i .Canonical S ∧ Agree i .Candidate T ∧ LettersAgree i S T ∧
      MarkIn i s (sideSet s S T) m ∧ ¬ MarkIn i (other s) (sideSet (other s) S T) m

theorem hits_iff_ne {i : Inst} {s : adapter.Side} {S : Std.U64} {a : ℕ} {x : Std.U64}
    (hx : ∀ q, bits x q ↔ ∃ p, bits S p ∧ LetterStep i s a p q) :
    (x != 0#u64) = true ↔ Hits i s (bits S) a := by
  rw [u64_ne_iff, ne_eq, u64_zero_iff]
  simp only [not_forall, not_not, Hits]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨p, hp, hpq⟩ := (hx q).mp hq
    exact ⟨p, q, hp, hpq⟩
  · rintro ⟨p, q, hp, hpq⟩
    exact ⟨q, (hx q).mpr ⟨p, hp, hpq⟩⟩

/-- Check 2: the first letter enabled on one side only. -/
theorem letter_mismatch_spec {i : Inst} (hs : Static i) (pair : adapter.Pair) :
    ∃ r, adapter.letter_mismatch i pair = ok r ∧
      (r = none ↔ LettersAgree i (bits pair.canonical) (bits pair.candidate)) ∧
      ∀ mm, r = some mm → ∃ l s, mm = .Letter l s ∧ l.val < i.alphabet.letters.val ∧
        (∀ l' < l.val, (Hits i .Canonical (bits pair.canonical) l' ↔
          Hits i .Candidate (bits pair.candidate) l')) ∧
        Hits i s (sideSet s (bits pair.canonical) (bits pair.candidate)) l.val ∧
        ¬ Hits i (other s) (sideSet (other s) (bits pair.canonical) (bits pair.candidate)) l.val := by
  unfold adapter.letter_mismatch adapter.letter_mismatch_loop
  obtain ⟨r, hr, hnone, hsome⟩ := scan_spec i.alphabet.letters.val
    (fun l => Hits i .Canonical (bits pair.canonical) l ↔ Hits i .Candidate (bits pair.candidate) l)
    (fun l mm => ∃ l' s, mm = .Letter l' s ∧ l'.val = l ∧
      Hits i s (sideSet s (bits pair.canonical) (bits pair.candidate)) l ∧
      ¬ Hits i (other s) (sideSet (other s) (bits pair.canonical) (bits pair.candidate)) l)
    (fun (found1, letter1, stop1) => adapter.letter_mismatch_loop.body i i.alphabet i.canonical
      i.candidate pair found1 letter1 stop1)
    (fun found l hl => by
      have hcast : (UScalar.cast .U16 l).val = l.val := cast_u16 l (by have := hs.letters; omega)
      obtain ⟨y, hy, hyv⟩ := letter_targets_spec hs .Canonical 1#usize (by simp [mems])
        pair.canonical (UScalar.cast .U16 l)
      obtain ⟨z, hz, hzv⟩ := letter_targets_spec hs .Candidate i.adapter.memories rfl
        pair.candidate (UScalar.cast .U16 l)
      rw [hcast] at hyv hzv
      have hy' := hits_iff_ne hyv
      have hz' := hits_iff_ne hzv
      obtain ⟨l1, hl1, hl1v⟩ := usize_succ l (by scalar_tac)
      have hbody : adapter.letter_mismatch_loop.body i i.alphabet i.canonical i.candidate pair
          found l false =
          if (y != 0#u64) != (z != 0#u64) then
            ok (cont (some (adapter.Mismatch.Letter (UScalar.cast .U16 l)
              (if (y != 0#u64) then .Canonical else .Candidate)), l, true))
          else ok (cont (found, l1, false)) := by
        simp only [adapter.letter_mismatch_loop.body]
        rw [if_pos (by scalar_tac)]
        simp only [Bool.false_eq_true, ↓reduceIte, lift_ok, bind_tc_ok]
        rw [show adapter.letter_targets i.canonical 1#usize pair.canonical (UScalar.cast .U16 l) =
          ok y from hy, show adapter.letter_targets i.candidate i.adapter.memories pair.candidate
          (UScalar.cast .U16 l) = ok z from hz]
        simp only [bind_tc_ok, holder_eq, hl1]
      by_cases hd : ((y != 0#u64) != (z != 0#u64)) = true
      · right
        rw [bne_iff_ne, ne_eq] at hd
        refine ⟨fun h => hd (by
            cases h1 : (y != 0#u64) <;> cases h2 : (z != 0#u64) <;> simp_all), _,
          ⟨_, _, rfl, hcast, ?_⟩, hbody.trans (by rw [if_pos (bne_iff_ne.mpr hd)])⟩
        cases h1 : (y != 0#u64) <;> cases h2 : (z != 0#u64) <;>
          simp_all [sideSet, other]
      · left
        refine ⟨?_, l1, hl1v, hbody.trans (by rw [if_neg hd])⟩
        rw [Bool.not_eq_true, bne_eq_false_iff_eq] at hd
        rw [← hy', ← hz', hd])
    (fun found l hl => by
      simp only [adapter.letter_mismatch_loop.body]
      rw [if_pos (by scalar_tac)]
      rfl)
    (fun found l stop hl => by
      simp only [adapter.letter_mismatch_loop.body]
      rw [if_neg (by scalar_tac)])
  refine ⟨r, hr, hnone, fun mm h => ?_⟩
  obtain ⟨j, hj, hprev, _, l', s, rfl, hl', hhit, hmiss⟩ := hsome mm h
  exact ⟨l', s, rfl, hl' ▸ hj, hl' ▸ hprev, hl' ▸ hhit, hl' ▸ hmiss⟩

/-- Every state of `R` lies in the plant of side `s`. -/
def InRange (i : Inst) (s : adapter.Side) (R : ℕ → Prop) : Prop :=
  ∀ p, R p → stateOf (mems s i) p < (plant s i).states.val

/-- The quiescent product ids of side `s`, as `quiet` computes them. -/
def QuietSet (i : Inst) (s : adapter.Side) (x : Std.U64) : Prop :=
  ∀ p, bits x p ↔ stateOf (mems s i) p < (plant s i).states.val ∧ Quiescent i s p

theorem agree_iff {i : Inst} {s : adapter.Side} {S q : Std.U64} (hq : QuietSet i s q)
    (hr : InRange i s (bits S)) :
    (∀ x < i.alphabet.inputs.val, AgreeOn i s (bits (S &&& q)) x) ↔ Agree i s (bits S) := by
  have hrest : ∀ p, bits (S &&& q) p ↔ bits S p ∧ Quiescent i s p := by
    intro p
    simp only [bits, testBit_and, Bool.and_eq_true]
    rw [← bits, ← bits, hq p]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hr p h1, h2⟩⟩
  simp only [AgreeOn, Agree, hrest]
  exact ⟨fun h x hx p q hp hq' hpq hqq => h x hx p q ⟨hp, hpq⟩ ⟨hq', hqq⟩,
    fun h x hx p q hp hq' => h x hx p q hp.1 hq'.1 hp.2 hq'.2⟩

theorem split_of {i : Inst} {s : adapter.Side} {S q : Std.U64} (hq : QuietSet i s q) {x : ℕ} (hx : x < i.alphabet.inputs.val) {sp : adapter.Split}
    (h : SplitOn i s (bits (S &&& q)) x sp) : SplitAt i s (bits S) sp := by
  have hrest : ∀ p, bits (S &&& q) p → bits S p ∧ Quiescent i s p := by
    intro p hp
    simp only [bits, testBit_and, Bool.and_eq_true] at hp
    exact ⟨hp.1, ((hq p).mp hp.2).2⟩
  obtain ⟨hin, he, hrf, hen, hnot⟩ := h
  subst hin
  exact ⟨hx, (hrest _ he).1, (hrest _ hrf).1, (hrest _ he).2, (hrest _ hrf).2, hen, hnot⟩

theorem markIn_iff {i : Inst} {s : adapter.Side} {S : Std.U64} (hr : InRange i s (bits S))
    (m : adapter.Mark) :
    (∃ p, bits S p ∧ stateOf (mems s i) p < (plant s i).states.val ∧ markOf i s p = some m) ↔
      MarkIn i s (bits S) m :=
  ⟨fun ⟨p, hp, _, hm⟩ => ⟨p, hp, hm⟩, fun ⟨p, hp, hm⟩ => ⟨p, hp, hr p hp, hm⟩⟩

/-- Checks 1 to 3 at one pair: `none` exactly when the pair passes, and a failure names
the first check that fails. -/
theorem check_pair_spec {i : Inst} (hs : Static i) (qc qd : Std.U64)
    (hqc : QuietSet i .Canonical qc) (hqd : QuietSet i .Candidate qd) (pair : adapter.Pair)
    (hrc : InRange i .Canonical (bits pair.canonical))
    (hrd : InRange i .Candidate (bits pair.candidate)) :
    ∃ r, adapter.check_pair i qc qd pair = ok r ∧
      (r = none ↔ Passes i (bits pair.canonical) (bits pair.candidate)) ∧
      ∀ f, r = some f → Fails i (bits pair.canonical) (bits pair.candidate) f := by
  unfold adapter.check_pair
  simp only [lift_ok, bind_tc_ok]
  obtain ⟨o, ho, honone, hosome⟩ := enabling_spec hs .Canonical 1#usize (by simp [mems])
    (pair.canonical &&& qc)
  rw [show adapter.enabling i.canonical 1#usize i.alphabet.inputs (pair.canonical &&& qc) =
    ok o from ho]
  simp only [bind_tc_ok]
  rw [agree_iff hqc hrc] at honone
  cases o with
  | some sp =>
    refine ⟨_, rfl, ⟨(fun h => nomatch h), fun h => absurd h.1 (fun h' => ?_)⟩, fun f hf => ?_⟩
    · obtain ⟨x, hx, _, hnot, _⟩ := hosome sp rfl
      exact hnot (fun p q hp hq => by
        have := (agree_iff hqc hrc).mpr h' x hx
        exact this p q hp hq)
    · cases hf
      obtain ⟨x, hx, _, _, hsp⟩ := hosome sp rfl
      exact split_of hqc hx hsp
  | none =>
    have hagc := honone.mp rfl
    obtain ⟨o1, ho1, ho1none, ho1some⟩ := enabling_spec hs .Candidate i.adapter.memories rfl
      (pair.candidate &&& qd)
    rw [show adapter.enabling i.candidate i.adapter.memories i.alphabet.inputs
      (pair.candidate &&& qd) = ok o1 from ho1]
    simp only [bind_tc_ok]
    rw [agree_iff hqd hrd] at ho1none
    cases o1 with
    | some sp =>
      refine ⟨_, rfl, ⟨(fun h => nomatch h), fun h => ?_⟩, fun f hf => ?_⟩
      · obtain ⟨x, hx, _, hnot, _⟩ := ho1some sp rfl
        exact absurd ((agree_iff hqd hrd).mpr h.2.1 x hx) hnot
      · cases hf
        obtain ⟨x, hx, _, _, hsp⟩ := ho1some sp rfl
        exact ⟨hagc, split_of hqd hx hsp⟩
    | none =>
      have hagd := ho1none.mp rfl
      obtain ⟨o2, ho2, ho2none, ho2some⟩ := letter_mismatch_spec hs pair
      rw [ho2]
      simp only [bind_tc_ok]
      cases o2 with
      | some mm =>
        obtain ⟨l, s, rfl, hl, hprev, hhit, hmiss⟩ := ho2some _ rfl
        refine ⟨_, rfl, ⟨(fun h => nomatch h), fun h => ?_⟩, fun f hf => ?_⟩
        · exact absurd (ho2none.mpr h.2.2.1) (fun h' => nomatch h')
        · cases hf
          exact ⟨hagc, hagd, hl, hprev, hhit, hmiss⟩
      | none =>
        have hlet := ho2none.mp rfl
        obtain ⟨c, hc, hcv⟩ := marks_spec hs .Canonical 1#usize (by simp [mems]) pair.canonical
        obtain ⟨d, hd, hdv⟩ := marks_spec hs .Candidate i.adapter.memories rfl pair.candidate
        rw [show adapter.marks i.canonical 1#usize pair.canonical = ok c from hc,
          show adapter.marks i.candidate i.adapter.memories pair.candidate = ok d from hd]
        simp only [bind_tc_ok]
        have hcv' : ∀ m, c.val.testBit (markIdx m) = true ↔
            MarkIn i .Canonical (bits pair.canonical) m := fun m => by
          rw [← markIn_iff hrc m]; simpa [mems] using hcv m
        have hdv' : ∀ m, d.val.testBit (markIdx m) = true ↔
            MarkIn i .Candidate (bits pair.candidate) m := fun m => by
          rw [← markIn_iff hrd m]; exact hdv m
        obtain ⟨o3, ho3, ho3none, ho3some⟩ := mark_mismatch_spec c d
        rw [ho3]
        simp only [bind_tc_ok]
        have hmarks : (∀ m, c.val.testBit (markIdx m) = d.val.testBit (markIdx m)) ↔
            MarksAgree i (bits pair.canonical) (bits pair.candidate) := by
          constructor
          · intro h m; rw [← hcv', ← hdv', h m]
          · intro h m; rw [Bool.eq_iff_iff, hcv', hdv']; exact h m
        cases o3 with
        | some mm =>
          obtain ⟨m, s, rfl, hold⟩ := ho3some _ rfl
          refine ⟨_, rfl, ⟨(fun h => nomatch h), fun h => ?_⟩, fun f hf => ?_⟩
          · exact absurd (ho3none.mpr (hmarks.mpr h.2.2.2)) (fun h' => nomatch h')
          · cases hf
            refine ⟨hagc, hagd, hlet, ?_⟩
            rcases hold with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
            · simp only [other, sideSet]
              exact ⟨(hcv' m).mp h1, fun h => by rw [← hdv' m, h2] at h; exact Bool.false_ne_true h⟩
            · simp only [other, sideSet]
              exact ⟨(hdv' m).mp h2, fun h => by rw [← hcv' m, h1] at h; exact Bool.false_ne_true h⟩
        | none =>
          exact ⟨_, rfl, ⟨fun _ => ⟨hagc, hagd, hlet, hmarks.mp (ho3none.mp rfl)⟩,
            fun _ => rfl⟩, fun f hf => nomatch hf⟩

/-! ## Visited pairs and witness words -/

theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] :=
  spec_imp_exists (alloc.vec.Vec.push_spec v x h)

/-- `known` finds a visited pair with the given sets. -/
theorem known_spec (pairs : alloc.vec.Vec adapter.Pair) (c d : Std.U64) :
    ∃ b, adapter.known pairs c d = ok b ∧
      (b = true ↔ ∃ j, ∃ h : j < pairs.val.length,
        pairs.val[j].canonical = c ∧ pairs.val[j].candidate = d) := by
  unfold adapter.known adapter.known_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun st : Bool × Std.Usize =>
      2 * (pairs.val.length - st.2.val) + if st.1 then 0 else 1)
    (inv := fun st => st.2.val ≤ pairs.val.length ∧
      (st.1 = false → ∀ j, ∀ h : j < pairs.val.length, j < st.2.val →
        ¬ (pairs.val[j].canonical = c ∧ pairs.val[j].candidate = d)) ∧
      (st.1 = true → ∃ h : st.2.val < pairs.val.length,
        pairs.val[st.2.val].canonical = c ∧ pairs.val[st.2.val].candidate = d))
  · rintro ⟨found, idx⟩ ⟨hle, hnone, hsome⟩
    simp only at hle hnone hsome
    simp only [adapter.known_loop.body]
    by_cases hlt : idx.val < pairs.val.length
    · rw [if_pos (by scalar_tac)]
      cases found with
      | true =>
        simp only [↓reduceIte, spec_ok]
        obtain ⟨h, h1, h2⟩ := hsome rfl
        refine ⟨fun _ => ⟨_, h, h1, h2⟩, fun _ => ?_⟩
        simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, vec_index _ _ hlt, bind_tc_ok]
        obtain ⟨i1, hi1, hi1v⟩ := usize_succ idx (by scalar_tac)
        have hnext : ¬ (pairs.val[idx.val].canonical = c ∧ pairs.val[idx.val].candidate = d) →
            (idx.val + 1 ≤ pairs.val.length ∧ ∀ j, ∀ h : j < pairs.val.length, j < idx.val + 1 →
              ¬ (pairs.val[j].canonical = c ∧ pairs.val[j].candidate = d)) := by
          intro hn
          refine ⟨by omega, fun j h hj => ?_⟩
          rcases Nat.lt_or_ge j idx.val with h' | h'
          · exact hnone rfl j h h'
          · have : j = idx.val := by omega
            subst this; exact hn
        by_cases hc : pairs.val[idx.val].canonical = c
        · rw [if_pos hc]
          by_cases hd : pairs.val[idx.val].candidate = d
          · rw [if_pos hd, spec_ok]
            dsimp only
            exact ⟨⟨hle, (fun h => nomatch h), fun _ => ⟨hlt, hc, hd⟩⟩, by simp only [↓reduceIte]; omega⟩
          · rw [if_neg hd]
            simp only [hi1, bind_tc_ok, spec_ok]
            obtain ⟨h1, h2⟩ := hnext (fun h => hd h.2)
            exact ⟨⟨by omega, fun _ => by rw [hi1v]; exact h2, fun h => nomatch h⟩,
              by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
        · rw [if_neg hc]
          simp only [hi1, bind_tc_ok, spec_ok]
          obtain ⟨h1, h2⟩ := hnext (fun h => hc h.1)
          exact ⟨⟨by omega, fun _ => by rw [hi1v]; exact h2, fun h => nomatch h⟩,
            by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
    · rw [if_neg (by scalar_tac), spec_ok]
      cases found with
      | true => exact absurd (hsome rfl).1 hlt
      | false =>
        refine ⟨(fun h => nomatch h), fun ⟨j, h, hj⟩ => absurd hj (hnone rfl j h (by omega))⟩
  · exact ⟨by simp, fun _ j _ hj => by simp at hj, fun h => nomatch h⟩

/-- Every parent pointer names a lower index. -/
def Parents (pairs : List adapter.Pair) : Prop :=
  ∀ j, ∀ h : j < pairs.length, ∀ st, pairs[j].step = some st → st.parent.val < j

/-- The letters along the parent chain of entry `j`, first letter first. -/
def wordAt (pairs : List adapter.Pair) (j : ℕ) : List ℕ :=
  match pairs[j]? with
  | some e =>
    match e.step with
    | some st => if st.parent.val < j then wordAt pairs st.parent.val ++ [st.letter.val] else []
    | none => []
  | none => []
termination_by j

theorem wordAt_none {pairs : List adapter.Pair} {j : ℕ} (h : j < pairs.length)
    (hs : pairs[j].step = none) : wordAt pairs j = [] := by
  rw [wordAt, List.getElem?_eq_getElem h]
  simp only [hs]

theorem wordAt_some {pairs : List adapter.Pair} {j : ℕ} (h : j < pairs.length)
    {st : adapter.Step} (hs : pairs[j].step = some st) (hp : st.parent.val < j) :
    wordAt pairs j = wordAt pairs st.parent.val ++ [st.letter.val] := by
  rw [wordAt, List.getElem?_eq_getElem h]
  simp only [hs, if_pos hp]

/-- `trail` reads the parent chain of entry `j`, last letter first. -/
theorem trail_spec (pairs : alloc.vec.Vec adapter.Pair) (hp : Parents pairs.val)
    (j : Std.Usize) (hj : j.val < pairs.val.length) :
    ∃ v, adapter.trail pairs j = ok v ∧ v.val.map (·.val) = (wordAt pairs.val j.val).reverse := by
  unfold adapter.trail adapter.trail_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec Std.U16 × Std.Usize × Bool =>
      2 * st.2.1.val + if st.2.2 then 0 else 1)
    (inv := fun st => st.2.1.val < pairs.val.length ∧ st.1.val.length + st.2.1.val ≤ j.val ∧
      st.1.val.map (·.val) ++ (if st.2.2 then [] else (wordAt pairs.val st.2.1.val).reverse) =
        (wordAt pairs.val j.val).reverse)
  · rintro ⟨letters, cur, stop⟩ ⟨hlt, hlen, hword⟩
    simp only at hlt hlen hword
    simp only [adapter.trail_loop.body]
    cases stop with
    | true =>
      simp only [↓reduceIte, spec_ok]
      simpa using hword
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, vec_index _ _ hlt, bind_tc_ok]
      cases hst : pairs.val[cur.val].step with
      | none =>
        simp only [spec_ok]
        refine ⟨⟨hlt, hlen, ?_⟩, by simp only [↓reduceIte]; omega⟩
        simp only [↓reduceIte, List.append_nil]
        rw [← hword, wordAt_none hlt hst]
        simp
      | some st =>
        have hpar := hp cur.val hlt st hst
        obtain ⟨l1, hl1, hl1v⟩ := push_ok letters st.letter (by
          have := pairs.property; scalar_tac)
        simp only [hl1, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, by rw [hl1v, List.length_append]; simp; omega, ?_⟩,
          by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hword ⊢
        rw [← hword, hl1v, wordAt_some hlt hst hpar]
        simp
  · exact ⟨hj, by simp, by simp⟩

/-- `reversed` reverses a word. -/
theorem reversed_spec (letters : alloc.vec.Vec Std.U16) :
    ∃ w, adapter.reversed letters = ok w ∧ w.val = letters.val.reverse := by
  unfold adapter.reversed adapter.reversed_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun st : alloc.vec.Vec Std.U16 × Std.Usize => st.2.val)
    (inv := fun st => st.2.val ≤ letters.val.length ∧
      st.1.val = (letters.val.drop st.2.val).reverse)
  · rintro ⟨word, idx⟩ ⟨hle, hw⟩
    simp only at hle hw
    simp only [adapter.reversed_loop.body]
    by_cases hpos : idx.val > 0
    · rw [if_pos (by scalar_tac)]
      obtain ⟨i1, hi1, hi1v, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := idx) (y := 1#usize) (by simp; omega))
      have hi1v' : i1.val = idx.val - 1 := by simpa using hi1v
      have hlt : i1.val < letters.val.length := by omega
      obtain ⟨w1, hw1, hw1v⟩ := push_ok word letters.val[i1.val] (by
        have := letters.property
        rw [hw, List.length_reverse, List.length_drop]; scalar_tac)
      simp only [hi1, vec_index _ _ hlt, hw1, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hw1v, hw, List.drop_eq_getElem_cons hlt]
      have : i1.val + 1 = idx.val := by omega
      rw [this]
      simp
    · rw [if_neg (by scalar_tac), spec_ok]
      have : idx.val = 0 := by omega
      show word.val = letters.val.reverse
      rw [hw, this, List.drop_zero]
  · exact ⟨by simp, by simp⟩

theorem failed_eq (anchor : Std.Usize) (word : alloc.vec.Vec Std.U16) (f : adapter.Failure) :
    adapter.failed anchor word f = ok (match f with
      | .Enabling side split => .Invalid (.Enabling anchor side word split.input
          split.enabled split.refused)
      | .Mismatch mm => .NonExact anchor word mm) := by
  cases f <;> rfl

end Minerva.Verification.Adapter

/-- info: 'Minerva.Verification.Adapter.fold_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.fold_spec

/-- info: 'Minerva.Verification.Adapter.scan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.scan_spec

/-- info: 'Minerva.Verification.Adapter.bits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.bits

/-- info: 'Minerva.Verification.Adapter.vec_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.vec_index

/-- info: 'Minerva.Verification.Adapter.usize_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.usize_succ

/-- info: 'Minerva.Verification.Adapter.cast_usize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.cast_usize

/-- info: 'Minerva.Verification.Adapter.cast_u16' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.cast_u16

/-- info: 'Minerva.Verification.Adapter.le_usize_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.le_usize_max

/-- info: 'Minerva.Verification.Adapter.lift_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.lift_ok

/-- info: 'Minerva.Verification.Adapter.u64_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.u64_lt

/-- info: 'Minerva.Verification.Adapter.u64_size' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.u64_size

/-- info: 'Minerva.Verification.Adapter.u64_max_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.u64_max_val

/-- info: 'Minerva.Verification.Adapter.max_states_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.max_states_val

/-- info: 'Minerva.Verification.Adapter.max_letters_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.max_letters_val

/-- info: 'Minerva.Verification.Adapter.testBit_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.testBit_ge

/-- info: 'Minerva.Verification.Adapter.bits_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.bits_lt

/-- info: 'Minerva.Verification.Adapter.u64_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.u64_eq_iff

/-- info: 'Minerva.Verification.Adapter.u64_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.u64_zero_iff

/-- info: 'Minerva.Verification.Adapter.testBit_and' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.testBit_and

/-- info: 'Minerva.Verification.Adapter.testBit_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.testBit_or

/-- info: 'Minerva.Verification.Adapter.testBit_xor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.testBit_xor

/-- info: 'Minerva.Verification.Adapter.testBit_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.testBit_zero

/-- info: 'Minerva.Verification.Adapter.div_eq_iff_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.div_eq_iff_bounds

/-- info: 'Minerva.Verification.Adapter.block_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.block_spec

/-- info: 'Minerva.Verification.Adapter.bit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.bit_spec

/-- info: 'Minerva.Verification.Adapter.testBit_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.testBit_pow

/-- info: 'Minerva.Verification.Adapter.union_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.union_spec

/-- info: 'Minerva.Verification.Adapter.or_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.or_zero

/-- info: 'Minerva.Verification.Adapter.pid_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.pid_div

/-- info: 'Minerva.Verification.Adapter.pid_mod' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.pid_mod

/-- info: 'Minerva.Verification.Adapter.stateOf_pid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.stateOf_pid

/-- info: 'Minerva.Verification.Adapter.memOf_pid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.memOf_pid

/-- info: 'Minerva.Verification.Adapter.pid_split' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.pid_split

/-- info: 'Minerva.Verification.Adapter.memOf_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.memOf_lt

/-- info: 'Minerva.Verification.Adapter.pid_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.pid_lt

/-- info: 'Minerva.Verification.Adapter.Static.mems_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Static.mems_pos

/-- info: 'Minerva.Verification.Adapter.Static.envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Static.envelope

/-- info: 'Minerva.Verification.Adapter.Static.mems_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Static.mems_le

/-- info: 'Minerva.Verification.Adapter.Static.states_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Static.states_le

/-- info: 'Minerva.Verification.Adapter.Static.row_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Static.row_ok

/-- info: 'Minerva.Verification.Adapter.Static.source_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Static.source_lt

/-- info: 'Minerva.Verification.Adapter.Static.block_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Static.block_le

/-- info: 'Minerva.Verification.Adapter.Static.pid_lt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Static.pid_lt64

/-- info: 'Minerva.Verification.Adapter.Static.letter_target_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Static.letter_target_lt

/-- info: 'Minerva.Verification.Adapter.Static.letterStep_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Static.letterStep_lt

/-- info: 'Minerva.Verification.Adapter.u16_eq_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.u16_eq_iff

/-- info: 'Minerva.Verification.Adapter.letter_target_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.letter_target_spec

/-- info: 'Minerva.Verification.Adapter.RowLetter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.RowLetter

/-- info: 'Minerva.Verification.Adapter.letterStep_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.letterStep_iff

/-- info: 'Minerva.Verification.Adapter.letter_step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.letter_step_spec

/-- info: 'Minerva.Verification.Adapter.letter_targets_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.letter_targets_spec

/-- info: 'Minerva.Verification.Adapter.index_lt2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.index_lt2

/-- info: 'Minerva.Verification.Adapter.getD_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.getD_eq

/-- info: 'Minerva.Verification.Adapter.silent_move_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.silent_move_spec

/-- info: 'Minerva.Verification.Adapter.and_pow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.and_pow_ne_zero

/-- info: 'Minerva.Verification.Adapter.silent_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.silent_from_spec

/-- info: 'Minerva.Verification.Adapter.RowSilent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.RowSilent

/-- info: 'Minerva.Verification.Adapter.silent_row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.silent_row_spec

/-- info: 'Minerva.Verification.Adapter.silent_pass_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.silent_pass_spec

/-- info: 'Minerva.Verification.Adapter.SilentStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.SilentStar

/-- info: 'Minerva.Verification.Adapter.u64_lt_of_subset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.u64_lt_of_subset

/-- info: 'Minerva.Verification.Adapter.closure_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.closure_spec

/-- info: 'Minerva.Verification.Adapter.letter_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.letter_source_spec

/-- info: 'Minerva.Verification.Adapter.enables_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.enables_iff

/-- info: 'Minerva.Verification.Adapter.letter_sources_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.letter_sources_spec

/-- info: 'Minerva.Verification.Adapter.is_letter_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.is_letter_eq

/-- info: 'Minerva.Verification.Adapter.shift_one_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.shift_one_spec

/-- info: 'Minerva.Verification.Adapter.busy_bit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.busy_bit_spec

/-- info: 'Minerva.Verification.Adapter.busy_plant_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.busy_plant_spec

/-- info: 'Minerva.Verification.Adapter.busy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.busy_spec

/-- info: 'Minerva.Verification.Adapter.quiescent_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.quiescent_iff

/-- info: 'Minerva.Verification.Adapter.quiet_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.quiet_spec

/-- info: 'Minerva.Verification.Adapter.lowest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.lowest_spec

/-- info: 'Minerva.Verification.Adapter.markIdx' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.markIdx

/-- info: 'Minerva.Verification.Adapter.markIdx_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.markIdx_inj

/-- info: 'Minerva.Verification.Adapter.testBit_or8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.testBit_or8

/-- info: 'Minerva.Verification.Adapter.mark_bit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.mark_bit_spec

/-- info: 'Minerva.Verification.Adapter.marks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.marks_spec

/-- info: 'Minerva.Verification.Adapter.u8_and_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.u8_and_ne

/-- info: 'Minerva.Verification.Adapter.xor_false' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.xor_false

/-- info: 'Minerva.Verification.Adapter.holder_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.holder_eq

/-- info: 'Minerva.Verification.Adapter.Holds' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Holds

/-- info: 'Minerva.Verification.Adapter.mark_mismatch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.mark_mismatch_spec

/-- info: 'Minerva.Verification.Adapter.AgreeOn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.AgreeOn

/-- info: 'Minerva.Verification.Adapter.SplitOn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.SplitOn

/-- info: 'Minerva.Verification.Adapter.u64_ne_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.u64_ne_iff

/-- info: 'Minerva.Verification.Adapter.enabling_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.enabling_spec

/-- info: 'Minerva.Verification.Adapter.Hits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Hits

/-- info: 'Minerva.Verification.Adapter.MarkIn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.MarkIn

/-- info: 'Minerva.Verification.Adapter.sideSet' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.sideSet

/-- info: 'Minerva.Verification.Adapter.Agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Agree

/-- info: 'Minerva.Verification.Adapter.LettersAgree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.LettersAgree

/-- info: 'Minerva.Verification.Adapter.MarksAgree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.MarksAgree

/-- info: 'Minerva.Verification.Adapter.Passes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Passes

/-- info: 'Minerva.Verification.Adapter.SplitAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.SplitAt

/-- info: 'Minerva.Verification.Adapter.Fails' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Fails

/-- info: 'Minerva.Verification.Adapter.hits_iff_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.hits_iff_ne

/-- info: 'Minerva.Verification.Adapter.letter_mismatch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.letter_mismatch_spec

/-- info: 'Minerva.Verification.Adapter.InRange' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.InRange

/-- info: 'Minerva.Verification.Adapter.QuietSet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.QuietSet

/-- info: 'Minerva.Verification.Adapter.agree_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.agree_iff

/-- info: 'Minerva.Verification.Adapter.split_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.split_of

/-- info: 'Minerva.Verification.Adapter.markIn_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.markIn_iff

/-- info: 'Minerva.Verification.Adapter.check_pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.check_pair_spec

/-- info: 'Minerva.Verification.Adapter.push_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.push_ok

/-- info: 'Minerva.Verification.Adapter.known_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.known_spec

/-- info: 'Minerva.Verification.Adapter.Parents' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Parents

/-- info: 'Minerva.Verification.Adapter.wordAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.wordAt

/-- info: 'Minerva.Verification.Adapter.wordAt_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.wordAt_none

/-- info: 'Minerva.Verification.Adapter.wordAt_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.wordAt_some

/-- info: 'Minerva.Verification.Adapter.trail_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.trail_spec

/-- info: 'Minerva.Verification.Adapter.reversed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.reversed_spec

/-- info: 'Minerva.Verification.Adapter.failed_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.failed_eq

/- Contract-relative proofs for the extracted influence relation (S826
   intake).

   `MinervaOrder.TemporalExchange` proves, over any finite station type and
   any join-semilattice, that every seed agrees after a sequence of rounds for
   every coverage order exactly when the one-hop temporal product of the
   rounds' influence graphs is complete, and that the exact worst-case time is
   the first complete prefix. This module states what the generated code
   computes: a well-formed `Influence` denotes a reflexive graph on `Fin n`;
   the generated `compose` denotes relation composition; the generated
   `product` denotes the temporal product; the generated `is_complete` decides
   completeness; the generated `horizon` returns the least complete prefix;
   the generated `masked` and `word` denote the masked relation and the word
   relation. The claims are relative to translation adequacy only: no
   collection model and no external function enters this slice. -/
import Influence.Funs
import FixedBitRows
import MinervaOrder.TemporalExchange

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva
open MinervaOrder.TemporalExchange

namespace Influence

/-- Composition, first `R` then `T`. -/
local infixr:80 " ∘r " => Relation.Comp

abbrev Rel := minerva.metis.influence.Influence

/-! ## Denotation -/

/-- Row `v` of the relation: the readers' word for station `v`. -/
def row (R : Rel) (v : ℕ) : Std.U64 := R.rows.val.getD v 0#u64

/-- `v` reads `u`: bit `u` of row `v`. -/
def reads (R : Rel) (v u : ℕ) : Prop := (row R v).val.testBit u = true

instance (R : Rel) (v u : ℕ) : Decidable (reads R v u) := inferInstanceAs (Decidable (_ = true))

/-- A well-formed relation over `n` stations: the station count is `n`, in range; every
station reads itself; no row and no bit lies at or beyond `n`. -/
structure WF (n : ℕ) (R : Rel) : Prop where
  stations : R.stations.val = n
  pos : 0 < n
  le : n ≤ 64
  self : ∀ v, v < n → reads R v v
  bounded : ∀ v u, reads R v u → v < n ∧ u < n

theorem rows_length (R : Rel) : R.rows.val.length = 64 := R.rows.property

theorem row_eq (R : Rel) {v : ℕ} (hv : v < 64) : row R v = R.rows.val[v]'(by rw [rows_length]; exact hv) := by
  simp [row, hv]

theorem row_of_ge (R : Rel) {v : ℕ} (hv : 64 ≤ v) : row R v = 0#u64 := by
  simp [row, hv]

/-- The graph a well-formed relation denotes: `v` reads the stations of its row. -/
def graphOf {n : ℕ} (R : Rel) (h : WF n R) : Graph (Fin n) :=
  ⟨fun v => Finset.univ.filter fun u => reads R v u, fun v => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.self v v.2⟩

theorem edge_graphOf {n : ℕ} (R : Rel) (h : WF n R) (u v : Fin n) :
    Edge (graphOf R h) u v ↔ reads R v u := by
  simp [Edge, graphOf]

/-! ## Scalar facts -/

theorem u64_max_val : core.num.U64.MAX.val = 2 ^ 64 - 1 := by
  simp [core.num.U64.MAX, Std.U64.rMax]

theorem u64_size : Std.U64.size = 2 ^ 64 := by
  simp [Std.U64.size, Std.U64.numBits]

theorem testBit_of_lt_two_pow {x n i : ℕ} (hx : x < 2 ^ n) (hi : n ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))

/-- The mask of `n` stations: bit `i` is set exactly when `i < n`. -/
theorem mask_eq {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) :
    ∃ m : Std.U64, minerva.metis.influence.Influence.mask stations = ok (some m) ∧
      m.val = 2 ^ n - 1 := by
  unfold minerva.metis.influence.Influence.mask
  have h0 : ¬stations = 0#usize := by
    intro h; rw [UScalar.eq_equiv] at h; simp at h; omega
  have hmax : ¬stations > minerva.metis.influence.INFLUENCE_MAX_STATIONS := by
    simp only [minerva.metis.influence.INFLUENCE_MAX_STATIONS, gt_iff_lt, UScalar.lt_equiv]
    simp; omega
  simp only [h0, hmax, ↓reduceIte]
  by_cases h64 : stations = minerva.metis.influence.INFLUENCE_MAX_STATIONS
  · rw [if_pos h64]
    refine ⟨_, rfl, ?_⟩
    have : n = 64 := by
      rw [UScalar.eq_equiv] at h64
      simp [minerva.metis.influence.INFLUENCE_MAX_STATIONS] at h64; omega
    rw [u64_max_val, this]
  · rw [if_neg h64]
    have hn64 : n ≠ 64 := by
      intro h; apply h64; rw [UScalar.eq_equiv]
      simp [minerva.metis.influence.INFLUENCE_MAX_STATIONS]; omega
    have hlt : n < 64 := lt_of_le_of_ne hle hn64
    have hshift := Std.U64.ShiftLeft_spec 1#u64 stations (by omega)
    obtain ⟨z, hz, hzval, _⟩ := spec_imp_exists hshift
    have hzv : z.val = 2 ^ n := by
      rw [hzval, hs]
      have h1 : (1#u64 : Std.U64).val = 1 := by simp
      rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
      apply Nat.mod_eq_of_lt
      rw [u64_size]
      exact Nat.pow_lt_pow_right (by norm_num) hlt
    have hsub := Std.U64.sub_spec (x := z) (y := 1#u64) (by simp [hzv])
    obtain ⟨w, hw, hwval, _⟩ := spec_imp_exists hsub
    refine ⟨w, ?_, ?_⟩
    · simp only [bind_tc_ok, hz, hw]
    · rw [hwval, hzv]; simp

/-- Mask bits. -/
theorem mask_testBit (n i : ℕ) : (2 ^ n - 1).testBit i = decide (i < n) :=
  Nat.testBit_two_pow_sub_one n i

theorem shift_one_val (v : Std.Usize) (hv : v.val < 64) :
    ∃ i : Std.U64, (1#u64 <<< v : Result Std.U64) = ok i ∧ i.val = 2 ^ v.val :=
  FixedBitRows.shift_one_val v hv

namespace Declared

/-- Compatibility alias for the shared scalar lemma. -/
@[deprecated Influence.shift_one_val (since := "2026-09-03")]
theorem shift_one_val (v : Std.Usize) (hv : v.val < 64) :
    ∃ i : Std.U64, (1#u64 <<< v : Result Std.U64) = ok i ∧ i.val = 2 ^ v.val :=
  Influence.shift_one_val v hv

end Declared

/-! ## Rows of a row array -/

/-- Row `w` of a row array, zero out of range. -/
def arow (a : Array Std.U64 64#usize) (w : ℕ) : Std.U64 := FixedBitRows.arow a w

theorem index_eq_arow (a : Array Std.U64 64#usize) (v : Std.Usize) (hv : v.val < 64) :
    ∃ x, Array.index_usize a v = ok x ∧ x = arow a v.val :=
  FixedBitRows.index_eq_arow a v hv

theorem row_eq_arow (R : Rel) (w : ℕ) : row R w = arow R.rows w := rfl

theorem arow_set (a : Array Std.U64 64#usize) (i : Std.Usize) (x : Std.U64) (hi : i.val < 64) (w : ℕ) :
    arow (a.set i x) w = if w = i.val then x else arow a w :=
  FixedBitRows.arow_set a i x hi w

theorem arow_repeat (x : Std.U64) (w : ℕ) : arow (Array.repeat 64#usize x) w = if w < 64 then x else 0#u64 :=
  FixedBitRows.arow_repeat x w

theorem arow_of_ge (a : Array Std.U64 64#usize) {w : ℕ} (hw : 64 ≤ w) : arow a w = 0#u64 :=
  FixedBitRows.arow_of_ge a hw

theorem usize_lt_iff (x y : Std.Usize) : x < y ↔ x.val < y.val := UScalar.lt_equiv x y

/-- A bounded fold advances one index per continuation and establishes its postcondition at
the bound. -/
theorem fold_loop_spec {β : Type*} (length : ℕ)
    (body : Rel → Std.Usize → Result (ControlFlow (Rel × Std.Usize) β))
    (inv : Rel → Std.Usize → Prop) (post : β → Prop) (acc : Rel) (k : Std.Usize)
    (step : ∀ acc k, inv acc k → k.val < length → ∃ next k1,
      body acc k = ok (cont (next, k1)) ∧ inv next k1 ∧ k1.val = k.val + 1)
    (done : ∀ acc k, inv acc k → length ≤ k.val → ∃ out,
      body acc k = ok (done out) ∧ post out)
    (hinv : inv acc k) :
    loop (fun state => body state.1 state.2) (acc, k) ⦃ post ⦄ := by
  apply loop.spec_decr_nat
    (measure := fun state => length - state.2.val)
    (inv := fun state => inv state.1 state.2)
    (post := post)
    (body := fun state => body state.1 state.2)
    (x := (acc, k))
  · rintro ⟨acc', k'⟩ hInv
    by_cases hlt : k'.val < length
    · obtain ⟨next, k1, hbody, hnext, hk1⟩ := step acc' k' hInv hlt
      rw [hbody]
      simp only [spec_ok]
      exact ⟨hnext, by omega⟩
    · obtain ⟨out, hbody, hout⟩ := done acc' k' hInv (by omega)
      rw [hbody]
      simpa only [spec_ok]
  · exact hinv

/-! ## The identity -/

theorem identity_body_step {n : ℕ} (stations : Std.Usize) (hs : stations.val = n) (hle : n ≤ 64)
    (rows : Array Std.U64 64#usize) (v : Std.Usize) (hv : v.val < n) :
    ∃ z : Std.U64, z.val = 2 ^ v.val ∧ ∃ v1 : Std.Usize, v1.val = v.val + 1 ∧
      minerva.metis.influence.Influence.identity_loop.body stations rows v =
        ok (cont (rows.set v z, v1)) := by
  unfold minerva.metis.influence.Influence.identity_loop.body
  have hlt : v < stations := by rw [usize_lt_iff]; omega
  rw [if_pos hlt]
  obtain ⟨z, hz, hzv⟩ := shift_one_val v (by omega)
  obtain ⟨a, ha, hav⟩ := spec_imp_exists (Array.update_spec rows v z (by simp; omega))
  obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (Std.Usize.add_spec (x := v) (y := 1#usize) (by scalar_tac))
  refine ⟨z, hzv, v1, by simp [hv1v], ?_⟩
  simp only [bind_tc_ok, hz, ha, hav, hv1]

theorem identity_body_done {n : ℕ} (stations : Std.Usize) (hs : stations.val = n)
    (rows : Array Std.U64 64#usize) (v : Std.Usize) (hv : n ≤ v.val) :
    minerva.metis.influence.Influence.identity_loop.body stations rows v = ok (done rows) := by
  unfold minerva.metis.influence.Influence.identity_loop.body
  have hlt : ¬v < stations := by rw [usize_lt_iff]; omega
  rw [if_neg hlt]

/-- The identity loop fills row `w` with the single bit `w` for `w < n` and leaves the rest
zero. -/
theorem identity_loop_spec {n : ℕ} (stations : Std.Usize) (hs : stations.val = n) (hle : n ≤ 64)
    (rows : Array Std.U64 64#usize) (v : Std.Usize) (hv : v.val ≤ n)
    (hbelow : ∀ w, w < v.val → (arow rows w).val = 2 ^ w)
    (habove : ∀ w, v.val ≤ w → arow rows w = 0#u64) :
    minerva.metis.influence.Influence.identity_loop stations rows v ⦃ out =>
      (∀ w, w < n → (arow out w).val = 2 ^ w) ∧ ∀ w, n ≤ w → arow out w = 0#u64 ⦄ := by
  unfold minerva.metis.influence.Influence.identity_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Array Std.U64 64#usize × Std.Usize) => n - state.2.val)
    (inv := fun state => state.2.val ≤ n ∧ (∀ w, w < state.2.val → (arow state.1 w).val = 2 ^ w) ∧
      ∀ w, state.2.val ≤ w → arow state.1 w = 0#u64)
    (post := fun out => (∀ w, w < n → (arow out w).val = 2 ^ w) ∧ ∀ w, n ≤ w → arow out w = 0#u64)
    (body := fun state => minerva.metis.influence.Influence.identity_loop.body stations state.1 state.2)
    (x := (rows, v))
  · intro state hInv
    rcases state with ⟨rows', v'⟩
    simp only at hInv
    obtain ⟨hv', hbelow', habove'⟩ := hInv
    by_cases hlt : v'.val < n
    · obtain ⟨z, hz, v1, hv1, hbody⟩ := identity_body_step stations hs hle rows' v' hlt
      rw [hbody]
      simp only [spec_ok]
      refine ⟨⟨by omega, fun w hw => ?_, fun w hw => ?_⟩, by omega⟩
      · rw [arow_set _ _ _ (by omega)]
        by_cases hwv : w = v'.val
        · rw [if_pos hwv, hwv, hz]
        · rw [if_neg hwv]; exact hbelow' w (by omega)
      · rw [arow_set _ _ _ (by omega), if_neg (by omega)]
        exact habove' w (by omega)
    · rw [identity_body_done stations hs rows' v' (by omega)]
      simp only [spec_ok]
      have hvn : v'.val = n := by omega
      exact ⟨fun w hw => hbelow' w (by omega), fun w hw => habove' w (by omega)⟩
  · exact ⟨hv, hbelow, habove⟩

/-- The generated identity: every station in range reads itself only. -/
theorem identity_eq {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) :
    ∃ I : Rel, minerva.metis.influence.Influence.identity stations = ok (some I) ∧
      I.stations = stations ∧ (∀ w, w < n → (row I w).val = 2 ^ w) ∧
      ∀ w, n ≤ w → row I w = 0#u64 := by
  unfold minerva.metis.influence.Influence.identity
  obtain ⟨m, hm, _⟩ := mask_eq hpos hle stations hs
  rw [hm]
  simp only [bind_tc_ok, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
    ↓reduceIte]
  have hloop := identity_loop_spec stations hs hle (Array.repeat 64#usize 0#u64) 0#usize
    (by simp) (fun w hw => by simp at hw) (fun w _ => by
      rw [arow_repeat]; split_ifs <;> rfl)
  obtain ⟨rows1, hrows1, hbelow, habove⟩ := spec_imp_exists hloop
  refine ⟨{ stations := stations, rows := rows1 }, ?_, rfl, hbelow, habove⟩
  simp only [bind_tc_ok, hrows1]

theorem reads_iff_testBit (R : Rel) (v u : ℕ) : reads R v u ↔ (row R v).val.testBit u = true :=
  Iff.rfl

theorem testBit_two_pow' (v u : ℕ) : (2 ^ v).testBit u = decide (v = u) := by
  by_cases h : v = u
  · subst h; simp
  · rw [Nat.testBit_two_pow_of_ne h]; simp [h]

/-- The generated identity denotes equality and is well formed. -/
theorem identity_wf {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) :
    ∃ I : Rel, minerva.metis.influence.Influence.identity stations = ok (some I) ∧ WF n I ∧
      ∀ v u, reads I v u ↔ v = u ∧ v < n := by
  obtain ⟨I, hI, hst, hbelow, habove⟩ := identity_eq hpos hle stations hs
  have key : ∀ v u, reads I v u ↔ v = u ∧ v < n := by
    intro v u
    rw [reads_iff_testBit]
    by_cases hv : v < n
    · rw [hbelow v hv, testBit_two_pow']; simp [hv]
    · rw [habove v (by omega)]; simp [hv]
  refine ⟨I, hI, ⟨by rw [hst, hs], hpos, hle, fun v hv => (key v v).mpr ⟨rfl, hv⟩,
    fun v u h => ?_⟩, key⟩
  obtain ⟨rfl, hv⟩ := (key v u).mp h
  exact ⟨hv, hv⟩

/-! ## Completeness -/

theorem complete_body_step {n : ℕ} (stations : Std.Usize) (hs : stations.val = n) (hle : n ≤ 64)
    (a : Array Std.U64 64#usize) (mask : Std.U64) (v : Std.Usize) (hv : v.val < n) :
    (arow a v.val ≠ mask ∧
        minerva.metis.influence.Influence.is_complete_loop.body stations a mask v = ok (done false)) ∨
      (arow a v.val = mask ∧ ∃ v1 : Std.Usize, v1.val = v.val + 1 ∧
        minerva.metis.influence.Influence.is_complete_loop.body stations a mask v = ok (cont v1)) := by
  unfold minerva.metis.influence.Influence.is_complete_loop.body
  have hlt : v < stations := by rw [usize_lt_iff]; omega
  rw [if_pos hlt]
  obtain ⟨x, hx, hxa⟩ := index_eq_arow a v (by omega)
  by_cases hm : arow a v.val = mask
  · right
    obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (Std.Usize.add_spec (x := v) (y := 1#usize) (by scalar_tac))
    refine ⟨hm, v1, by simp [hv1v], ?_⟩
    have hne : (x != mask) = false := by simp [hxa, hm]
    simp only [bind_tc_ok, hx, hne, Bool.false_eq_true, ↓reduceIte, hv1]
  · left
    refine ⟨hm, ?_⟩
    have hne : (x != mask) = true := by rw [bne_iff_ne, hxa]; exact hm
    simp only [bind_tc_ok, hx, hne, ↓reduceIte]

theorem complete_body_done {n : ℕ} (stations : Std.Usize) (hs : stations.val = n)
    (a : Array Std.U64 64#usize) (mask : Std.U64) (v : Std.Usize) (hv : n ≤ v.val) :
    minerva.metis.influence.Influence.is_complete_loop.body stations a mask v = ok (done true) := by
  unfold minerva.metis.influence.Influence.is_complete_loop.body
  have hlt : ¬v < stations := by rw [usize_lt_iff]; omega
  rw [if_neg hlt]

/-- The completeness loop answers whether every row below `n` equals the mask. -/
theorem complete_loop_spec {n : ℕ} (stations : Std.Usize) (hs : stations.val = n) (hle : n ≤ 64)
    (a : Array Std.U64 64#usize) (mask : Std.U64) (v : Std.Usize) (hv : v.val ≤ n)
    (hbelow : ∀ w, w < v.val → arow a w = mask) :
    minerva.metis.influence.Influence.is_complete_loop stations a mask v ⦃ b =>
      b = true ↔ ∀ w, w < n → arow a w = mask ⦄ := by
  unfold minerva.metis.influence.Influence.is_complete_loop
  apply loop.spec_decr_nat
    (measure := fun (v : Std.Usize) => n - v.val)
    (inv := fun v => v.val ≤ n ∧ ∀ w, w < v.val → arow a w = mask)
    (post := fun b => b = true ↔ ∀ w, w < n → arow a w = mask)
    (body := fun v => minerva.metis.influence.Influence.is_complete_loop.body stations a mask v)
    (x := v)
  · intro v' hInv
    obtain ⟨hv', hbelow'⟩ := hInv
    by_cases hlt : v'.val < n
    · rcases complete_body_step stations hs hle a mask v' hlt with ⟨hne, hbody⟩ | ⟨heq, v1, hv1, hbody⟩
      · rw [hbody]
        simp only [spec_ok, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨v'.val, hlt, hne⟩
      · rw [hbody]
        simp only [spec_ok]
        refine ⟨⟨by omega, fun w hw => ?_⟩, by omega⟩
        by_cases hwv : w = v'.val
        · rw [hwv]; exact heq
        · exact hbelow' w (by omega)
    · rw [complete_body_done stations hs a mask v' (by omega)]
      simp only [spec_ok, true_iff]
      exact fun w hw => hbelow' w (by omega)
  · exact ⟨hv, hbelow⟩

/-- A row equals the mask exactly when it reads every station in range. -/
theorem row_eq_mask_iff {n : ℕ} {R : Rel} (h : WF n R) (m : Std.U64) (hm : m.val = 2 ^ n - 1)
    (v : ℕ) : row R v = m ↔ ∀ u, u < n → reads R v u := by
  constructor
  · intro heq u hu
    rw [reads_iff_testBit, heq, hm, mask_testBit]
    simp [hu]
  · intro hall
    rw [UScalar.eq_equiv]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [hm, mask_testBit]
    by_cases hi : i < n
    · rw [(reads_iff_testBit R v i).mp (hall i hi)]; simp [hi]
    · simp only [hi, decide_false]
      by_contra hbit
      have hr : reads R v i := by
        rw [reads_iff_testBit]
        simpa using hbit
      exact hi (h.bounded v i hr).2

/-- The generated `is_complete` decides whether every station in range reads every station in
range. -/
theorem is_complete_eq {n : ℕ} {R : Rel} (h : WF n R) :
    ∃ b : Bool, minerva.metis.influence.Influence.is_complete R = ok b ∧
      (b = true ↔ ∀ v u, v < n → u < n → reads R v u) := by
  unfold minerva.metis.influence.Influence.is_complete
  obtain ⟨m, hm, hmv⟩ := mask_eq h.pos h.le R.stations h.stations
  rw [hm]
  simp only [bind_tc_ok]
  have hloop := complete_loop_spec R.stations h.stations h.le R.rows m 0#usize (by simp)
    (fun w hw => by simp at hw)
  obtain ⟨b, hb, hbiff⟩ := spec_imp_exists hloop
  refine ⟨b, hb, ?_⟩
  rw [hbiff]
  constructor
  · intro hall v u hv hu
    exact (row_eq_mask_iff h m hmv v).mp (hall v hv) u hu
  · intro hall w hw
    exact (row_eq_mask_iff h m hmv w).mpr fun u hu => hall w u hw hu

/-! ## Composition -/

/-- The inner composition loop accumulates the rows of the stations read. -/
theorem compose_inner_body_step {n : ℕ} (stations : Std.Usize) (hs : stations.val = n) (hle : n ≤ 64)
    (a : Array Std.U64 64#usize) (readers acc : Std.U64) (z : Std.Usize) (hz : z.val < n) :
    ∃ acc1 : Std.U64, (∀ u, acc1.val.testBit u = true ↔
        acc.val.testBit u = true ∨ (readers.val.testBit z.val = true ∧ (arow a z.val).val.testBit u = true)) ∧
      ∃ z1 : Std.Usize, z1.val = z.val + 1 ∧
        minerva.metis.influence.Influence.compose_loop0_loop0.body stations a readers acc z =
          ok (cont (acc1, z1)) := by
  unfold minerva.metis.influence.Influence.compose_loop0_loop0.body
  have hlt : z < stations := by rw [usize_lt_iff]; omega
  rw [if_pos hlt]
  obtain ⟨i, hi, hiv⟩ := shift_one_val z (by omega)
  obtain ⟨z1, hz1, hz1v⟩ := spec_imp_exists (Std.Usize.add_spec (x := z) (y := 1#usize) (by scalar_tac))
  have hand : (readers &&& i).val = (readers.val.testBit z.val).toNat * 2 ^ z.val := by
    rw [UScalar.val_and, hiv, Nat.and_two_pow]
  obtain ⟨x, hx, hxa⟩ := index_eq_arow a z (by omega)
  by_cases hbit : readers.val.testBit z.val = true
  · have hne : ((readers &&& i) != 0#u64) = true := by
      rw [bne_iff_ne, Ne, UScalar.eq_equiv, hand, hbit]
      simp
    refine ⟨acc ||| x, fun u => ?_, z1, by simp [hz1v], ?_⟩
    · rw [UScalar.val_or, Nat.testBit_lor, hxa, hbit]; simp
    · simp only [bind_tc_ok, hi, lift, hne, ↓reduceIte, hx, hz1]
  · have hne : ((readers &&& i) != 0#u64) = false := by
      simp only [bne_eq_false_iff_eq, UScalar.eq_equiv, hand]
      simp [Bool.eq_false_iff.mpr hbit]
    refine ⟨acc, fun u => ?_, z1, by simp [hz1v], ?_⟩
    · simp [hbit]
    · simp only [bind_tc_ok, hi, lift, hne, Bool.false_eq_true, ↓reduceIte, hz1]

theorem compose_inner_body_done {n : ℕ} (stations : Std.Usize) (hs : stations.val = n)
    (a : Array Std.U64 64#usize) (readers acc : Std.U64) (z : Std.Usize) (hz : n ≤ z.val) :
    minerva.metis.influence.Influence.compose_loop0_loop0.body stations a readers acc z =
      ok (done acc) := by
  unfold minerva.metis.influence.Influence.compose_loop0_loop0.body
  have hlt : ¬z < stations := by rw [usize_lt_iff]; omega
  rw [if_neg hlt]

theorem compose_inner_spec {n : ℕ} (stations : Std.Usize) (hs : stations.val = n) (hle : n ≤ 64)
    (a : Array Std.U64 64#usize) (readers acc : Std.U64) (z : Std.Usize) (hz : z.val ≤ n)
    (hacc : ∀ u, acc.val.testBit u = true ↔
      ∃ z', z' < z.val ∧ readers.val.testBit z' = true ∧ (arow a z').val.testBit u = true) :
    minerva.metis.influence.Influence.compose_loop0_loop0 stations a readers acc z ⦃ out =>
      ∀ u, out.val.testBit u = true ↔
        ∃ z', z' < n ∧ readers.val.testBit z' = true ∧ (arow a z').val.testBit u = true ⦄ := by
  unfold minerva.metis.influence.Influence.compose_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (state : Std.U64 × Std.Usize) => n - state.2.val)
    (inv := fun state => state.2.val ≤ n ∧ ∀ u, state.1.val.testBit u = true ↔
      ∃ z', z' < state.2.val ∧ readers.val.testBit z' = true ∧ (arow a z').val.testBit u = true)
    (post := fun out => ∀ u, out.val.testBit u = true ↔
      ∃ z', z' < n ∧ readers.val.testBit z' = true ∧ (arow a z').val.testBit u = true)
    (body := fun state =>
      minerva.metis.influence.Influence.compose_loop0_loop0.body stations a readers state.1 state.2)
    (x := (acc, z))
  · intro state hInv
    rcases state with ⟨acc', z'⟩
    simp only at hInv
    obtain ⟨hz', hacc'⟩ := hInv
    by_cases hlt : z'.val < n
    · obtain ⟨acc1, hacc1, z1, hz1, hbody⟩ := compose_inner_body_step stations hs hle a readers acc' z' hlt
      rw [hbody]
      simp only [spec_ok]
      refine ⟨⟨by omega, fun u => ?_⟩, by omega⟩
      rw [hacc1 u, hacc' u, hz1]
      constructor
      · rintro (⟨w, hw, hr, hb⟩ | ⟨hr, hb⟩)
        · exact ⟨w, by omega, hr, hb⟩
        · exact ⟨z'.val, by omega, hr, hb⟩
      · rintro ⟨w, hw, hr, hb⟩
        by_cases hwz : w = z'.val
        · subst hwz; exact Or.inr ⟨hr, hb⟩
        · exact Or.inl ⟨w, by omega, hr, hb⟩
    · rw [compose_inner_body_done stations hs a readers acc' z' (by omega)]
      simp only [spec_ok]
      have hzn : z'.val = n := by omega
      intro u; rw [hacc' u, hzn]
  · exact ⟨hz, hacc⟩

/-- One outer step: row `v` of the result reads every station read by a station `v` reads. -/
theorem compose_outer_body_step {n : ℕ} (stations : Std.Usize) (hs : stations.val = n) (hle : n ≤ 64)
    (a a1 rows : Array Std.U64 64#usize) (v : Std.Usize) (hv : v.val < n) :
    ∃ acc : Std.U64, (∀ u, acc.val.testBit u = true ↔
        ∃ z, z < n ∧ (arow a1 v.val).val.testBit z = true ∧ (arow a z).val.testBit u = true) ∧
      ∃ v1 : Std.Usize, v1.val = v.val + 1 ∧
        minerva.metis.influence.Influence.compose_loop0.body stations a a1 rows v =
          ok (cont (rows.set v acc, v1)) := by
  unfold minerva.metis.influence.Influence.compose_loop0.body
  have hlt : v < stations := by rw [usize_lt_iff]; omega
  rw [if_pos hlt]
  obtain ⟨readers, hr, hra⟩ := index_eq_arow a1 v (by omega)
  have hinner := compose_inner_spec stations hs hle a readers 0#u64 0#usize (by simp)
    (fun u => by simp)
  obtain ⟨acc, hacc, haccbits⟩ := spec_imp_exists hinner
  obtain ⟨a2, ha2, ha2v⟩ := spec_imp_exists (Array.update_spec rows v acc (by simp; omega))
  obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (Std.Usize.add_spec (x := v) (y := 1#usize) (by scalar_tac))
  refine ⟨acc, fun u => by rw [haccbits u, hra], v1, by simp [hv1v], ?_⟩
  simp only [bind_tc_ok, hr, hacc, ha2, ha2v, hv1]

theorem compose_outer_body_done {n : ℕ} (stations : Std.Usize) (hs : stations.val = n)
    (a a1 rows : Array Std.U64 64#usize) (v : Std.Usize) (hv : n ≤ v.val) :
    minerva.metis.influence.Influence.compose_loop0.body stations a a1 rows v = ok (done rows) := by
  unfold minerva.metis.influence.Influence.compose_loop0.body
  have hlt : ¬v < stations := by rw [usize_lt_iff]; omega
  rw [if_neg hlt]

/-- The outer composition loop: rows below `n` are the composed rows, the rest stay zero. -/
theorem compose_outer_spec {n : ℕ} (stations : Std.Usize) (hs : stations.val = n) (hle : n ≤ 64)
    (a a1 rows : Array Std.U64 64#usize) (v : Std.Usize) (hv : v.val ≤ n)
    (hbelow : ∀ w, w < v.val → ∀ u, (arow rows w).val.testBit u = true ↔
      ∃ z, z < n ∧ (arow a1 w).val.testBit z = true ∧ (arow a z).val.testBit u = true)
    (habove : ∀ w, v.val ≤ w → arow rows w = 0#u64) :
    minerva.metis.influence.Influence.compose_loop0 stations a a1 rows v ⦃ out =>
      (∀ w, w < n → ∀ u, (arow out w).val.testBit u = true ↔
        ∃ z, z < n ∧ (arow a1 w).val.testBit z = true ∧ (arow a z).val.testBit u = true) ∧
      ∀ w, n ≤ w → arow out w = 0#u64 ⦄ := by
  unfold minerva.metis.influence.Influence.compose_loop0
  apply loop.spec_decr_nat
    (measure := fun (state : Array Std.U64 64#usize × Std.Usize) => n - state.2.val)
    (inv := fun state => state.2.val ≤ n ∧
      (∀ w, w < state.2.val → ∀ u, (arow state.1 w).val.testBit u = true ↔
        ∃ z, z < n ∧ (arow a1 w).val.testBit z = true ∧ (arow a z).val.testBit u = true) ∧
      ∀ w, state.2.val ≤ w → arow state.1 w = 0#u64)
    (post := fun out =>
      (∀ w, w < n → ∀ u, (arow out w).val.testBit u = true ↔
        ∃ z, z < n ∧ (arow a1 w).val.testBit z = true ∧ (arow a z).val.testBit u = true) ∧
      ∀ w, n ≤ w → arow out w = 0#u64)
    (body := fun state =>
      minerva.metis.influence.Influence.compose_loop0.body stations a a1 state.1 state.2)
    (x := (rows, v))
  · intro state hInv
    rcases state with ⟨rows', v'⟩
    simp only at hInv
    obtain ⟨hv', hbelow', habove'⟩ := hInv
    by_cases hlt : v'.val < n
    · obtain ⟨acc, hacc, v1, hv1, hbody⟩ := compose_outer_body_step stations hs hle a a1 rows' v' hlt
      rw [hbody]
      simp only [spec_ok]
      refine ⟨⟨by omega, fun w hw u => ?_, fun w hw => ?_⟩, by omega⟩
      · rw [arow_set _ _ _ (by omega)]
        by_cases hwv : w = v'.val
        · rw [if_pos hwv, hwv]; exact hacc u
        · rw [if_neg hwv]; exact hbelow' w (by omega) u
      · rw [arow_set _ _ _ (by omega), if_neg (by omega)]
        exact habove' w (by omega)
    · rw [compose_outer_body_done stations hs a a1 rows' v' (by omega)]
      simp only [spec_ok]
      have hvn : v'.val = n := by omega
      exact ⟨fun w hw => hbelow' w (by omega), fun w hw => habove' w (by omega)⟩
  · exact ⟨hv, hbelow, habove⟩

/-- The generated `compose`: `v` reads `u` in the result exactly when some `z` reads `u` in the
first relation and is read by `v` in the second. -/
theorem compose_eq {n : ℕ} {R T : Rel} (hR : WF n R) (hT : WF n T) :
    ∃ C : Rel, minerva.metis.influence.Influence.compose R T = ok (some C) ∧
      C.stations = R.stations ∧
      (∀ v u, reads C v u ↔ ∃ z, reads R z u ∧ reads T v z) ∧
      ∀ w, n ≤ w → row C w = 0#u64 := by
  unfold minerva.metis.influence.Influence.compose
  have heq : ¬(R.stations != T.stations) = true := by
    rw [bne_iff_ne, Ne, UScalar.eq_equiv, hR.stations, hT.stations]; simp
  simp only [heq, Bool.false_eq_true, ↓reduceIte]
  have hloop := compose_outer_spec R.stations hR.stations hR.le R.rows T.rows
    (Array.repeat 64#usize 0#u64) 0#usize (by simp) (fun w hw => by simp at hw)
    (fun w _ => by rw [arow_repeat]; split_ifs <;> rfl)
  obtain ⟨rows1, hrows1, hbelow, habove⟩ := spec_imp_exists hloop
  refine ⟨{ R with rows := rows1 }, by simp only [hrows1, bind_tc_ok], rfl, fun v u => ?_,
    fun w hw => habove w hw⟩
  by_cases hv : v < n
  · rw [reads_iff_testBit, row_eq_arow]
    show (arow rows1 v).val.testBit u = true ↔ _
    rw [hbelow v hv u]
    constructor
    · rintro ⟨z, _, hTz, hRz⟩; exact ⟨z, hRz, hTz⟩
    · rintro ⟨z, hRz, hTz⟩; exact ⟨z, (hT.bounded v z hTz).2, hTz, hRz⟩
  · rw [reads_iff_testBit, row_eq_arow]
    show (arow rows1 v).val.testBit u = true ↔ _
    rw [habove v (by omega)]
    constructor
    · intro h; simp at h
    · rintro ⟨z, _, hTz⟩; exact absurd (hT.bounded v z hTz).1 hv

/-- Composition preserves well-formedness. -/
theorem compose_wf {n : ℕ} {R T : Rel} (hR : WF n R) (hT : WF n T) :
    ∃ C : Rel, minerva.metis.influence.Influence.compose R T = ok (some C) ∧ WF n C ∧
      ∀ u v : Fin n, reads C v u ↔ (Edge (graphOf R hR) ∘r Edge (graphOf T hT)) u v := by
  obtain ⟨C, hC, hst, hreads, hzero⟩ := compose_eq hR hT
  refine ⟨C, hC, ⟨by rw [hst, hR.stations], hR.pos, hR.le, fun v hv => ?_, fun v u h => ?_⟩,
    fun u v => ?_⟩
  · exact (hreads v v).mpr ⟨v, hR.self v hv, hT.self v hv⟩
  · obtain ⟨z, hRz, hTz⟩ := (hreads v u).mp h
    exact ⟨(hT.bounded v z hTz).1, (hR.bounded z u hRz).2⟩
  · rw [hreads]
    constructor
    · rintro ⟨z, hRz, hTz⟩
      exact ⟨⟨z, (hT.bounded v z hTz).2⟩, (edge_graphOf R hR _ _).mpr hRz,
        (edge_graphOf T hT _ _).mpr hTz⟩
    · rintro ⟨z, hRz, hTz⟩
      exact ⟨z, (edge_graphOf R hR _ _).mp hRz, (edge_graphOf T hT _ _).mp hTz⟩

/-! ## The product -/

/-- `u` reaches `v` in one round: `v` reads `u`. -/
def denote (R : Rel) : ℕ → ℕ → Prop := fun u v => reads R v u

/-- The temporal product of a list of relations, at the level of station numbers. -/
def denoteProduct : List Rel → ℕ → ℕ → Prop
  | [] => Eq
  | R :: Rs => denote R ∘r denoteProduct Rs

@[simp] theorem denoteProduct_nil : denoteProduct [] = Eq := rfl

@[simp] theorem denoteProduct_cons (R : Rel) (Rs : List Rel) :
    denoteProduct (R :: Rs) = denote R ∘r denoteProduct Rs := rfl

theorem denoteProduct_append (Rs Ts : List Rel) :
    denoteProduct (Rs ++ Ts) = denoteProduct Rs ∘r denoteProduct Ts := by
  induction Rs with
  | nil => simp [Relation.eq_comp]
  | cons R Rs ih => simp [ih, Relation.comp_assoc]

theorem denoteProduct_singleton (R : Rel) (u v : ℕ) : denoteProduct [R] u v ↔ reads R v u := by
  simp [denote, Relation.comp_eq]

/-- Every pair of stations in range is related. -/
def CompleteN (n : ℕ) (P : ℕ → ℕ → Prop) : Prop := ∀ u v, u < n → v < n → P u v

theorem take_succ_of_lt {α : Type*} (L : List α) {r : ℕ} (hr : r < L.length) :
    L.take (r + 1) = L.take r ++ [L[r]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr]; rfl

theorem product_body_step {n : ℕ} (rounds : Slice Rel) (hwf : ∀ R ∈ rounds.val, WF n R)
    (acc : Rel) (hacc : WF n acc) (r : Std.Usize) (hr : r.val < rounds.val.length) :
    ∃ next : Rel, WF n next ∧
      (∀ u v, u < n → v < n → (reads next v u ↔ (denote acc ∘r denote rounds.val[r.val]) u v)) ∧
      ∃ r1 : Std.Usize, r1.val = r.val + 1 ∧
        minerva.metis.influence.Influence.product_loop.body rounds acc r = ok (cont (next, r1)) := by
  unfold minerva.metis.influence.Influence.product_loop.body
  have hlt : r < Slice.len rounds := by rw [usize_lt_iff]; simp [Slice.len]; omega
  simp only [hlt, ↓reduceIte]
  obtain ⟨x, hx, hxv⟩ := spec_imp_exists (Slice.index_usize_spec rounds r hr)
  have hxv' : x = rounds.val[r.val] := hxv
  have hxwf : WF n x := by rw [hxv']; exact hwf _ (List.getElem_mem hr)
  obtain ⟨C, hC, hCwf, hCreads⟩ := compose_wf hacc hxwf
  obtain ⟨r1, hr1, hr1v⟩ := spec_imp_exists (Std.Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac))
  refine ⟨C, hCwf, fun u v hu hv => ?_, r1, by simp [hr1v], ?_⟩
  · have key : reads C v u ↔ (denote acc ∘r denote x) u v := by
      have := hCreads ⟨u, hu⟩ ⟨v, hv⟩
      rw [this]
      constructor
      · rintro ⟨z, h1, h2⟩
        exact ⟨z.val, (edge_graphOf _ _ _ _).mp h1, (edge_graphOf _ _ _ _).mp h2⟩
      · rintro ⟨z, h1, h2⟩
        have hz : z < n := (hxwf.bounded v z h2).2
        exact ⟨⟨z, hz⟩, (edge_graphOf _ _ _ _).mpr h1, (edge_graphOf _ _ _ _).mpr h2⟩
    exact hxv' ▸ key
  · simp only [bind_tc_ok, hx]
    rw [hC]
    simp only [bind_tc_ok, hr1]

theorem product_body_done (rounds : Slice Rel) (acc : Rel) (r : Std.Usize)
    (hr : rounds.val.length ≤ r.val) :
    minerva.metis.influence.Influence.product_loop.body rounds acc r = ok (done (some acc)) := by
  unfold minerva.metis.influence.Influence.product_loop.body
  have hlt : ¬r < Slice.len rounds := by rw [usize_lt_iff]; simp [Slice.len]; omega
  simp only [hlt, ↓reduceIte]

/-- The product loop folds the temporal product of the rounds. -/
theorem product_loop_spec {n : ℕ} (rounds : Slice Rel) (hwf : ∀ R ∈ rounds.val, WF n R)
    (acc : Rel) (hacc : WF n acc) (r : Std.Usize) (hr : r.val ≤ rounds.val.length)
    (hinv : ∀ u v, u < n → v < n → (reads acc v u ↔ denoteProduct (rounds.val.take r.val) u v)) :
    minerva.metis.influence.Influence.product_loop rounds acc r ⦃ out =>
      ∃ P : Rel, out = some P ∧ WF n P ∧
        ∀ u v, u < n → v < n → (reads P v u ↔ denoteProduct rounds.val u v) ⦄ := by
  unfold minerva.metis.influence.Influence.product_loop
  apply fold_loop_spec rounds.val.length
    (post := fun out => ∃ P : Rel, out = some P ∧ WF n P ∧
      ∀ u v, u < n → v < n → (reads P v u ↔ denoteProduct rounds.val u v))
    (body := minerva.metis.influence.Influence.product_loop.body rounds)
    (inv := fun acc r => r.val ≤ rounds.val.length ∧ WF n acc ∧
      ∀ u v, u < n → v < n → (reads acc v u ↔ denoteProduct (rounds.val.take r.val) u v))
    (acc := acc) (k := r)
  · intro acc' r' hInv hlt
    obtain ⟨hr', hacc', hinv'⟩ := hInv
    obtain ⟨next, hnext, hreads, r1, hr1, hbody⟩ := product_body_step rounds hwf acc' hacc' r' hlt
    refine ⟨next, r1, hbody, ⟨by omega, hnext, fun u v hu hv => ?_⟩, hr1⟩
    rw [hreads u v hu hv, hr1, take_succ_of_lt _ hlt, denoteProduct_append]
    constructor
    · rintro ⟨z, h1, h2⟩
      have hz : z < n := (hacc'.bounded z u h1).1
      exact ⟨z, (hinv' u z hu hz).mp h1, (denoteProduct_singleton _ _ _).mpr h2⟩
    · rintro ⟨z, h1, h2⟩
      have h2' := (denoteProduct_singleton _ _ _).mp h2
      have hz : z < n := ((hwf _ (List.getElem_mem hlt)).bounded v z h2').2
      exact ⟨z, (hinv' u z hu hz).mpr h1, h2'⟩
  · intro acc' r' hInv hdone
    obtain ⟨_, hacc', hinv'⟩ := hInv
    refine ⟨some acc', product_body_done rounds acc' r' hdone, acc', rfl, hacc', fun u v hu hv => ?_⟩
    have : rounds.val.take r'.val = rounds.val := List.take_of_length_le hdone
    rw [hinv' u v hu hv, this]
  · exact ⟨hr, hacc, hinv⟩

/-- The generated `product` denotes the temporal product of the declared rounds. -/
theorem product_eq {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) (rounds : Slice Rel) (hwf : ∀ R ∈ rounds.val, WF n R) :
    ∃ P : Rel, minerva.metis.influence.Influence.product stations rounds = ok (some P) ∧ WF n P ∧
      ∀ u v, u < n → v < n → (reads P v u ↔ denoteProduct rounds.val u v) := by
  unfold minerva.metis.influence.Influence.product
  obtain ⟨I, hI, hIwf, hIreads⟩ := identity_wf hpos hle stations hs
  rw [hI]
  simp only [bind_tc_ok]
  have hloop := product_loop_spec rounds hwf I hIwf 0#usize (by simp) (fun u v hu hv => by
    rw [hIreads]; simp; exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hv⟩⟩)
  obtain ⟨out, hout, P, rfl, hP, hreads⟩ := spec_imp_exists hloop
  exact ⟨P, hout, hP, hreads⟩

/-! ## The horizon -/

theorem horizon_body_complete {n : ℕ} (rounds : Slice Rel) (acc : Rel) (hacc : WF n acc)
    (r : Std.Usize) (hc : ∀ v u, v < n → u < n → reads acc v u) :
    minerva.metis.influence.Influence.horizon_loop0_loop0.body rounds acc r = ok (done (some r)) := by
  unfold minerva.metis.influence.Influence.horizon_loop0_loop0.body
  obtain ⟨b, hb, hbiff⟩ := is_complete_eq hacc
  have : b = true := hbiff.mpr hc
  subst this
  simp only [bind_tc_ok, hb, ↓reduceIte]

theorem horizon_body_exhausted {n : ℕ} (rounds : Slice Rel) (acc : Rel) (hacc : WF n acc)
    (r : Std.Usize) (hnc : ¬∀ v u, v < n → u < n → reads acc v u) (hr : r.val = rounds.val.length) :
    minerva.metis.influence.Influence.horizon_loop0_loop0.body rounds acc r = ok (done none) := by
  unfold minerva.metis.influence.Influence.horizon_loop0_loop0.body
  obtain ⟨b, hb, hbiff⟩ := is_complete_eq hacc
  have : b = false := by
    cases b with
    | true => exact absurd (hbiff.mp rfl) hnc
    | false => rfl
  subst this
  have heq : r = Slice.len rounds := by
    rw [UScalar.eq_equiv]; simp [Slice.len]; exact hr
  simp only [bind_tc_ok, hb, Bool.false_eq_true, ↓reduceIte, heq]

theorem horizon_body_step {n : ℕ} (rounds : Slice Rel) (hwf : ∀ R ∈ rounds.val, WF n R)
    (acc : Rel) (hacc : WF n acc) (r : Std.Usize) (hnc : ¬∀ v u, v < n → u < n → reads acc v u)
    (hr : r.val < rounds.val.length) :
    ∃ next : Rel, WF n next ∧
      (∀ u v, u < n → v < n → (reads next v u ↔ (denote acc ∘r denote rounds.val[r.val]) u v)) ∧
      ∃ r1 : Std.Usize, r1.val = r.val + 1 ∧
        minerva.metis.influence.Influence.horizon_loop0_loop0.body rounds acc r = ok (cont (next, r1)) := by
  unfold minerva.metis.influence.Influence.horizon_loop0_loop0.body
  obtain ⟨b, hb, hbiff⟩ := is_complete_eq hacc
  have : b = false := by
    cases b with
    | true => exact absurd (hbiff.mp rfl) hnc
    | false => rfl
  subst this
  have hne : ¬r = Slice.len rounds := by
    rw [UScalar.eq_equiv]; simp [Slice.len]; omega
  obtain ⟨x, hx, hxv⟩ := spec_imp_exists (Slice.index_usize_spec rounds r hr)
  have hxv' : x = rounds.val[r.val] := hxv
  have hxwf : WF n x := by rw [hxv']; exact hwf _ (List.getElem_mem hr)
  obtain ⟨C, hC, hCwf, hCreads⟩ := compose_wf hacc hxwf
  obtain ⟨r1, hr1, hr1v⟩ := spec_imp_exists (Std.Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac))
  refine ⟨C, hCwf, fun u v hu hv => ?_, r1, by simp [hr1v], ?_⟩
  · have key : reads C v u ↔ (denote acc ∘r denote x) u v := by
      have := hCreads ⟨u, hu⟩ ⟨v, hv⟩
      rw [this]
      constructor
      · rintro ⟨z, h1, h2⟩
        exact ⟨z.val, (edge_graphOf _ _ _ _).mp h1, (edge_graphOf _ _ _ _).mp h2⟩
      · rintro ⟨z, h1, h2⟩
        have hz : z < n := (hxwf.bounded v z h2).2
        exact ⟨⟨z, hz⟩, (edge_graphOf _ _ _ _).mpr h1, (edge_graphOf _ _ _ _).mpr h2⟩
    exact hxv' ▸ key
  · simp only [bind_tc_ok, hb, Bool.false_eq_true, ↓reduceIte, hne, hx]
    rw [hC]
    simp only [bind_tc_ok, hr1]

/-- The horizon loop returns the least complete prefix at or past the current round, or `none`
when no prefix of the declaration is complete. -/
theorem horizon_loop_spec {n : ℕ} (rounds : Slice Rel) (hwf : ∀ R ∈ rounds.val, WF n R)
    (acc : Rel) (hacc : WF n acc) (r : Std.Usize) (hr : r.val ≤ rounds.val.length)
    (hinv : ∀ u v, u < n → v < n → (reads acc v u ↔ denoteProduct (rounds.val.take r.val) u v))
    (hmiss : ∀ r', r' < r.val → ¬CompleteN n (denoteProduct (rounds.val.take r'))) :
    minerva.metis.influence.Influence.horizon_loop0_loop0 rounds acc r ⦃ out =>
      match out with
      | some h => h.val ≤ rounds.val.length ∧ CompleteN n (denoteProduct (rounds.val.take h.val)) ∧
          ∀ r', r' < h.val → ¬CompleteN n (denoteProduct (rounds.val.take r'))
      | none => ∀ r', r' ≤ rounds.val.length → ¬CompleteN n (denoteProduct (rounds.val.take r')) ⦄ := by
  unfold minerva.metis.influence.Influence.horizon_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (state : Rel × Std.Usize) => rounds.val.length - state.2.val)
    (inv := fun state => state.2.val ≤ rounds.val.length ∧ WF n state.1 ∧
      (∀ u v, u < n → v < n → (reads state.1 v u ↔ denoteProduct (rounds.val.take state.2.val) u v)) ∧
      ∀ r', r' < state.2.val → ¬CompleteN n (denoteProduct (rounds.val.take r')))
    (post := fun out => match out with
      | some h => h.val ≤ rounds.val.length ∧ CompleteN n (denoteProduct (rounds.val.take h.val)) ∧
          ∀ r', r' < h.val → ¬CompleteN n (denoteProduct (rounds.val.take r'))
      | none => ∀ r', r' ≤ rounds.val.length → ¬CompleteN n (denoteProduct (rounds.val.take r')))
    (body := fun state => minerva.metis.influence.Influence.horizon_loop0_loop0.body rounds state.1 state.2)
    (x := (acc, r))
  · intro state hInv
    rcases state with ⟨acc', r'⟩
    simp only at hInv
    obtain ⟨hr', hacc', hinv', hmiss'⟩ := hInv
    have hcomp : (∀ v u, v < n → u < n → reads acc' v u) ↔
        CompleteN n (denoteProduct (rounds.val.take r'.val)) := by
      constructor
      · intro h u v hu hv; exact (hinv' u v hu hv).mp (h v u hv hu)
      · intro h v u hv hu; exact (hinv' u v hu hv).mpr (h u v hu hv)
    by_cases hc : ∀ v u, v < n → u < n → reads acc' v u
    · rw [horizon_body_complete rounds acc' hacc' r' hc]
      simp only [spec_ok]
      exact ⟨hr', hcomp.mp hc, hmiss'⟩
    · by_cases hlt : r'.val < rounds.val.length
      · obtain ⟨next, hnext, hreads, r1, hr1, hbody⟩ :=
          horizon_body_step rounds hwf acc' hacc' r' hc hlt
        rw [hbody]
        simp only [spec_ok]
        refine ⟨⟨by omega, hnext, fun u v hu hv => ?_, fun q hq => ?_⟩, by omega⟩
        · rw [hreads u v hu hv, hr1, take_succ_of_lt _ hlt, denoteProduct_append]
          constructor
          · rintro ⟨z, h1, h2⟩
            have hz : z < n := (hacc'.bounded z u h1).1
            exact ⟨z, (hinv' u z hu hz).mp h1, (denoteProduct_singleton _ _ _).mpr h2⟩
          · rintro ⟨z, h1, h2⟩
            have h2' := (denoteProduct_singleton _ _ _).mp h2
            have hz : z < n := ((hwf _ (List.getElem_mem hlt)).bounded v z h2').2
            exact ⟨z, (hinv' u z hu hz).mpr h1, h2'⟩
        · rw [hr1] at hq
          by_cases hqr : q = r'.val
          · rw [hqr]; exact fun h => hc (hcomp.mpr h)
          · exact hmiss' q (by omega)
      · rw [horizon_body_exhausted rounds acc' hacc' r' hc (by omega)]
        simp only [spec_ok]
        intro q hq
        by_cases hqr : q = r'.val
        · rw [hqr]; exact fun h => hc (hcomp.mpr h)
        · exact hmiss' q (by omega)
  · exact ⟨hr, hacc, hinv, hmiss⟩

/-- The validation loop admits a declaration whose every round carries the station count and
then runs the search from the identity. -/
theorem horizon_check_spec {n : ℕ} (stations : Std.Usize) (hs : stations.val = n)
    (rounds : Slice Rel) (hwf : ∀ R ∈ rounds.val, WF n R) (acc : Rel) (hacc : WF n acc)
    (hIreads : ∀ u v, u < n → v < n → (reads acc v u ↔ denoteProduct (rounds.val.take 0) u v))
    (r : Std.Usize) (hr : r.val ≤ rounds.val.length) :
    minerva.metis.influence.Influence.horizon_loop0 stations rounds acc r ⦃ out =>
      match out with
      | some h => h.val ≤ rounds.val.length ∧ CompleteN n (denoteProduct (rounds.val.take h.val)) ∧
          ∀ r', r' < h.val → ¬CompleteN n (denoteProduct (rounds.val.take r'))
      | none => ∀ r', r' ≤ rounds.val.length → ¬CompleteN n (denoteProduct (rounds.val.take r')) ⦄ := by
  unfold minerva.metis.influence.Influence.horizon_loop0
  apply loop.spec_decr_nat
    (measure := fun (r : Std.Usize) => rounds.val.length - r.val)
    (inv := fun r => r.val ≤ rounds.val.length)
    (post := fun out => match out with
      | some h => h.val ≤ rounds.val.length ∧ CompleteN n (denoteProduct (rounds.val.take h.val)) ∧
          ∀ r', r' < h.val → ¬CompleteN n (denoteProduct (rounds.val.take r'))
      | none => ∀ r', r' ≤ rounds.val.length → ¬CompleteN n (denoteProduct (rounds.val.take r')))
    (body := fun r => minerva.metis.influence.Influence.horizon_loop0.body stations rounds acc r)
    (x := r)
  · intro r' hr'
    unfold minerva.metis.influence.Influence.horizon_loop0.body
    by_cases hlt : r'.val < rounds.val.length
    · have hlt' : r' < Slice.len rounds := by rw [usize_lt_iff]; simp [Slice.len]; omega
      simp only [hlt', ↓reduceIte]
      obtain ⟨x, hx, hxv⟩ := spec_imp_exists (Slice.index_usize_spec rounds r' hlt)
      have hxv' : x = rounds.val[r'.val] := hxv
      have hxwf : WF n x := by rw [hxv']; exact hwf _ (List.getElem_mem hlt)
      have heq : (x.stations != stations) = false := by
        simp only [bne_eq_false_iff_eq, UScalar.eq_equiv, hxwf.stations, hs]
      obtain ⟨r1, hr1, hr1v⟩ :=
        spec_imp_exists (Std.Usize.add_spec (x := r') (y := 1#usize) (by scalar_tac))
      simp only [bind_tc_ok, hx, heq, Bool.false_eq_true, ↓reduceIte, hr1, spec_ok]
      simp at hr1v
      exact ⟨by omega, by omega⟩
    · have hlt' : ¬r' < Slice.len rounds := by rw [usize_lt_iff]; simp [Slice.len]; omega
      simp only [hlt', ↓reduceIte]
      have hloop := horizon_loop_spec rounds hwf acc hacc 0#usize (by simp) hIreads
        (fun r' hr' => by simp at hr')
      obtain ⟨out, hout, hpost⟩ := spec_imp_exists hloop
      simp only [bind_tc_ok, hout, spec_ok]
      exact hpost
  · exact hr

/-- The generated `horizon` returns the least complete prefix of the declared rounds, or
`none` when no prefix is complete. -/
theorem horizon_eq {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) (rounds : Slice Rel) (hwf : ∀ R ∈ rounds.val, WF n R) :
    ∃ out : Option Std.Usize, minerva.metis.influence.Influence.horizon stations rounds = ok out ∧
      match out with
      | some h => h.val ≤ rounds.val.length ∧ CompleteN n (denoteProduct (rounds.val.take h.val)) ∧
          ∀ r', r' < h.val → ¬CompleteN n (denoteProduct (rounds.val.take r'))
      | none => ∀ r', r' ≤ rounds.val.length → ¬CompleteN n (denoteProduct (rounds.val.take r')) := by
  unfold minerva.metis.influence.Influence.horizon
  obtain ⟨I, hI, hIwf, hIreads⟩ := identity_wf hpos hle stations hs
  rw [hI]
  simp only [bind_tc_ok]
  have hcheck := horizon_check_spec stations hs rounds hwf I hIwf (fun u v hu hv => by
    rw [hIreads]; simp; exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hv⟩⟩) 0#usize (by simp)
  obtain ⟨out, hout, hpost⟩ := spec_imp_exists hcheck
  exact ⟨out, hout, hpost⟩

/-! ## Masked relations and words -/

/-- The relation of one firing of `i`, at the level of station numbers. -/
def maskedRel (R : Rel) (i : ℕ) : ℕ → ℕ → Prop := fun u v => (v = i ∧ reads R i u) ∨ (v ≠ i ∧ u = v)

/-- The word relation, at the level of station numbers. -/
def denoteWord (R : Rel) : List ℕ → ℕ → ℕ → Prop
  | [] => Eq
  | i :: w => maskedRel R i ∘r denoteWord R w

@[simp] theorem denoteWord_nil (R : Rel) : denoteWord R [] = Eq := rfl

@[simp] theorem denoteWord_cons (R : Rel) (i : ℕ) (w : List ℕ) :
    denoteWord R (i :: w) = maskedRel R i ∘r denoteWord R w := rfl

theorem denoteWord_append (R : Rel) (v w : List ℕ) :
    denoteWord R (v ++ w) = denoteWord R v ∘r denoteWord R w := by
  induction v with
  | nil => simp [Relation.eq_comp]
  | cons i v ih => simp [ih, Relation.comp_assoc]

theorem denoteWord_singleton (R : Rel) (i u v : ℕ) : denoteWord R [i] u v ↔ maskedRel R i u v := by
  simp [Relation.comp_eq]

/-- The generated `masked`: the target reads its row, every other station reads itself. -/
theorem masked_eq {n : ℕ} {R : Rel} (h : WF n R) (target : Std.Usize) (ht : target.val < n) :
    ∃ M : Rel, minerva.metis.influence.Influence.masked R target = ok (some M) ∧ WF n M ∧
      ∀ u v, u < n → v < n → (reads M v u ↔ maskedRel R target.val u v) := by
  unfold minerva.metis.influence.Influence.masked
  have hle := h.le
  have hge : ¬target >= R.stations := by
    simp only [ge_iff_le, UScalar.le_equiv, h.stations]; omega
  rw [if_neg hge]
  obtain ⟨I, hI, hIwf, hIreads⟩ := identity_wf h.pos h.le R.stations h.stations
  rw [hI]
  simp only [bind_tc_ok]
  obtain ⟨x, hx, hxa'⟩ := index_eq_arow R.rows target (by omega)
  have hxa : x = row R target.val := hxa'.trans (row_eq_arow R target.val).symm
  obtain ⟨a, ha, hav⟩ := spec_imp_exists (Array.update_spec I.rows target x (by simp; omega))
  simp only [bind_tc_ok, hx, ha, hav]
  have hrow : ∀ v, row { I with rows := I.rows.set target x } v =
      if v = target.val then row R target.val else row I v := by
    intro v
    show arow (I.rows.set target x) v = _
    rw [arow_set _ _ _ (by omega), hxa]; rfl
  have hreads : ∀ v u, reads { I with rows := I.rows.set target x } v u ↔
      (v = target.val ∧ reads R target.val u) ∨ (v ≠ target.val ∧ reads I v u) := by
    intro v u
    rw [reads_iff_testBit, hrow]
    by_cases hv : v = target.val
    · simp [hv, reads_iff_testBit]
    · simp [hv, reads_iff_testBit]
  refine ⟨_, rfl, ⟨by rw [hIwf.stations], h.pos, h.le, fun v hv => ?_, fun v u hr => ?_⟩,
    fun u v hu hv => ?_⟩
  · rw [hreads]
    by_cases hv' : v = target.val
    · left; exact ⟨hv', hv' ▸ h.self v hv⟩
    · right; exact ⟨hv', hIwf.self v hv⟩
  · rw [hreads] at hr
    rcases hr with ⟨rfl, hr⟩ | ⟨_, hr⟩
    · exact ⟨ht, (h.bounded _ _ hr).2⟩
    · exact hIwf.bounded v u hr
  · rw [hreads, hIreads]
    unfold maskedRel
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2.symm, hv⟩

theorem word_body_step {n : ℕ} (R : Rel) (hR : WF n R) (word : Slice Std.Usize)
    (hw : ∀ i ∈ word.val, i.val < n) (acc : Rel) (hacc : WF n acc) (k : Std.Usize)
    (hk : k.val < word.val.length) :
    ∃ next : Rel, WF n next ∧
      (∀ u v, u < n → v < n →
        (reads next v u ↔ (denote acc ∘r maskedRel R (word.val[k.val]).val) u v)) ∧
      ∃ k1 : Std.Usize, k1.val = k.val + 1 ∧
        minerva.metis.influence.Influence.word_loop.body R.stations R.rows word acc k =
          ok (cont (next, k1)) := by
  unfold minerva.metis.influence.Influence.word_loop.body
  have hlt : k < Slice.len word := by rw [usize_lt_iff]; simp [Slice.len]; omega
  simp only [hlt, ↓reduceIte]
  obtain ⟨i, hi, hiv⟩ := spec_imp_exists (Slice.index_usize_spec word k hk)
  have hiv' : i = word.val[k.val] := hiv
  have hin : i.val < n := by rw [hiv']; exact hw _ (List.getElem_mem hk)
  have hself : ({ stations := R.stations, rows := R.rows } : Rel) = R := rfl
  rw [hself]
  obtain ⟨M, hM, hMwf, hMreads⟩ := masked_eq hR i hin
  obtain ⟨C, hC, hCwf, hCreads⟩ := compose_wf hacc hMwf
  obtain ⟨k1, hk1, hk1v⟩ := spec_imp_exists (Std.Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
  refine ⟨C, hCwf, fun u v hu hv => ?_, k1, by simp [hk1v], ?_⟩
  · have key : reads C v u ↔ (denote acc ∘r maskedRel R i.val) u v := by
      have := hCreads ⟨u, hu⟩ ⟨v, hv⟩
      rw [this]
      constructor
      · rintro ⟨z, h1, h2⟩
        exact ⟨z.val, (edge_graphOf _ _ _ _).mp h1,
          (hMreads z.val v z.2 hv).mp ((edge_graphOf _ _ _ _).mp h2)⟩
      · rintro ⟨z, h1, h2⟩
        have hz : z < n := (hacc.bounded z u h1).1
        exact ⟨⟨z, hz⟩, (edge_graphOf _ _ _ _).mpr h1,
          (edge_graphOf _ _ _ _).mpr ((hMreads z v hz hv).mpr h2)⟩
    exact hiv' ▸ key
  · simp only [bind_tc_ok, hi]
    rw [hM]
    simp only [bind_tc_ok]
    rw [hC]
    simp only [bind_tc_ok, hk1]

theorem word_body_done (R : Rel) (word : Slice Std.Usize) (acc : Rel) (k : Std.Usize)
    (hk : word.val.length ≤ k.val) :
    minerva.metis.influence.Influence.word_loop.body R.stations R.rows word acc k =
      ok (done (some acc)) := by
  unfold minerva.metis.influence.Influence.word_loop.body
  have hlt : ¬k < Slice.len word := by rw [usize_lt_iff]; simp [Slice.len]; omega
  simp only [hlt, ↓reduceIte]

theorem word_loop_spec {n : ℕ} (R : Rel) (hR : WF n R) (word : Slice Std.Usize)
    (hw : ∀ i ∈ word.val, i.val < n) (acc : Rel) (hacc : WF n acc) (k : Std.Usize)
    (hk : k.val ≤ word.val.length)
    (hinv : ∀ u v, u < n → v < n →
      (reads acc v u ↔ denoteWord R ((word.val.take k.val).map UScalar.val) u v)) :
    minerva.metis.influence.Influence.word_loop R.stations R.rows word acc k ⦃ out =>
      ∃ Wd : Rel, out = some Wd ∧ WF n Wd ∧
        ∀ u v, u < n → v < n → (reads Wd v u ↔ denoteWord R (word.val.map UScalar.val) u v) ⦄ := by
  unfold minerva.metis.influence.Influence.word_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Rel × Std.Usize) => word.val.length - state.2.val)
    (inv := fun state => state.2.val ≤ word.val.length ∧ WF n state.1 ∧
      ∀ u v, u < n → v < n →
        (reads state.1 v u ↔ denoteWord R ((word.val.take state.2.val).map UScalar.val) u v))
    (post := fun out => ∃ Wd : Rel, out = some Wd ∧ WF n Wd ∧
      ∀ u v, u < n → v < n → (reads Wd v u ↔ denoteWord R (word.val.map UScalar.val) u v))
    (body := fun state =>
      minerva.metis.influence.Influence.word_loop.body R.stations R.rows word state.1 state.2)
    (x := (acc, k))
  · intro state hInv
    rcases state with ⟨acc', k'⟩
    simp only at hInv
    obtain ⟨hk', hacc', hinv'⟩ := hInv
    by_cases hlt : k'.val < word.val.length
    · obtain ⟨next, hnext, hreads, k1, hk1, hbody⟩ := word_body_step R hR word hw acc' hacc' k' hlt
      rw [hbody]
      simp only [spec_ok]
      refine ⟨⟨by omega, hnext, fun u v hu hv => ?_⟩, by omega⟩
      rw [hreads u v hu hv, hk1, take_succ_of_lt _ hlt, List.map_append, List.map_singleton,
        denoteWord_append]
      constructor
      · rintro ⟨z, h1, h2⟩
        have hz : z < n := (hacc'.bounded z u h1).1
        exact ⟨z, (hinv' u z hu hz).mp h1, (denoteWord_singleton _ _ _ _).mpr h2⟩
      · rintro ⟨z, h1, h2⟩
        have h2' := (denoteWord_singleton _ _ _ _).mp h2
        have hz : z < n := by
          rcases h2' with ⟨_, hr⟩ | ⟨_, hzv⟩
          · exact (hR.bounded _ _ hr).2
          · rw [hzv]; exact hv
        exact ⟨z, (hinv' u z hu hz).mpr h1, h2'⟩
    · rw [word_body_done R word acc' k' (by omega)]
      simp only [spec_ok]
      refine ⟨acc', rfl, hacc', fun u v hu hv => ?_⟩
      have : word.val.take k'.val = word.val := List.take_of_length_le (by omega)
      rw [hinv' u v hu hv, this]
  · exact ⟨hk, hacc, hinv⟩

/-- The generated `word` denotes the word relation of the firing order. -/
theorem word_eq {n : ℕ} {R : Rel} (hR : WF n R) (word : Slice Std.Usize)
    (hw : ∀ i ∈ word.val, i.val < n) :
    ∃ Wd : Rel, minerva.metis.influence.Influence.word R word = ok (some Wd) ∧ WF n Wd ∧
      ∀ u v, u < n → v < n → (reads Wd v u ↔ denoteWord R (word.val.map UScalar.val) u v) := by
  unfold minerva.metis.influence.Influence.word
  obtain ⟨I, hI, hIwf, hIreads⟩ := identity_wf hR.pos hR.le R.stations hR.stations
  rw [hI]
  simp only [bind_tc_ok]
  have hloop := word_loop_spec R hR word hw I hIwf 0#usize (by simp) (fun u v hu hv => by
    rw [hIreads]; simp; exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hv⟩⟩)
  obtain ⟨out, hout, Wd, rfl, hWd, hreads⟩ := spec_imp_exists hloop
  exact ⟨Wd, hout, hWd, hreads⟩

/-! ## The bridge to the semantic layer -/

/-- The graphs a well-formed declaration denotes. -/
def graphsOf {n : ℕ} : (L : List Rel) → (∀ R ∈ L, WF n R) → List (Graph (Fin n))
  | [], _ => []
  | R :: Rs, h =>
    graphOf R (h R List.mem_cons_self) :: graphsOf Rs fun T hT => h T (List.mem_cons_of_mem R hT)

theorem graphsOf_take {n : ℕ} (L : List Rel) (h : ∀ R ∈ L, WF n R) (r : ℕ) :
    graphsOf (L.take r) (fun R hR => h R (List.mem_of_mem_take hR)) = (graphsOf L h).take r := by
  induction L generalizing r with
  | nil => simp [graphsOf]
  | cons R Rs ih =>
    cases r with
    | zero => simp [graphsOf]
    | succ r => simp only [List.take_succ_cons, graphsOf, List.cons.injEq, true_and]; exact ih _ r

/-- The temporal product of the denoted graphs is the number-level product. -/
theorem product_graphsOf {n : ℕ} (L : List Rel) (h : ∀ R ∈ L, WF n R) (u v : Fin n) :
    MinervaOrder.TemporalExchange.product (graphsOf L h) u v ↔ denoteProduct L u.val v.val := by
  induction L generalizing u with
  | nil => simp [graphsOf, Fin.ext_iff]
  | cons R Rs ih =>
    simp only [graphsOf, product_cons, denoteProduct_cons]
    constructor
    · rintro ⟨z, h1, h2⟩
      exact ⟨z.val, (edge_graphOf _ _ _ _).mp h1, (ih _ z).mp h2⟩
    · rintro ⟨z, h1, h2⟩
      have hz : z < n := ((h R List.mem_cons_self).bounded z u.val h1).1
      exact ⟨⟨z, hz⟩, (edge_graphOf _ _ _ _).mpr h1, (ih _ ⟨z, hz⟩).mpr h2⟩

theorem complete_graphsOf {n : ℕ} (L : List Rel) (h : ∀ R ∈ L, WF n R) :
    Complete (MinervaOrder.TemporalExchange.product (graphsOf L h)) ↔ CompleteN n (denoteProduct L) := by
  constructor
  · intro hc u v hu hv
    exact (product_graphsOf L h ⟨u, hu⟩ ⟨v, hv⟩).mp (hc _ _)
  · intro hc u v
    exact (product_graphsOf L h u v).mpr (hc u.val v.val u.2 v.2)

/-- The word relation of the denoted graph is the number-level word relation. -/
theorem wordRel_graphOf {n : ℕ} (R : Rel) (h : WF n R) (w : List (Fin n)) (u v : Fin n) :
    wordRel (graphOf R h) w u v ↔ denoteWord R (w.map Fin.val) u.val v.val := by
  induction w generalizing u with
  | nil => simp [Fin.ext_iff]
  | cons i w ih =>
    simp only [wordRel_cons, List.map_cons, denoteWord_cons]
    constructor
    · rintro ⟨z, h1, h2⟩
      refine ⟨z.val, ?_, (ih z).mp h2⟩
      rcases h1 with ⟨rfl, he⟩ | ⟨hne, rfl⟩
      · exact Or.inl ⟨rfl, (edge_graphOf _ _ _ _).mp he⟩
      · exact Or.inr ⟨fun heq => hne (Fin.ext heq), rfl⟩
    · rintro ⟨z, h1, h2⟩
      have hz : z < n := by
        rcases h1 with ⟨hzi, _⟩ | ⟨_, hzu⟩
        · rw [hzi]; exact i.2
        · rw [← hzu]; exact u.2
      refine ⟨⟨z, hz⟩, ?_, (ih ⟨z, hz⟩).mpr h2⟩
      rcases h1 with ⟨hzi, hr⟩ | ⟨hne, hzu⟩
      · exact Or.inl ⟨Fin.ext hzi, (edge_graphOf _ _ _ _).mpr hr⟩
      · exact Or.inr ⟨fun heq => hne (congrArg Fin.val heq), Fin.ext hzu⟩

/-- Every seed agrees after the first `r` declared rounds, for every covering schedule. -/
def AgreesBy (S : Type*) [SemilatticeSup S] {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (Gs : List (Graph ι)) (r : ℕ) : Prop :=
  ∀ (x : ι → S) (sched : Schedule ι), graphs sched = Gs.take r → Covering sched → Agrees sched x

theorem agreesBy_iff {S : Type*} [SemilatticeSup S] {ι : Type*} [DecidableEq ι] [Fintype ι]
    [Nonempty ι] (hnt : ∃ b c : S, b < c) (Gs : List (Graph ι)) (r : ℕ) :
    AgreesBy S Gs r ↔ Complete (MinervaOrder.TemporalExchange.product (Gs.take r)) :=
  agree_iff_complete (Gs.take r) hnt

theorem completeN_take_iff {n : ℕ} (L : List Rel) (h : ∀ R ∈ L, WF n R) (r : ℕ) :
    CompleteN n (denoteProduct (L.take r)) ↔
      Complete (MinervaOrder.TemporalExchange.product ((graphsOf L h).take r)) := by
  rw [← graphsOf_take L h r, complete_graphsOf]

/-- The generated `horizon` is the exact worst-case agreement time of the declared sequence,
for every join-semilattice with a strict pair: `some r` means every seed agrees after the first
`r` rounds under every covering schedule and some seed does not after any fewer; `none` means no
prefix of the declaration agrees. -/
theorem horizon_agreement {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) (rounds : Slice Rel) (hwf : ∀ R ∈ rounds.val, WF n R)
    (S : Type*) [SemilatticeSup S] (hnt : ∃ b c : S, b < c) :
    haveI : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    ∃ out : Option Std.Usize, minerva.metis.influence.Influence.horizon stations rounds = ok out ∧
      match out with
      | some h => h.val ≤ rounds.val.length ∧ AgreesBy S (graphsOf rounds.val hwf) h.val ∧
          ∀ r', r' < h.val → ¬AgreesBy S (graphsOf rounds.val hwf) r'
      | none => ∀ r', r' ≤ rounds.val.length → ¬AgreesBy S (graphsOf rounds.val hwf) r' := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  obtain ⟨out, hout, hpost⟩ := horizon_eq hpos hle stations hs rounds hwf
  refine ⟨out, hout, ?_⟩
  cases out with
  | some h =>
    obtain ⟨hlen, hc, hmiss⟩ := hpost
    refine ⟨hlen, ?_, fun r' hr' => ?_⟩
    · rw [agreesBy_iff hnt, ← completeN_take_iff]; exact hc
    · rw [agreesBy_iff hnt, ← completeN_take_iff]; exact hmiss r' hr'
  | none =>
    intro r' hr'
    rw [agreesBy_iff hnt, ← completeN_take_iff]
    exact hpost r' hr'

/-- The generated `product` decides agreement: every seed agrees after the declared rounds under
every covering schedule exactly when the generated `is_complete` answers `true` on the generated
product. -/
theorem product_complete_iff {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) (rounds : Slice Rel) (hwf : ∀ R ∈ rounds.val, WF n R)
    (S : Type*) [SemilatticeSup S] (hnt : ∃ b c : S, b < c) :
    haveI : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    ∃ P : Rel, ∃ b : Bool, minerva.metis.influence.Influence.product stations rounds = ok (some P) ∧
      minerva.metis.influence.Influence.is_complete P = ok b ∧
      (b = true ↔ AgreesBy S (graphsOf rounds.val hwf) rounds.val.length) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  obtain ⟨P, hP, hPwf, hreads⟩ := product_eq hpos hle stations hs rounds hwf
  obtain ⟨b, hb, hbiff⟩ := is_complete_eq hPwf
  refine ⟨P, b, hP, hb, ?_⟩
  rw [hbiff, agreesBy_iff hnt, ← completeN_take_iff, List.take_length]
  constructor
  · intro hall u v hu hv; exact (hreads u v hu hv).mp (hall v u hv hu)
  · intro hall v u hv hu; exact (hreads u v hu hv).mpr (hall u v hu hv)

/-- The generated `word` denotes the schedule-specific relation of one round: the exact
ancestry of its endpoint under that firing order. -/
theorem word_wordRel {n : ℕ} {R : Rel} (hR : WF n R) (word : Slice Std.Usize)
    (hw : ∀ i ∈ word.val, i.val < n) :
    ∃ Wd : Rel, minerva.metis.influence.Influence.word R word = ok (some Wd) ∧ WF n Wd ∧
      ∀ u v : Fin n, reads Wd v u ↔
        wordRel (graphOf R hR) (word.val.pmap (fun i hi => (⟨i.val, hi⟩ : Fin n)) hw) u v := by
  obtain ⟨Wd, hWd, hwf, hreads⟩ := word_eq hR word hw
  refine ⟨Wd, hWd, hwf, fun u v => ?_⟩
  rw [hreads u.val v.val u.2 v.2, wordRel_graphOf]
  have : (word.val.pmap (fun i hi => (⟨i.val, hi⟩ : Fin n)) hw).map Fin.val = word.val.map UScalar.val := by
    rw [List.map_pmap]; simp
  rw [this]

/-! ## Axiom footprints -/

/-- info: 'Influence.rows_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.rows_length

/-- info: 'Influence.row_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.row_eq

/-- info: 'Influence.row_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.row_of_ge

/-- info: 'Influence.edge_graphOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.edge_graphOf

/-- info: 'Influence.u64_max_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.u64_max_val

/-- info: 'Influence.u64_size' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Influence.u64_size

/-- info: 'Influence.testBit_of_lt_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.testBit_of_lt_two_pow

/-- info: 'Influence.mask_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.mask_eq

/-- info: 'Influence.mask_testBit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.mask_testBit

/-- info: 'Influence.shift_one_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.shift_one_val

/-- info: 'Influence.Declared.shift_one_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.shift_one_val

/-- info: 'Influence.index_eq_arow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.index_eq_arow

/-- info: 'Influence.row_eq_arow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.row_eq_arow

/-- info: 'Influence.arow_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.arow_set

/-- info: 'Influence.arow_repeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.arow_repeat

/-- info: 'Influence.arow_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.arow_of_ge

/-- info: 'Influence.usize_lt_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Influence.usize_lt_iff

/-- info: 'Influence.fold_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.fold_loop_spec

/-- info: 'Influence.identity_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.identity_body_step

/-- info: 'Influence.identity_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.identity_body_done

/-- info: 'Influence.identity_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.identity_loop_spec

/-- info: 'Influence.identity_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.identity_eq

/-- info: 'Influence.reads_iff_testBit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.reads_iff_testBit

/-- info: 'Influence.testBit_two_pow'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Influence.testBit_two_pow'

/-- info: 'Influence.identity_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.identity_wf

/-- info: 'Influence.complete_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.complete_body_step

/-- info: 'Influence.complete_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.complete_body_done

/-- info: 'Influence.complete_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.complete_loop_spec

/-- info: 'Influence.row_eq_mask_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.row_eq_mask_iff

/-- info: 'Influence.is_complete_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.is_complete_eq

/-- info: 'Influence.compose_inner_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.compose_inner_body_step

/-- info: 'Influence.compose_inner_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.compose_inner_body_done

/-- info: 'Influence.compose_inner_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.compose_inner_spec

/-- info: 'Influence.compose_outer_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.compose_outer_body_step

/-- info: 'Influence.compose_outer_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.compose_outer_body_done

/-- info: 'Influence.compose_outer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.compose_outer_spec

/-- info: 'Influence.compose_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.compose_eq

/-- info: 'Influence.compose_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.compose_wf

/-- info: 'Influence.denoteProduct_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.denoteProduct_nil

/-- info: 'Influence.denoteProduct_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.denoteProduct_cons

/-- info: 'Influence.denoteProduct_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.denoteProduct_append

/-- info: 'Influence.denoteProduct_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.denoteProduct_singleton

/-- info: 'Influence.take_succ_of_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Influence.take_succ_of_lt

/-- info: 'Influence.product_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.product_body_step

/-- info: 'Influence.product_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.product_body_done

/-- info: 'Influence.product_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.product_loop_spec

/-- info: 'Influence.product_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.product_eq

/-- info: 'Influence.horizon_body_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.horizon_body_complete

/-- info: 'Influence.horizon_body_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.horizon_body_exhausted

/-- info: 'Influence.horizon_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.horizon_body_step

/-- info: 'Influence.horizon_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.horizon_loop_spec

/-- info: 'Influence.horizon_check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.horizon_check_spec

/-- info: 'Influence.horizon_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.horizon_eq

/-- info: 'Influence.denoteWord_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.denoteWord_nil

/-- info: 'Influence.denoteWord_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.denoteWord_cons

/-- info: 'Influence.denoteWord_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.denoteWord_append

/-- info: 'Influence.denoteWord_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.denoteWord_singleton

/-- info: 'Influence.masked_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.masked_eq

/-- info: 'Influence.word_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.word_body_step

/-- info: 'Influence.word_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.word_body_done

/-- info: 'Influence.word_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.word_loop_spec

/-- info: 'Influence.word_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.word_eq

/-- info: 'Influence.graphsOf_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.graphsOf_take

/-- info: 'Influence.product_graphsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.product_graphsOf

/-- info: 'Influence.complete_graphsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.complete_graphsOf

/-- info: 'Influence.wordRel_graphOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.wordRel_graphOf

/-- info: 'Influence.agreesBy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.agreesBy_iff

/-- info: 'Influence.completeN_take_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.completeN_take_iff

/-- info: 'Influence.horizon_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.horizon_agreement

/-- info: 'Influence.product_complete_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.product_complete_iff

/-- info: 'Influence.word_wordRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.word_wordRel

end Influence

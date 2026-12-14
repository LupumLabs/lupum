import Cubical.ReachBack
import Cubical.ReachWitnessPure

/-! # Witness runs in the reach module

`@[step]` triples for the generated `table.reach.height`, `hop`, `trace` and `witness`, and
`witness_sound`, `witness_complete` and `witness_total`, the statements against the denoted
system.

* `table.reach.height_spec`: `some n` with `n` the coordinate sum, else the sum exceeds
  `usize`. Total.
* `table.reach.hop_spec` (needs `Admitted`): `some (i, d)` gives `i < K`, `v` legal, `Earlier`
  at `i` on the guide, and `d = v - e_i`; `none` gives `v` not legal or `Earlier` nowhere.
* `table.reach.trace_spec` (needs `Admitted`, `total` the coordinate sum of `start`, at most
  the buffer length): `some n` gives `n = total` and a run to `start` in the first `total`
  cells; with the reach table as guide, `some` exactly when `start` is reached.
* `table.reach.witness_spec`: total. `Ok` exactly on admitted inputs with a guide of `size`
  cells, `c < size`, and a buffer of at least the coordinate sum; then as `trace`.

The invariant of the `trace` loop (`TraceInv`, in `Cubical.ReachWitnessPure`): while alive,
`v` has coordinate sum `k` and the letters in cells `k` to `total` replay from `v` to `start`
(any run to `v` followed by them is a run to `start`); with the reach table as guide, if
`start` is reached then the walk is alive and `v` is reached. Dead branches: the `Overflow`
refusal of `witness`, `k - 1 ≥ run.len` in `trace`, and `lower` refusing in `hop` after
`back` answered. On `Ok none` the cells written before the walk failed stay written; on
`Err` the buffer is unchanged. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-! ## `height` -/

/-- The loop of `height`: the running sum, or a flag that the full sum exceeds `usize`. -/
@[local step]
theorem table.reach.height_loop_spec {K : Usize} (v : Array Usize K) :
    table.reach.height_loop v 0#usize true 0#usize ⦃ r =>
      (r.2 = true → r.1.val = ∑ i, vert v i) ∧ (r.2 = false → Usize.max < ∑ i, vert v i) ⦄ := by
  unfold table.reach.height_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Usize × Bool × Usize) => K.val - st.2.2.val)
    (inv := fun (st : Usize × Bool × Usize) => st.2.2.val ≤ K.val ∧
      (st.2.1 = true → st.1.val = ∑ j ∈ Finset.range st.2.2.val, coord v j) ∧
      (st.2.1 = false → Usize.max < ∑ i, vert v i))
    (post := fun (r : Usize × Bool) =>
      (r.2 = true → r.1.val = ∑ i, vert v i) ∧ (r.2 = false → Usize.max < ∑ i, vert v i))
    (body := fun (sum1, fits1, i1) => table.reach.height_loop.body v sum1 fits1 i1)
    (x := (0#usize, true, 0#usize))
  · rintro ⟨sum, fits, i⟩ ⟨hi, ht, hf⟩
    simp only at hi ht hf
    unfold table.reach.height_loop.body
    step* +splitIte
    · have hik : i.val < K.val := by scalar_tac
      have hv : i1.val = coord v i.val := by rw [i1_post, getElem_coord]
      have hsum := ht ‹fits = true›
      rcases o with _ | next <;> simp only at o_post ⊢
      · step*
        refine ⟨by scalar_tac, by simp, fun _ => ?_, by scalar_tac⟩
        have hmono : ∑ j ∈ Finset.range (i.val + 1), coord v j ≤
            ∑ j ∈ Finset.range K.val, coord v j :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
        rw [Finset.sum_range_succ, ← hsum, ← hv] at hmono
        rw [sum_vert]
        omega
      · step*
        refine ⟨by scalar_tac, fun _ => ?_, by simp, by scalar_tac⟩
        rw [i2_post, Finset.sum_range_succ, ← hsum, o_post.2.1, hv]
    · have hiK : i.val = K.val := by scalar_tac
      exact ⟨fun h => by rw [ht h, hiK, sum_vert], hf⟩
  · simp

/-- `height v` is the coordinate sum of `v`, or `none` when it exceeds `usize`. -/
@[step]
theorem table.reach.height_spec {K : Usize} (v : Array Usize K) :
    table.reach.height v ⦃ o => match o with
      | some n => n.val = ∑ i, vert v i
      | none => Usize.max < ∑ i, vert v i ⦄ := by
  unfold table.reach.height
  step*

/-! ## `hop` -/

/-- `hop v`: the axis `i` of `back` on the guide and `d = v - e_i` when `v` is legal; `none`
when `v` is not legal or no axis has `Earlier`. Precondition: `Admitted`. -/
@[step]
theorem table.reach.hop_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (guide : Slice Bool) (v : Array Usize K) (h : Admitted extent marks) :
    table.reach.hop extent marks guide v ⦃ o => match o with
      | some (i, d) => ∃ hi : i.val < K.val, (denote extent marks).legal (vert v) ∧
          Earlier extent guide (vert v) ⟨i.val, hi⟩ ∧ vert d = down (vert v) {⟨i.val, hi⟩}
      | none => ¬ (denote extent marks).legal (vert v) ∨
          ∀ i : Fin K.val, ¬ Earlier extent guide (vert v) i ⦄ := by
  have hK := h.1
  have hsz := h.2.1
  unfold table.reach.hop
  step as ⟨b, hb⟩
  by_cases hl : (denote extent marks).legal (vert v)
  · simp only [hb.mpr hl, ↓reduceIte]
    have hin : InBox extent (vert v) := hl.1
    step as ⟨o, ho⟩
    rcases o with _ | j <;> simp only at ho ⊢
    · exact Or.inr ho
    · obtain ⟨hj, he, _⟩ := ho
      step as ⟨m, hm⟩
      have hm' : m.val = 2 ^ j.val := by rw [hm, if_pos (by omega)]
      have hax : axes K m = {⟨j.val, hj⟩} := axes_single hm'
      have hlt : m.val < 2 ^ K.val := by rw [hm']; exact Nat.pow_lt_pow_right (by norm_num) hj
      step as ⟨o1, ho1⟩
      rcases o1 with _ | d <;> simp only at ho1 ⊢
      · exact absurd ⟨hlt, by rw [hax]; simpa using he.1⟩ ho1
      · obtain ⟨_, _, hd⟩ := ho1
        rw [hax] at hd
        exact ⟨hj, hl, he, hd⟩
  · have hbf : b = false := by
      cases b
      · rfl
      · exact absurd (hb.mp rfl) hl
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact Or.inl hl

/-! ## `trace` -/

/-- With the reach table as guide, `Earlier` at `i` means the predecessor is reached. -/
theorem reached_of_earlier {K : Usize} {extent : Array Usize K} {marks guide : Slice Bool}
    (ht : IsTable extent marks guide) {x : Fin K.val → ℕ} (hx : InBox extent x)
    {i : Fin K.val} (he : Earlier extent guide x i) :
    Reached (denote extent marks) (down x {i}) :=
  (ht.2 _ (inBox_down hx _)).mp he.2.2

/-- With the reach table as guide, a reached vector other than the origin has `Earlier`. -/
theorem earlier_of_reached {K : Usize} {extent : Array Usize K} {marks guide : Slice Bool}
    (ht : IsTable extent marks guide) {x : Fin K.val → ℕ}
    (hr : Reached (denote extent marks) x) (hx : x ≠ 0) : ∃ i, Earlier extent guide x i := by
  obtain ⟨i, hi, hri⟩ := reached_pred hr hx
  have hin : InBox extent (down x {i}) := (legal_of_reached hri).1
  exact ⟨i, hi, ht.1 ▸ pos_lt_size hin, (ht.2 _ hin).mpr hri⟩

/-- The loop of `trace`: `TraceInv` while alive, and with the reach table as guide, alive at
a reached vertex whenever `start` is reached. -/
theorem table.reach.trace_loop_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (guide : Slice Bool) (start : Array Usize K) (total : Usize) (run : Slice U8)
    (ha : Admitted extent marks) (htot : total.val = ∑ i, vert start i)
    (hrun : total.val ≤ run.val.length) :
    table.reach.trace_loop extent marks guide run start true total ⦃ r =>
      r.1.val.length = run.val.length ∧
      (r.2.2 = true → TraceInv (denote extent marks) (vert start) total.val
        (r.1.val.map (fun b => b.val)) (vert r.2.1) 0) ∧
      (IsTable extent marks guide → Reached (denote extent marks) (vert start) →
        r.2.2 = true ∧ Reached (denote extent marks) (vert r.2.1)) ⦄ := by
  unfold table.reach.trace_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Slice U8 × Array Usize K × Bool × Usize) => st.2.2.2.val)
    (inv := fun (st : Slice U8 × Array Usize K × Bool × Usize) => st.2.2.2.val ≤ total.val ∧
      st.1.val.length = run.val.length ∧
      (st.2.2.1 = true → TraceInv (denote extent marks) (vert start) total.val
        (st.1.val.map (fun b => b.val)) (vert st.2.1) st.2.2.2.val) ∧
      (IsTable extent marks guide → Reached (denote extent marks) (vert start) →
        st.2.2.1 = true ∧ Reached (denote extent marks) (vert st.2.1)))
    (post := fun (r : Slice U8 × Array Usize K × Bool) =>
      r.1.val.length = run.val.length ∧
      (r.2.2 = true → TraceInv (denote extent marks) (vert start) total.val
        (r.1.val.map (fun b => b.val)) (vert r.2.1) 0) ∧
      (IsTable extent marks guide → Reached (denote extent marks) (vert start) →
        r.2.2 = true ∧ Reached (denote extent marks) (vert r.2.1)))
    (body := fun (run1, v1, alive1, k1) =>
      table.reach.trace_loop.body extent marks guide run1 v1 alive1 k1)
    (x := (run, start, true, total))
  · rintro ⟨run1, v, alive, k⟩ ⟨hk, hlen, hinv, hcomp⟩
    simp only at hk hlen hinv hcomp
    unfold table.reach.trace_loop.body
    by_cases hk0 : k > 0#usize
    · simp only [hk0, ↓reduceIte]
      cases alive
      · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨hlen, fun h => absurd h (by simp), fun ht hr => absurd (hcomp ht hr).1 (by simp)⟩
      · simp only [↓reduceIte]
        have hinv' := hinv rfl
        step as ⟨k1, hk1⟩
        step as ⟨o, ho⟩
        rcases o with _ | ⟨i, d⟩ <;> simp only at ho ⊢
        · refine ⟨by scalar_tac, hlen, fun h => absurd h (by simp), fun ht hr => ?_,
            by scalar_tac⟩
          exfalso
          obtain ⟨_, hrv⟩ := hcomp ht hr
          have hv0 : vert v ≠ 0 := by
            intro h0
            have h1 := hinv'.1
            rw [h0] at h1
            simp only [Pi.zero_apply, Finset.sum_const_zero] at h1
            scalar_tac
          rcases ho with ho | ho
          · exact ho (legal_of_reached hrv)
          · obtain ⟨j, hj⟩ := earlier_of_reached ht hrv hv0
            exact ho j hj
        · obtain ⟨hi, hl, he, hd⟩ := ho
          have hk1lt : k1 < run1.len := by scalar_tac
          simp only [hk1lt, ↓reduceIte]
          step as ⟨i2, hi2⟩
          step as ⟨s, hs⟩
          refine ⟨by scalar_tac, ?_, fun _ => ?_, fun ht hr => ?_, by scalar_tac⟩
          · rw [hs]
            simp [hlen]
          · have hkk : k.val = k1.val + 1 := by scalar_tac
            rw [hkk] at hinv'
            have := traceInv_step (i := ⟨i.val, hi⟩) hinv' (by omega) hl he.1
              (by simp; omega)
            rw [hd]
            convert this using 2
            rw [hs]
            have h256 : i.val < 256 := by have := ha.1; omega
            simp [List.map_set, hi2, Nat.mod_eq_of_lt h256]
          · rw [hd]
            exact reached_of_earlier ht hl.1 he
    · simp only [hk0, ↓reduceIte, WP.spec_ok]
      have h0 : k.val = 0 := by scalar_tac
      exact ⟨hlen, fun h => h0 ▸ hinv h, hcomp⟩
  · refine ⟨le_refl _, rfl, fun _ => ?_, fun _ hr => ⟨rfl, hr⟩⟩
    rw [htot]
    exact traceInv_start _ _ _

/-- `trace` from `start`, of coordinate sum `total`: `some n` gives `n = total` and a run to
`start` in the first `total` cells, for any guide; with the reach table as guide, `some`
exactly when `start` is reached. Precondition: `Admitted`, `total` at most the buffer. -/
@[step]
theorem table.reach.trace_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (guide : Slice Bool) (start : Array Usize K) (total : Usize) (run : Slice U8)
    (ha : Admitted extent marks) (htot : total.val = ∑ i, vert start i)
    (hrun : total.val ≤ run.val.length) :
    table.reach.trace extent marks guide start total run ⦃ r =>
      r.2.val.length = run.val.length ∧
      (∀ n, r.1 = some n → n = total ∧ ∃ w : List (Fin K.val), w.length = total.val ∧
        (r.2.val.take total.val).map (fun b => b.val) = w.map (fun i => i.val) ∧
        IsRun (denote extent marks) w ∧ vec w = vert start) ∧
      (IsTable extent marks guide →
        (r.1.isSome ↔ Reached (denote extent marks) (vert start))) ⦄ := by
  unfold table.reach.trace
  have hloop := table.reach.trace_loop_spec extent marks guide start total run ha htot hrun
  step
  have hlen := run1_post1
  have hinv := run1_post2
  have hcomp := run1_post3
  cases alive
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨hlen, fun n h => absurd h (by simp), fun ht => ?_⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun hr => absurd (hcomp ht hr).1 (by simp)
  · simp only [↓reduceIte]
    step as ⟨b, hb⟩
    by_cases hl : (denote extent marks).legal (vert v)
    · simp only [hb.mpr hl, ↓reduceIte, WP.spec_ok]
      obtain ⟨w, hw, hcw, hrw, hvw⟩ := traceInv_done (hinv rfl) hl
      have hsome : ∃ w : List (Fin K.val), w.length = total.val ∧
          (run1.val.take total.val).map (fun b => b.val) = w.map (fun i => i.val) ∧
          IsRun (denote extent marks) w ∧ vec w = vert start :=
        ⟨w, hw, by rw [List.map_take]; exact hcw, hrw, hvw⟩
      refine ⟨hlen, fun n h => ⟨(Option.some.inj h).symm, hsome⟩, fun _ => ?_⟩
      simp only [Option.isSome_some, true_iff]
      exact ⟨w, hrw, hvw⟩
    · have hbf : b = false := by
        cases b
        · rfl
        · exact absurd (hb.mp rfl) hl
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨hlen, fun n h => absurd h (by simp), fun ht => ?_⟩
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun hr => hl (legal_of_reached (hcomp ht hr).2)

/-! ## `witness` -/

/-- `witness` is total. `Ok` exactly on admitted inputs with a guide of `size` cells,
`c < size` and a buffer of at least the coordinate sum `n` of the vertex of `c`; then
`some n` gives a run to that vertex in the first `n` cells, for any guide, and with the reach
table as guide `some` exactly when the vertex is reached. On `Err` the buffer is unchanged. -/
@[step]
theorem table.reach.witness_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (guide : Slice Bool) (c : Usize) (run : Slice U8) :
    table.reach.witness extent marks guide c run ⦃ r =>
      r.2.val.length = run.val.length ∧ match r.1 with
      | .Ok o => Admitted extent marks ∧ guide.val.length = size extent ∧
          c.val < size extent ∧ ∑ i, digitsOf extent c.val i ≤ run.val.length ∧
          (∀ n, o = some n → n.val = ∑ i, digitsOf extent c.val i ∧
            ∃ w : List (Fin K.val), w.length = n.val ∧
              (r.2.val.take n.val).map (fun b => b.val) = w.map (fun i => i.val) ∧
              IsRun (denote extent marks) w ∧ vec w = digitsOf extent c.val) ∧
          (IsTable extent marks guide →
            (o.isSome ↔ Reached (denote extent marks) (digitsOf extent c.val)))
      | .Err _ => r.2 = run ∧ (¬ Admitted extent marks ∨ guide.val.length ≠ size extent ∨
          size extent ≤ c.val ∨ run.val.length < ∑ i, digitsOf extent c.val i) ⦄ := by
  unfold table.reach.witness
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step
    simp only [cf_post]
    by_cases hlen : guide.val.length = size extent
    · have hb : (guide.len != n) = false := by
        rw [bne_eq_false_iff_eq, UScalar.eq_equiv, Slice.len_val]
        exact hlen.trans hn.symm
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : c.val < size extent
      · have hc' : ¬ c ≥ n := by scalar_tac
        simp only [hc', ↓reduceIte]
        step as ⟨v, hv1, hv2⟩
        obtain ⟨hin, _⟩ := hv2 hc
        have hsum := sum_lt_size hin
        have hsz := hadm.2.1
        step as ⟨o, ho⟩
        rcases o with _ | total <;> simp only at ho ⊢
        · exact absurd ho (by omega)
        · have hd : ∑ i, vert v i = ∑ i, digitsOf extent c.val i := by rw [hv1]
          by_cases hr : total.val ≤ run.val.length
          · have hr' : ¬ run.len < total := by scalar_tac
            simp only [hr', ↓reduceIte]
            step
            have hl1 := o1_post1
            have hs1 := o1_post2
            have hc1 := o1_post3
            rw [hv1] at hs1 hc1
            refine ⟨hl1, hadm, hlen, hc, by omega, fun n h => ?_, hc1⟩
            obtain ⟨rfl, hw⟩ := hs1 n h
            exact ⟨ho.trans hd, hw⟩
          · have hr' : run.len < total := by scalar_tac
            simp only [hr', ↓reduceIte, WP.spec_ok]
            exact ⟨trivial, trivial, Or.inr (Or.inr (Or.inr (by omega)))⟩
      · have hc' : c ≥ n := by scalar_tac
        simp only [hc', ↓reduceIte, WP.spec_ok]
        exact ⟨trivial, trivial, Or.inr (Or.inr (Or.inl (by omega)))⟩
    · have hb : (guide.len != n) = true := by
        rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val]
        exact fun h => hlen (h.trans hn)
      simp only [hb, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, trivial, Or.inr (Or.inl hlen)⟩
  · step*

/-! ## Witness runs against the denoted system -/

/-- Whatever the guide, a returned run is a run of the denoted system
to the vertex of index `c`, written in order in the first `n` cells. -/
theorem witness_sound {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (guide : Slice Bool) (c : Usize) (run run' : Slice U8) (n : Usize)
    (h : table.reach.witness extent marks guide c run =
      ok (core.result.Result.Ok (some n), run')) :
    run'.val.length = run.val.length ∧ ∃ w : List (Fin K.val), w.length = n.val ∧
      (run'.val.take n.val).map (fun b => b.val) = w.map (fun i => i.val) ∧
      IsRun (denote extent marks) w ∧ InBox extent (vec w) ∧ pos extent (vec w) = c.val := by
  have hs := post_of_ok (table.reach.witness_spec extent marks guide c run) h
  simp only at hs
  obtain ⟨hlen, _, _, hc, _, hsome, _⟩ := hs
  obtain ⟨_, w, hw, htake, hrun, hvec⟩ := hsome n rfl
  refine ⟨hlen, w, hw, htake, hrun, ?_, ?_⟩
  · rw [hvec]
    exact digitsOf_inBox extent _
  · rw [hvec]
    exact pos_digitsOf_of_lt hc

/-- With the reach table as guide, a run is returned exactly
for reached vertices, of length the coordinate sum. -/
theorem witness_complete {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (guide : Slice Bool) (c : Usize) (run : Slice U8) (x : Fin K.val → ℕ)
    (ha : Admitted extent marks) (hl : guide.val.length = size extent)
    (hg : ∀ y : Fin K.val → ℕ, InBox extent y →
      (guide.val[pos extent y]! = true ↔ Reached (denote extent marks) y))
    (hx : InBox extent x) (hc : pos extent x = c.val) (hr : ∑ i, x i ≤ run.val.length) :
    ∃ o run', table.reach.witness extent marks guide c run =
        ok (core.result.Result.Ok o, run') ∧
      (o.isSome ↔ Reached (denote extent marks) x) ∧ ∀ n, o = some n → n.val = ∑ i, x i := by
  have hd : digitsOf extent c.val = x := by rw [← hc]; exact digitsOf_pos hx
  obtain ⟨⟨r, run'⟩, heq, hpost⟩ :=
    WP.spec_imp_exists (table.reach.witness_spec extent marks guide c run)
  rw [hd] at hpost
  rcases r with o | e <;> simp only at hpost
  · obtain ⟨_, _, _, _, _, hsome, htab⟩ := hpost
    exact ⟨o, run', heq, htab ⟨hl, hg⟩, fun n h => (hsome n h).1⟩
  · obtain ⟨_, _, hne⟩ := hpost
    have hlt := pos_lt_size hx
    rcases hne with h | h | h | h
    · exact absurd ha h
    · exact absurd hl h
    · omega
    · omega

/-- No panic and no divergence, on any input. -/
theorem witness_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (guide : Slice Bool) (c : Usize) (run : Slice U8) :
    ∃ r, table.reach.witness extent marks guide c run = ok r := by
  obtain ⟨r, hr, _⟩ := WP.spec_imp_exists (table.reach.witness_spec extent marks guide c run)
  exact ⟨r, hr⟩

end cubical

/-- info: 'cubical.table.reach.height_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.height_loop_spec

/-- info: 'cubical.table.reach.height_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.height_spec

/-- info: 'cubical.table.reach.hop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.hop_spec

/-- info: 'cubical.reached_of_earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.reached_of_earlier

/-- info: 'cubical.earlier_of_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.earlier_of_reached

/-- info: 'cubical.table.reach.trace_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.trace_loop_spec

/-- info: 'cubical.table.reach.trace_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.trace_spec

/-- info: 'cubical.table.reach.witness_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.witness_spec

/-- info: 'cubical.witness_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.witness_sound

/-- info: 'cubical.witness_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.witness_complete

/-- info: 'cubical.witness_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.witness_total

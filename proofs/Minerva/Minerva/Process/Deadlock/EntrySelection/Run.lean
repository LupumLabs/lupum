import Minerva.Process.Deadlock.EntrySelection.Cells

/-!
# Entry selection: the honest run

## The question

If the token reaches the last node, is the designated wait `target` reachable?

Yes: `reach_target`. The run up to the horizon does not meet the shifted part, so it holds in
either table: `reach_horizon`.

## What the module owns

* `reach_horizon`: an arrived token gives a run of the machine, with either value of the flag
  `sh`, from the origin to `lane (n - 1) horizon`.
* `reach_target`: an arrived token gives a run of the shifted machine from the origin to the
  target.
* In `Honest`: the aligned state `lane w t` (thread 0 at `t + 12 w`, threads 1 and 2 at `t`),
  run combinators on explicit counters, and the runs `lane_run`, `detour`, `transfer`,
  `slot_stay`, `slot_move`, `reach_lane`.

## Proof

The run carries `lane w t` from boundary round `Y j - 5` to `Y (j + 1) - 5` for every token `w`
after `j` edges: a plain lane advance when slot `j` does not cut band `w`, a detour around the
cut otherwise, and a transfer from band `U j` to band `V j` along row 12, column 12 and row 02
when the edge moves the token. The run reaches `lane (n - 1) horizon` (`reach_horizon`); in the
shifted table thread 0 then takes two more steps onto the shifted last band (`reach_target`).
The schedules are those of the paper proof
(`docs/miscellany/2026-11-15-q449-entry-selection-proof.typ`, section 5.3), checked by `#eval`
on every graph with at most four nodes before the proof. That the target is stuck is
`target_dead` in `InvBasic`.
-/

namespace Minerva.Process.Deadlock.EntrySelection

open Relation

namespace Honest

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

/-- The aligned state: thread 0 at `t + 12 w`, threads 1 and 2 at `t`. -/
def lane (w : ℕ) (t : ℤ) : Cfg := ⟨t + 12 * w, t + 12 * w, t, t, t, t⟩

section Steps

variable {n es}

/-! ## Plane 02 bands away from the cuts -/

/-- Band `w` of plane 02 where every slot with another source is far from the cell. -/
private theorem open02_clear {w : ℕ} {a c : ℤ} (hw : w < n) (h0 : w = 0 ∨ 10 ≤ c)
    (hoff : a - c = 12 * w ∨ a - c = 12 * w + 1)
    (hf : ∀ k < es.length, U es k ≠ w → c < Y n k - 3 ∨ Y n k + 12 * w + 4 < a) :
    Open02 n es a c := by
  refine open02_band hw h0 hoff ?_
  rintro ⟨k, hk, hu, h1, h2, -⟩
  have h3 : a ≤ Y n k + 12 * w + 4 := h2
  rcases hf k hk hu with h | h <;> omega

/-- Inside the window of slot `j`, a band cell of plane 02 can be cut by slot `j` only. -/
private theorem open02_window {j w : ℕ} {a c : ℤ} (hj : j < es.length) (hw : w < n)
    (h0 : w = 0 ∨ 10 ≤ c) (hoff : a - c = 12 * w ∨ a - c = 12 * w + 1)
    (hc1 : Y n j - period n + 5 ≤ c) (hc2 : c ≤ Y n j + period n - 4)
    (hown : U es j = w ∨ c < Y n j - 3 ∨ Y n j + 12 * w + 4 < a) : Open02 n es a c := by
  refine open02_clear hw h0 hoff fun k hk hu => ?_
  rcases Nat.lt_trichotomy k j with h | rfl | h
  · have := Y_sep n h; omega
  · rcases hown with h | h | h
    · exact absurd h hu
    · exact Or.inl h
    · exact Or.inr h
  · have := Y_sep n h; omega

/-! ## Steps on explicit counters -/

private theorem run02 {a1 a b b1 c c1 : ℤ} {t : Cfg} (h : a1 = a) (hr : a < R0 n es)
    (ho : Open02 n es (a1 + 1) c1) (k : ReflTransGen (MStep n es sh) ⟨a1 + 1, a, b, b1, c, c1⟩ t) :
    ReflTransGen (MStep n es sh) ⟨a1, a, b, b1, c, c1⟩ t :=
  .head (MStep.t02 _ h hr ho) k

private theorem run01 {a1 a b b1 c c1 : ℤ} {t : Cfg} (h : a1 = a + 1)
    (ho : Open01 n es sh (a + 1) b)
    (k : ReflTransGen (MStep n es sh) ⟨a1, a + 1, b, b1, c, c1⟩ t) :
    ReflTransGen (MStep n es sh) ⟨a1, a, b, b1, c, c1⟩ t :=
  .head (MStep.t01 _ h ho) k

private theorem run10 {a1 a b b1 c c1 : ℤ} {t : Cfg} (h : b = b1) (hr : b1 < R1 n es)
    (ho : Open01 n es sh a (b + 1)) (k : ReflTransGen (MStep n es sh) ⟨a1, a, b + 1, b1, c, c1⟩ t) :
    ReflTransGen (MStep n es sh) ⟨a1, a, b, b1, c, c1⟩ t :=
  .head (MStep.t10 _ h hr ho) k

private theorem run12 {a1 a b b1 c c1 : ℤ} {t : Cfg} (h : b = b1 + 1) (ho : Open12 n es (b1 + 1) c)
    (k : ReflTransGen (MStep n es sh) ⟨a1, a, b, b1 + 1, c, c1⟩ t) :
    ReflTransGen (MStep n es sh) ⟨a1, a, b, b1, c, c1⟩ t :=
  .head (MStep.t12 _ h ho) k

private theorem run21 {a1 a b b1 c c1 : ℤ} {t : Cfg} (h : c = c1) (hr : c1 < R2 n es)
    (ho : Open12 n es b1 (c + 1)) (k : ReflTransGen (MStep n es sh) ⟨a1, a, b, b1, c + 1, c1⟩ t) :
    ReflTransGen (MStep n es sh) ⟨a1, a, b, b1, c, c1⟩ t :=
  .head (MStep.t21 _ h hr ho) k

private theorem run20 {a1 a b b1 c c1 : ℤ} {t : Cfg} (h : c = c1 + 1) (ho : Open02 n es a1 (c1 + 1))
    (k : ReflTransGen (MStep n es sh) ⟨a1, a, b, b1, c, c1 + 1⟩ t) :
    ReflTransGen (MStep n es sh) ⟨a1, a, b, b1, c, c1⟩ t :=
  .head (MStep.t20 _ h ho) k

private theorem stop {a1 a b b1 c c1 d1 d e e1 f f1 : ℤ} (h1 : a1 = d1) (h2 : a = d) (h3 : b = e)
    (h4 : b1 = e1) (h5 : c = f) (h6 : c1 = f1) :
    ReflTransGen (MStep n es sh) ⟨a1, a, b, b1, c, c1⟩ ⟨d1, d, e, e1, f, f1⟩ := by
  subst h1 h2 h3 h4 h5 h6; exact .refl

end Steps

/-- Iterate a round `d` times. -/
private theorem run_iter (f : ℕ → Cfg) (d : ℕ)
    (h : ∀ i < d, ReflTransGen (MStep n es sh) (f i) (f (i + 1))) :
    ReflTransGen (MStep n es sh) (f 0) (f d) := by
  induction d with
  | zero => exact .refl
  | succ d ih => exact (ih fun i hi => h i (by omega)).trans (h d (by omega))

/-! ## Lane advance -/

/-- One round on band `w`: six band cells. -/
private theorem lane_succ {w : ℕ} {t : ℤ} (hw : w < n) (h0 : w = 0 ∨ 10 ≤ t)
    (hR : t + 1 ≤ horizon n es)
    (hf : ∀ k < es.length, U es k ≠ w → t < Y n k - 4 ∨ Y n k + 3 < t) :
    ReflTransGen (MStep n es sh) (lane w t) (lane w (t + 1)) := by
  have hs := le_span n hw
  have r0 : R0 n es = horizon n es + span n + 12 := rfl
  have r1 : R1 n es = horizon n es + 9 := rfl
  have r2 : R2 n es = horizon n es + 6 := rfl
  have hf1 : ∀ k < es.length, U es k ≠ w →
      t < Y n k - 3 ∨ Y n k + 12 * w + 4 < t + 12 * w + 1 := by
    intro k hk hu; rcases hf k hk hu with h | h <;> omega
  have hf2 : ∀ k < es.length, U es k ≠ w →
      t + 1 < Y n k - 3 ∨ Y n k + 12 * w + 4 < t + 12 * w + 1 := by
    intro k hk hu; rcases hf k hk hu with h | h <;> omega
  unfold lane
  exact run02 (by omega) (by omega) (open02_clear hw (by omega) (by omega) hf1) <|
    run01 (by omega) (open01_band hw (by omega) (by omega) (by omega)) <|
    run10 (by omega) (by omega) (open01_band hw (by omega) (by omega) (by omega)) <|
    run12 (by omega) (open12_band (by omega)) <|
    run21 (by omega) (by omega) (open12_band (by omega)) <|
    run20 (by omega) (open02_clear hw (by omega) (by omega) hf2) <|
    stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Lane advance over rounds where no slot cuts band `w`. -/
private theorem lane_run {w : ℕ} {t t2 : ℤ} (hw : w < n) (h0 : w = 0 ∨ 10 ≤ t) (htt : t ≤ t2)
    (hR : t2 ≤ horizon n es)
    (hf : ∀ s, t ≤ s → s < t2 → ∀ k < es.length, U es k ≠ w → s < Y n k - 4 ∨ Y n k + 3 < s) :
    ReflTransGen (MStep n es sh) (lane w t) (lane w t2) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, t2 = t + d := ⟨(t2 - t).toNat, by omega⟩
  clear htt
  revert hR hf
  induction d with
  | zero =>
    intro _ _
    unfold lane
    exact stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | succ d ih =>
    intro hR hf
    refine (ih (by omega) fun s h1 h2 => hf s h1 (by omega)).trans <|
      (lane_succ n es hw (by omega) (by omega) fun k hk hu =>
        hf (t + d) (by omega) (by omega) k hk hu).trans ?_
    unfold lane
    exact stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Lane advance inside the window of slot `j`, away from its cut unless `w` is its source. -/
private theorem lane_window {j w : ℕ} {t t2 : ℤ} (hj : j < es.length) (hw : w < n)
    (h0 : w = 0 ∨ 10 ≤ t) (h1 : Y n j - period n + 4 ≤ t) (htt : t ≤ t2)
    (h2 : t2 ≤ Y n j + period n - 4) (hown : U es j = w ∨ t2 ≤ Y n j - 4 ∨ Y n j + 4 ≤ t) :
    ReflTransGen (MStep n es sh) (lane w t) (lane w t2) := by
  have := Y_le_horizon n es hj
  refine lane_run n es hw h0 htt (by omega) fun s hs1 hs2 k hk hu => ?_
  rcases Nat.lt_trichotomy k j with h | rfl | h
  · have := Y_sep n h; omega
  · rcases hown with h | h | h
    · exact absurd h hu
    · omega
    · omega
  · have := Y_sep n h; omega

/-! ## Detour and transfer -/

/-- Around the cut of slot `j` on band `w ≠ U j`: threads 0 and 1 run the detour row with
thread 2 held at `Y j - 4`, then thread 2 climbs the detour column. -/
private theorem detour {j w : ℕ} (hj : j < es.length) (hw : w < n) (hu : U es j ≠ w) :
    ReflTransGen (MStep n es sh) (lane w (Y n j - 4)) (lane w (Y n j + 5)) := by
  have hy := Y_ge n j
  have hh := Y_le_horizon n es hj
  have hs := le_span n hw
  have hsp := span_nonneg n
  have hp := period_eq n
  have r0 : R0 n es = horizon n es + span n + 12 := rfl
  have r1 : R1 n es = horizon n es + 9 := rfl
  have r2 : R2 n es = horizon n es + 6 := rfl
  have hA := run_iter n es (sh := sh) (fun i : ℕ => (⟨Y n j - 4 + 12 * w + i,
      Y n j - 4 + 12 * w + i, Y n j - 4 + i, Y n j - 4 + i, Y n j - 4, Y n j - 4⟩ : Cfg)) 9
      fun i hi => by
    refine run02 (by omega) (by omega)
        (open02_detour hj hw hu (Or.inl ⟨by omega, by omega, by omega⟩)) <|
      run01 (by omega) (open01_band hw (by omega) (by omega) (by omega)) <|
      run10 (by omega) (by omega) (open01_band hw (by omega) (by omega) (by omega)) <|
      run12 (by omega) ?_ <|
      stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact open12_band (by omega)
    · exact open12_lag hj (by omega) (by omega) (by omega) (Or.inr (by omega))
  have hB := run_iter n es (sh := sh) (fun i : ℕ => (⟨Y n j + 5 + 12 * w, Y n j + 5 + 12 * w,
      Y n j + 5, Y n j + 5, Y n j - 4 + i, Y n j - 4 + i⟩ : Cfg)) 9 fun i hi => by
    refine run21 (by omega) (by omega) ?_ <|
      run20 (by omega) (open02_detour hj hw hu (Or.inr ⟨by omega, by omega, by omega⟩)) <|
      stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases h6 : i ≤ 6
    · exact open12_lag hj (by omega) (by omega) (by omega) (Or.inl (by omega))
    · exact open12_band (by omega)
  unfold lane
  exact (stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans <|
    hA.trans <| (stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans <|
    hB.trans <| stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Edge `j` moves the token from band `U j` at round `Y j` to band `V j` at round `Z j + 1`:
thread 2 runs row 12 while thread 0 follows on band `U j` and row 01, then thread 1 climbs
column 12 while thread 0 runs row 02 and band `V j`. -/
private theorem transfer {j : ℕ} (hj : j < es.length) (huv : U es j < V es j) (hv : V es j < n) :
    ReflTransGen (MStep n es sh) (lane (U es j) (Y n j)) (lane (V es j) (Z n es j + 1)) := by
  have hy := Y_ge n j
  have hh := Y_le_horizon n es hj
  have hs := le_span n hv
  have hsp := span_nonneg n
  have hp := period_eq n
  have hz : Z n es j = Y n j + 12 * V es j - 12 * U es j + 1 := rfl
  have r0 : R0 n es = horizon n es + span n + 12 := rfl
  have r1 : R1 n es = horizon n es + 9 := rfl
  have r2 : R2 n es = horizon n es + 6 := rfl
  have hu : U es j < n := by omega
  have h1 := run_iter n es (sh := sh) (fun i : ℕ => (⟨Y n j + 12 * U es j + 1 + i,
      Y n j + 12 * U es j + 1 + i, Y n j + 1, Y n j, Y n j + i, Y n j + i⟩ : Cfg))
      (12 * (V es j - U es j) + 1) fun i hi => by
    refine run21 (by omega) (by omega) (open12_row hj (by omega) (by omega) (by omega)) <|
      run20 (by omega)
        (open02_window hj hu (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)) <|
      run02 (by omega) (by omega)
        (open02_window hj hu (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)) <|
      run01 (by omega) (open01_row hj (by omega) (by omega) (by omega)) <|
      stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 := run_iter n es (sh := sh) (fun i : ℕ => (⟨Y n j + 12 * V es j + 2 + i,
      Y n j + 12 * V es j + 2 + i, Y n j + 2 + i, Y n j + 1 + i, Z n es j, Z n es j⟩ : Cfg))
      (12 * (V es j - U es j)) fun i hi => by
    refine run02 (by omega) (by omega) (open02_row hj (by omega) (by omega) (by omega)) <|
      run01 (by omega) (open01_band hv (by omega) (by omega) (by omega)) <|
      run12 (by omega) (open12_col hj (by omega) (by omega) (by omega)) <|
      run10 (by omega) (by omega) (open01_band hv (by omega) (by omega) (by omega)) <|
      stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold lane
  refine run02 (by omega) (by omega)
      (open02_window hj hu (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)) <|
    run01 (by omega) (open01_band hu (by omega) (by omega) (by omega)) <|
    run10 (by omega) (by omega) (open01_row hj (by omega) (by omega) (by omega)) <|
    (stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans <|
    h1.trans <| ?_
  refine run12 (by omega) (open12_col hj (by omega) (by omega) (by omega)) <|
    run10 (by omega) (by omega) (open01_band hv (by omega) (by omega) (by omega)) <|
    (stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans <|
    h2.trans <| ?_
  exact run12 (by omega) (open12_band (by omega)) <|
    run21 (by omega) (by omega) (open12_band (by omega)) <|
    run20 (by omega) (open02_window hj hv (by omega) (by omega) (by omega) (by omega)
      (Or.inr (Or.inr (by omega)))) <|
    stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## One slot -/

/-- A token that stays at `w` crosses slot `j`. -/
private theorem slot_stay {j w : ℕ} (hj : j < es.length) (hw : w < n)
    (h0 : w = 0 ∨ 10 ≤ Y n j - 5) :
    ReflTransGen (MStep n es sh) (lane w (Y n j - 5)) (lane w (Y n (j + 1) - 5)) := by
  have hy := Y_ge n j
  have hp := period_eq n
  have hsp := span_nonneg n
  rw [Y_succ]
  by_cases hu : U es j = w
  · exact lane_window n es hj hw h0 (by omega) (by omega) (by omega) (Or.inl hu)
  · refine (lane_window n es hj hw h0 (t2 := Y n j - 4) (by omega) (by omega) (by omega)
      (Or.inr (Or.inl le_rfl))).trans <| (detour n es hj hw hu).trans ?_
    exact lane_window n es hj hw (by omega) (by omega) (by omega) (by omega)
      (Or.inr (Or.inr (by omega)))

/-- Edge `j` carries the token from `U j` to `V j` across slot `j`. -/
private theorem slot_move {j : ℕ} (hj : j < es.length) (huv : U es j < V es j) (hv : V es j < n)
    (h0 : U es j = 0 ∨ 10 ≤ Y n j - 5) :
    ReflTransGen (MStep n es sh) (lane (U es j) (Y n j - 5)) (lane (V es j) (Y n (j + 1) - 5)) := by
  have hy := Y_ge n j
  have hp := period_eq n
  have hsp := span_nonneg n
  have hs := le_span n hv
  have hz : Z n es j = Y n j + 12 * V es j - 12 * U es j + 1 := rfl
  rw [Y_succ]
  refine (lane_window n es hj (by omega) h0 (t2 := Y n j) (by omega) (by omega) (by omega)
    (Or.inl rfl)).trans <| (transfer n es hj huv hv).trans ?_
  exact lane_window n es hj hv (by omega) (by omega) (by omega) (by omega)
    (Or.inr (Or.inr (by omega)))

/-- Every token after `j` edges has its lane state reachable at round `Y j - 5`. -/
private theorem reach_lane (hn : 2 ≤ n) (hs : Sorted n es) :
    ∀ j, j ≤ es.length → ∀ w, Tok es j w → MReach n es sh (lane w (Y n j - 5)) := by
  intro j
  induction j with
  | zero =>
    intro _ w hw
    obtain rfl := (tok_zero es w).mp hw
    have hy : Y n 0 = 14 := by simp [Y]
    have hH := horizon_eq n es
    have hm := Y_ge n es.length
    refine ReflTransGen.trans (stop (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)) (lane_run n es (by omega) (Or.inl rfl) (t := 0) (by omega) (by omega)
      fun s _ hs2 k _ _ => ?_)
    have := Y_ge n k
    omega
  | succ j ih =>
    intro hj w hw
    have hjm : j < es.length := by omega
    rcases (tok_succ n es hs hjm w).mp hw with h | ⟨hu, rfl⟩
    · exact ReflTransGen.trans (ih (by omega) w h)
        (slot_stay n es hjm (tok_lt n es (by omega) hs h)
          (by have := tok_pos n es hn h; omega))
    · obtain ⟨huv, hv⟩ := sorted_lt n es hs hjm
      exact ReflTransGen.trans (ih (by omega) _ hu) (slot_move n es hjm huv hv
        (by have := tok_pos n es hn hu; omega))

end Honest

open Honest

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

/-- The honest run carries an arrived token to the aligned state of the last band at the
horizon, in either table. -/
theorem reach_horizon (hn : 2 ≤ n) (hs : Sorted n es) (ht : Tok es es.length (n - 1)) :
    MReach n es sh (lane (n - 1) (horizon n es)) := by
  have hw : n - 1 < n := by omega
  have h := reach_lane n es (sh := sh) hn hs es.length le_rfl (n - 1) ht
  have hH := horizon_eq n es
  have hm := Y_ge n es.length
  have hkf : ∀ k < es.length, Y n k + 3 < horizon n es - 9 := fun k hk => by
    have := Y_sep n hk; have := period_eq n; have := span_nonneg n; omega
  exact ReflTransGen.trans h (lane_run n es hw (by have := tok_pos n es hn ht; omega)
    (t := Y n es.length - 5) (t2 := horizon n es) (by omega) le_rfl
    fun s hs2 _ k hk _ => by have := hkf k hk; omega)

/-- The honest run carries an arrived token to the target of the shifted table. -/
theorem reach_target (hn : 2 ≤ n) (hs : Sorted n es) (ht : Tok es es.length (n - 1)) :
    MReach n es true (target n es) := by
  have hw : n - 1 < n := by omega
  have hH := horizon_eq n es
  have hm := Y_ge n es.length
  have hsp := span_nonneg n
  have hp := period_eq n
  have hs1 : span n = 12 * ((n - 1 : ℕ) : ℤ) := rfl
  have r0 : R0 n es = horizon n es + span n + 12 := rfl
  have hkf : ∀ k < es.length, Y n k + 3 < horizon n es - 9 := fun k hk => by
    have := Y_sep n hk; omega
  refine ReflTransGen.trans (reach_horizon n es hn hs ht) ?_
  unfold lane target
  exact run02 (by omega) (by omega) (open02_clear hw (Or.inr (by omega)) (by omega)
      fun k hk _ => Or.inr (by have := hkf k hk; omega)) <|
    run01 (by omega)
      (open01_shift hw (Or.inr (by omega)) ⟨rfl, by omega, by omega⟩ (Or.inl (by omega))) <|
    stop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.reach_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.reach_horizon

/-- info: 'Minerva.Process.Deadlock.EntrySelection.reach_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.reach_target

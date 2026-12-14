import Minerva.Transition.AdapterWitness

set_option autoImplicit false

/-!
# The least memory of a halting hard instance

 over the generic adapter model, continued from `Minerva.Transition.AdapterWitness`.
For a source `M` that first halts at time `t` on the input `inp`, the least memory of a
good adapter of `hardOf M inp` is `t + 1 + |D| - min (t + 1) (K* + 1)`. `D` is the set of
the proper suffixes of the configuration streams up to time `t`, and `K*` is the least
tape bound up to time `t`. This gives the least memory of every halting hard instance.
`zigzag_least` of `Minerva.Transition.AdapterHardExamples` is a corollary.

Definitions. `stream M inp n` is the configuration stream `enc (run M inp n)`. `sfx j s` is
the suffix of `s` from position `j`. `suffixSet M inp t` (`D`) is the set of the suffixes
`sfx j (stream M inp n)` with `n ≤ t` and `1 ≤ j`. `tapeExtent M inp t` (`K*`) is the least
`K` with `TapeBound M inp t K`: one more than the largest marked distance up to time `t`,
or 0 when no tape up to time `t` has a mark. `suffixCount M inp t` is the number of
elements of `D`. `least M inp t` is `t + 1 + suffixCount M inp t - min (t + 1)
(tapeExtent M inp t + 1)`. `wstream T y` is the waiting stream of the memory `y`: its
outputs on waiting observations. `UMem M inp t K nstar` and `up M inp t K nstar` are the
memories and the adapter of the upper bound: one waiting memory for each time up to `t`,
and one memory for each suffix off the path of the configuration at time `nstar`.
`leastCompute` is a decidable form of `least`. `Offset inp n h c` is the head-offset
invariant at time `n`, and `farStream inp b` is the stream with a blank left half that
reads the input from cell `b`.

Proofs. `suffixSet_finite`: `D` is finite, because beyond a tape bound every suffix is the
blank stream. `suffixCount_le`: `|D| ≤ 1 + (t + 1) * K` for each tape bound `K`.
`tapeBound_tapeExtent` and `tapeExtent_le`: `K*` is the least tape bound.
`tapeExtent_sharp`: `K*` is 0, or a stream up to time `t` has a mark at position `K*`.
`realize`: each suffix in `D` is the waiting stream of a memory of each good adapter.
`card_le_of_good`: with a first halt at `t`, a good adapter has at least
`t + 1 + |D| - min (t + 1) (K + 1)` memories, for each tape bound `K`. `response_up`,
`good_up`, and `exactWithin_up`: with a halt at `t` and a tape bound `K` that is sharp at
`nstar ≤ t` (`K = 0`, or the stream at time `nstar` has a mark at position `K`), the adapter
`up` is good with `t + 1 + |D| - min (t + 1) (K + 1)` memories. `least_le_of_good` and
`exactWithin_least` give the two bounds at `K*`. `leastMemory`: with a first halt at `t`, a
good adapter with at most `m` memories exists exactly when `least M inp t ≤ m`.
`least_bounds`: `max (t + 1) (K* + 1) ≤ least M inp t ≤ (t + 1) * (K* + 1)`.
`least_eq_succ_iff`: the lower bound `t + 1` of `firstHaltMemoryLowerBound` holds with
equality exactly when `|D| = K* + 1` and `K* ≤ t`. `tapeBound_reach`: `inp.length + t` is a
tape bound. `least_eq_compute` and `leastMemory_compute`: `least` is `leastCompute`, so the
least memory of a concrete source is a `decide` goal. `offset_run` and `sfx_far`: from a
position above `2 * n`, the suffix of the stream at time `n` has a blank left half and reads
the input from a cell above `n`.
`suffixCount_le_local`: `|D| ≤ K* + 1 + Σ_{n ≤ t} min (2 * n) K*`. `least_le_local`:
`least M inp t ≤ 1 + K* + t * (t + 1)` when `t ≤ K*`.

Stated, proof owed. The module states no new proposition. The exact worst case of `least`
over the sources with given `t` and `K*` is open.

Evaluations. The module carries none; the examples are in
`Minerva.Transition.AdapterHardExamples`.
-/

namespace Minerva.Transition.Adapter.Hard.Least

open Turing

section Defs

variable {Q : Type} [Inhabited Q]

/-- The blank pair. -/
private abbrev blankPair : Out Q := .pair false false

/-- The configuration stream at time `n`: `enc (run M inp n)`. -/
def stream (M : TM0.Machine Bool Q) (inp : List Bool) (n : ℕ) : ℕ → Out Q :=
  enc (run M inp n)

/-- The suffix of a stream from position `j`: `sfx j s i = s (i + j)`. -/
def sfx (j : ℕ) (s : ℕ → Out Q) : ℕ → Out Q := fun i => s (i + j)

/-- The suffix set `D`: the proper suffixes `sfx j (stream M inp n)`, with `n ≤ t` and
`1 ≤ j`, of the configuration streams up to time `t`. -/
def suffixSet (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) : Set (ℕ → Out Q) :=
  {s | ∃ n ≤ t, ∃ j, 1 ≤ j ∧ s = sfx j (stream M inp n)}

/-- The tape extent `K*`: the least `K` with `TapeBound M inp t K`. It is one more than the
largest marked distance up to time `t` (distance 0 is the cell next to the head), or 0 when
no tape up to time `t` has a mark. -/
noncomputable def tapeExtent (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_tapeBound M inp t)

/-- The suffixes with `j ≤ K + 1`, as a finite set. -/
private noncomputable def suffixFinset (M : TM0.Machine Bool Q) (inp : List Bool) (t K : ℕ) :
    Finset (ℕ → Out Q) := by
  classical
  exact (Finset.range (t + 1) ×ˢ Finset.range (K + 1)).image fun p =>
    sfx (p.2 + 1) (stream M inp p.1)

/-- The windows of length `K` of the suffixes: a computable copy of `suffixFinset`. -/
private def windows [DecidableEq Q] (M : TM0.Machine Bool Q) (inp : List Bool) (t K : ℕ) :
    Finset (List (Out Q)) :=
  (Finset.range (t + 1) ×ˢ Finset.range (K + 1)).image fun p =>
    (List.range K).map (sfx (p.2 + 1) (stream M inp p.1))

end Defs

section Basic

variable {Q : Type} [Inhabited Q] {M : TM0.Machine Bool Q} {inp : List Bool} {t K : ℕ}

omit [Inhabited Q] in
private theorem sfx_sfx (i j : ℕ) (s : ℕ → Out Q) : sfx i (sfx j s) = sfx (i + j) s := by
  funext k
  simp only [sfx]
  congr 1
  omega

private theorem stream_blank (hK : TapeBound M inp t K) {n : ℕ} (hn : n ≤ t) {i : ℕ}
    (hi : K + 1 ≤ i) : stream M inp n i = blankPair := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact hK n hn k (by omega)

/-- Every suffix is blank from position `K`. -/
private theorem blank_of_mem (hK : TapeBound M inp t K) {s : ℕ → Out Q}
    (hs : s ∈ suffixSet M inp t) {i : ℕ} (hi : K ≤ i) : s i = blankPair := by
  obtain ⟨n, hn, j, hj, rfl⟩ := hs
  exact stream_blank hK hn (by omega)

/-- A suffix shifted by `K` or more is the blank stream. -/
private theorem sfx_eq_blank (hK : TapeBound M inp t K) {s : ℕ → Out Q}
    (hs : s ∈ suffixSet M inp t) {a : ℕ} (ha : K ≤ a) : sfx a s = fun _ => blankPair := by
  funext i
  exact blank_of_mem hK hs (by omega)

private theorem sfx_mem {s : ℕ → Out Q} (hs : s ∈ suffixSet M inp t) (i : ℕ) :
    sfx i s ∈ suffixSet M inp t := by
  obtain ⟨n, hn, j, hj, rfl⟩ := hs
  exact ⟨n, hn, i + j, by omega, sfx_sfx i j _⟩

private theorem mem_suffixFinset (hK : TapeBound M inp t K) {s : ℕ → Out Q} :
    s ∈ suffixFinset M inp t K ↔ s ∈ suffixSet M inp t := by
  classical
  unfold suffixFinset
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨n, j, ⟨hn, -⟩, rfl⟩
    exact ⟨n, by omega, j + 1, by omega, rfl⟩
  · rintro ⟨n, hn, j, hj, rfl⟩
    rcases le_or_gt j (K + 1) with h | h
    · exact ⟨n, j - 1, ⟨by omega, by omega⟩, by rw [Nat.sub_add_cancel hj]⟩
    · refine ⟨n, K, ⟨by omega, by omega⟩, ?_⟩
      funext i
      rw [sfx, sfx, stream_blank hK hn (by omega), stream_blank hK hn (by omega)]

private theorem coe_suffixFinset (hK : TapeBound M inp t K) :
    (suffixFinset M inp t K : Set (ℕ → Out Q)) = suffixSet M inp t := by
  ext s
  exact mem_suffixFinset hK

/-- The suffix set is finite. With a tape bound `K`, every suffix from a position above
`K` is the blank stream, so `D` is the image of the pairs `(n, j)` with `n ≤ t` and
`1 ≤ j ≤ K + 1`. -/
theorem suffixSet_finite (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) :
    (suffixSet M inp t).Finite := by
  obtain ⟨K, hK⟩ := exists_tapeBound M inp t
  rw [← coe_suffixFinset hK]
  exact Finset.finite_toSet _

private theorem toFinset_suffixSet (hK : TapeBound M inp t K) :
    (suffixSet_finite M inp t).toFinset = suffixFinset M inp t K := by
  ext s
  rw [Set.Finite.mem_toFinset, mem_suffixFinset hK]

/-- The card bound: at most one blank stream and `(t + 1) * K` others. -/
private theorem card_suffixFinset_le (hK : TapeBound M inp t K) :
    (suffixFinset M inp t K).card ≤ 1 + (t + 1) * K := by
  classical
  have hsub : suffixFinset M inp t K ⊆ insert (fun _ => blankPair)
      ((Finset.range (t + 1) ×ˢ Finset.range K).image fun p =>
        sfx (p.2 + 1) (stream M inp p.1)) := by
    intro s hs
    rw [mem_suffixFinset hK] at hs
    obtain ⟨n, hn, j, hj, rfl⟩ := hs
    rcases le_or_gt j K with h | h
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(n, j - 1), ?_, ?_⟩)
      · simp only [Finset.mem_product, Finset.mem_range]
        omega
      · simp only
        rw [Nat.sub_add_cancel hj]
    · refine Finset.mem_insert.mpr (Or.inl ?_)
      funext i
      exact stream_blank hK hn (by omega)
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  have := Finset.card_image_le (s := Finset.range (t + 1) ×ˢ Finset.range K)
    (f := fun p => sfx (p.2 + 1) (stream M inp p.1))
  simp only [Finset.card_product, Finset.card_range] at this
  omega

/-- The tape extent is a tape bound. -/
theorem tapeBound_tapeExtent (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) :
    TapeBound M inp t (tapeExtent M inp t) :=
  @Nat.find_spec _ (Classical.decPred _) (exists_tapeBound M inp t)

/-- The tape extent is at most each tape bound. -/
theorem tapeExtent_le (hK : TapeBound M inp t K) : tapeExtent M inp t ≤ K :=
  @Nat.find_min' _ (Classical.decPred _) (exists_tapeBound M inp t) _ hK

/-- The tape extent is sharp: it is 0, or some stream up to time `t` has a mark at its
position. -/
theorem tapeExtent_sharp (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) :
    tapeExtent M inp t = 0 ∨
      ∃ n ≤ t, stream M inp n (tapeExtent M inp t) ≠ .pair false false := by
  rcases Nat.eq_zero_or_pos (tapeExtent M inp t) with h | h
  · exact Or.inl h
  · right
    have hmin : ¬ TapeBound M inp t (tapeExtent M inp t - 1) :=
      @Nat.find_min _ (Classical.decPred _) (exists_tapeBound M inp t) _ (by
        show tapeExtent M inp t - 1 < tapeExtent M inp t
        omega)
    simp only [TapeBound, not_forall] at hmin
    obtain ⟨n, hn, k, hk, hne⟩ := hmin
    have hkK : k = tapeExtent M inp t - 1 := by
      by_contra hk'
      exact hne (tapeBound_tapeExtent M inp t n hn k (by omega))
    subst hkK
    refine ⟨n, hn, ?_⟩
    rwa [show tapeExtent M inp t - 1 + 1 = tapeExtent M inp t by omega] at hne

/-- The tape extent of a sharp bound. -/
private theorem tapeExtent_eq (hK : TapeBound M inp t K)
    (hs : K = 0 ∨ ∃ n ≤ t, stream M inp n K ≠ blankPair) : tapeExtent M inp t = K := by
  refine le_antisymm (tapeExtent_le hK) ?_
  rcases hs with h | ⟨n, hn, hne⟩
  · omega
  · by_contra hlt
    exact hne (stream_blank (tapeBound_tapeExtent M inp t) hn (by omega))

/-- The windows count the suffixes. -/
private theorem card_windows [DecidableEq Q] (hK : TapeBound M inp t K) :
    (windows M inp t K).card = (suffixFinset M inp t K).card := by
  classical
  have himg : windows M inp t K =
      (suffixFinset M inp t K).image fun s => (List.range K).map s := by
    unfold windows suffixFinset
    rw [Finset.image_image]
    rfl
  rw [himg]
  refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
  have ha' := (mem_suffixFinset hK).mp ha
  have hb' := (mem_suffixFinset hK).mp hb
  funext i
  rcases lt_or_ge i K with h | h
  · exact (List.map_inj_left.mp hab) i (List.mem_range.mpr h)
  · rw [blank_of_mem hK ha' h, blank_of_mem hK hb' h]

end Basic

section Least

variable {Q : Type} [Inhabited Q]

/-- The number of elements of the suffix set `D`. -/
noncomputable def suffixCount (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) : ℕ :=
  (suffixSet_finite M inp t).toFinset.card

/-- The least memory: `t + 1 + |D| - min (t + 1) (K* + 1)`, with `D` the suffix set and
`K*` the tape extent up to time `t`. -/
noncomputable def least (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) : ℕ :=
  t + 1 + suffixCount M inp t - min (t + 1) (tapeExtent M inp t + 1)

variable {M : TM0.Machine Bool Q} {inp : List Bool} {t K : ℕ}

private theorem suffixCount_eq (hK : TapeBound M inp t K) :
    suffixCount M inp t = (suffixFinset M inp t K).card := by
  rw [suffixCount, toFinset_suffixSet hK]

/-- `|D| ≤ 1 + (t + 1) * K` for each tape bound `K`. -/
theorem suffixCount_le (hK : TapeBound M inp t K) : suffixCount M inp t ≤ 1 + (t + 1) * K := by
  rw [suffixCount_eq hK]
  exact card_suffixFinset_le hK

end Least

/-! ## The lower bound -/

section Lower

variable {Q : Type} [DecidableEq Q] [Inhabited Q] {Mem : Type}

/-- The waiting stream of a memory: its outputs on waiting observations,
`wstream T y k = (T.choose ((waitStep T)^[k] y) () false).1`. -/
def wstream (T : Adapter Q Mem) (y : Mem) : ℕ → Out Q :=
  fun k => (T.choose ((waitStep T)^[k] y) () false).1

omit [DecidableEq Q] [Inhabited Q] in
private theorem wstream_iterate (T : Adapter Q Mem) (y : Mem) (j : ℕ) :
    wstream T ((waitStep T)^[j] y) = sfx j (wstream T y) := by
  funext k
  simp only [wstream, sfx, ← Function.iterate_add_apply]

omit [DecidableEq Q] [Inhabited Q] in
private theorem wstream_memAt (T : Adapter Q Mem) (n : ℕ) :
    wstream T (memAt T n) = sfx n (wstream T (memAt T 0)) :=
  wstream_iterate T _ n

omit [DecidableEq Q] [Inhabited Q] in
/-- After the header, a response is the waiting stream of the memory after the trigger. -/
private theorem sfx_response (T : Adapter Q Mem) (n : ℕ) :
    sfx 1 (response T n) = wstream T (T.choose (memAt T n) () true).2 := rfl

variable {M : TM0.Machine Bool Q} {inp : List Bool} {t K : ℕ}

omit [DecidableEq Q] in
/-- Each suffix in `D` is the waiting stream of some memory of an adapter with the genuine
responses. -/
theorem realize {T : Adapter Q Mem} (hR : ∀ n, response T n = stream M inp n)
    {s : ℕ → Out Q} (hs : s ∈ suffixSet M inp t) : ∃ y, wstream T y = s := by
  obtain ⟨n, -, j, hj, rfl⟩ := hs
  refine ⟨(waitStep T)^[j - 1] (T.choose (memAt T n) () true).2, ?_⟩
  rw [wstream_iterate, ← sfx_response, hR n, sfx_sfx, Nat.sub_add_cancel hj]

omit [DecidableEq Q] in
/-- The memories at the triggers up to time `t` are pairwise distinct. -/
private theorem memAt_injOn (ht : FirstHalt M inp t) {T : Adapter Q Mem}
    (hR : ∀ n, response T n = stream M inp n) :
    Set.InjOn (memAt T) (Finset.range (t + 1) : Set ℕ) := by
  intro a ha b hb hab
  have hr : response T a = response T b := by
    simp only [response]
    exact congrArg (respondFrom T) hab
  rw [hR, hR] at hr
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  exact run_injOn ht (by omega) (by omega) (enc_injective hr)

/-- The lower bound: with a first halt at `t`, a good adapter of the hard instance has at
least `t + 1 + |D| - min (t + 1) (K + 1)` memories, for each tape bound `K`. The trigger
memories `memAt T 0` to `memAt T t` are distinct, and each suffix needs a memory of its
own. The trigger memories carry at most `min (t + 1) (K + 1)` distinct suffixes, because
their waiting streams are the suffixes of one stream and a suffix shifted by `K` is blank. -/
theorem card_le_of_good (ht : FirstHalt M inp t) (hK : TapeBound M inp t K) {m : ℕ}
    {T : Adapter Q (Fin m)} (hT : (hardOf M inp).Good T) :
    t + 1 + suffixCount M inp t - min (t + 1) (K + 1) ≤ m := by
  classical
  rw [suffixCount_eq hK]
  have hR : ∀ n, response T n = stream M inp n := good_iff_response.mp hT
  set D := suffixFinset M inp t K with hDdef
  have hDm : ∀ {s}, s ∈ D ↔ s ∈ suffixSet M inp t := mem_suffixFinset hK
  let g : (ℕ → Out Q) → Fin m := fun s =>
    if h : ∃ y, wstream T y = s then h.choose else T.init ()
  have hg : ∀ s ∈ D, wstream T (g s) = s := by
    intro s hs
    have h := realize hR (hDm.mp hs)
    simp only [g, dif_pos h]
    exact h.choose_spec
  have ginj : Set.InjOn g (D : Set (ℕ → Out Q)) := fun a ha b hb hab => by
    rw [← hg a ha, ← hg b hb, hab]
  set X := (Finset.range (t + 1)).image (memAt T) with hXdef
  have hX : X.card = t + 1 := by
    rw [Finset.card_image_of_injOn (memAt_injOn ht hR), Finset.card_range]
  set P := D.filter fun s => g s ∈ X with hPdef
  have hdisj : Disjoint X ((D \ P).image g) := by
    rw [Finset.disjoint_left]
    intro y hyX hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hsD, hsP⟩ := Finset.mem_sdiff.mp hs
    exact hsP (Finset.mem_filter.mpr ⟨hsD, hyX⟩)
  have hcard : X.card + (D \ P).card ≤ m := by
    rw [← Finset.card_image_of_injOn (ginj.mono (by
      intro s hs
      exact (Finset.mem_sdiff.mp hs).1)), ← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (X ∪ (D \ P).image g)
  have hP1 : P.card ≤ t + 1 := by
    rw [← hX]
    refine Finset.card_le_card_of_injOn g (fun s hs => (Finset.mem_filter.mp hs).2) ?_
    exact ginj.mono fun s hs => (Finset.mem_filter.mp hs).1
  have hP2 : P.card ≤ K + 1 := by
    set Z := wstream T (memAt T 0)
    have hPZ : ∀ s ∈ P, ∃ n ≤ t, s = sfx n Z ∧ sfx n Z ∈ D := by
      intro s hs
      obtain ⟨hsD, hsX⟩ := Finset.mem_filter.mp hs
      obtain ⟨n, hn, hgn⟩ := Finset.mem_image.mp hsX
      have hsn : s = sfx n Z := by rw [← hg s hsD, ← hgn, wstream_memAt]
      exact ⟨n, by simpa [Nat.lt_succ_iff] using hn, hsn, hsn ▸ hsD⟩
    set N := (Finset.range (t + 1)).filter fun n => sfx n Z ∈ D
    by_cases hN : N.Nonempty
    · set a := N.min' hN
      have ha : sfx a Z ∈ D := (Finset.mem_filter.mp (N.min'_mem hN)).2
      have hsub : P ⊆ (Finset.range (K + 1)).image fun i => sfx (a + i) Z := by
        intro s hs
        obtain ⟨n, hn, rfl, hnD⟩ := hPZ s hs
        have han : a ≤ n :=
          N.min'_le n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnD⟩)
        refine Finset.mem_image.mpr ⟨min (n - a) K, Finset.mem_range.mpr (by omega), ?_⟩
        rcases le_total (n - a) K with h | h
        · rw [min_eq_left h, show a + (n - a) = n by omega]
        · rw [min_eq_right h, show a + K = K + a by omega, ← sfx_sfx,
            show n = (n - a) + a by omega, ← sfx_sfx, sfx_eq_blank hK (hDm.mp ha) le_rfl,
            sfx_eq_blank hK (hDm.mp ha) h]
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      simp
    · have hP : P = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun s hs => hN ?_
        obtain ⟨n, hn, -, hnD⟩ := hPZ s hs
        exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnD⟩⟩
      simp [hP]
  have hPD : P.card ≤ D.card := Finset.card_filter_le _ _
  have h1 : (D \ P).card = D.card - P.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  rw [h1, hX] at hcard
  have hmin : P.card ≤ min (t + 1) (K + 1) := le_min hP1 hP2
  generalize min (t + 1) (K + 1) = μ at *
  generalize P.card = p at *
  generalize D.card = d at *
  omega

/-- The lower bound at the tape extent: with a first halt at `t`, a good adapter has at
least `least M inp t` memories. -/
theorem least_le_of_good (ht : FirstHalt M inp t) {m : ℕ} {T : Adapter Q (Fin m)}
    (hT : (hardOf M inp).Good T) : least M inp t ≤ m :=
  card_le_of_good ht (tapeBound_tapeExtent M inp t) hT

end Lower

/-! ## The upper bound -/

section Upper

variable {Q : Type} [DecidableEq Q] [Inhabited Q]
variable (M : TM0.Machine Bool Q) (inp : List Bool) (t K nstar : ℕ)

/-- The path of depths: `path i` is the suffix of the stream at `nstar` from position
`K + 1 - i`. With a sharp bound at `nstar`, `path i` is blank exactly from position `i`. -/
private def path (i : ℕ) : ℕ → Out Q := sfx (K + 1 - i) (stream M inp nstar)

/-- The path streams that the last waiting memories carry. -/
private noncomputable def pathFinset : Finset (ℕ → Out Q) := by
  classical
  exact (Finset.range (min (t + 1) (K + 1))).image (path M inp K nstar)

/-- The other suffixes: one memory each. -/
private noncomputable def restFinset : Finset (ℕ → Out Q) := by
  classical
  exact suffixFinset M inp t K \ pathFinset M inp t K nstar

/-- The memories of the upper bound: a waiting memory for each time up to `t`, and a memory
for each suffix in `D` off the first `min (t + 1) (K + 1)` path streams of the configuration
at time `nstar`. -/
abbrev UMem : Type := Fin (t + 1) ⊕ {s // s ∈ restFinset M inp t K nstar}

/-- The memory that carries a suffix: the waiting memory `n` when the suffix is
`path (t - n)`, and its own memory otherwise. -/
private noncomputable def host (s : ℕ → Out Q) : UMem M inp t K nstar := by
  classical
  exact if h : ∃ n : Fin (t + 1), t - n.val < min (t + 1) (K + 1) ∧
      path M inp K nstar (t - n.val) = s then .inl h.choose
    else if hs : s ∈ restFinset M inp t K nstar then .inr ⟨s, hs⟩ else .inl 0

/-- The adapter of the upper bound. The waiting memory `n` waits to `min (n + 1) t`; when
`t - n < min (t + 1) (K + 1)`, its waiting output is the head of the path stream
`sfx (K + 1 - (t - n)) (stream M inp nstar)`, and otherwise the blank pair. A trigger at
`n` gives the header of the stream at time `n` and moves to the carrier of the suffix of
that stream from position 1. A suffix memory gives the head of its suffix and moves to the
carrier of the suffix from position 1. -/
noncomputable def up : Adapter Q (UMem M inp t K nstar) where
  init _ := .inl 0
  observe m _ := m
  choose m _ z :=
    match m, z with
    | .inl n, false =>
      (if t - n.val < min (t + 1) (K + 1) then path M inp K nstar (t - n.val) 0 else blankPair,
        .inl ⟨min (n.val + 1) t, by omega⟩)
    | .inl n, true => (stream M inp n 0, host M inp t K nstar (sfx 1 (stream M inp n)))
    | .inr s, _ => (s.1 0, host M inp t K nstar (sfx 1 s.1))
  receipt m _ := m

/-- The memories that carry a suffix. -/
private def Hosted : UMem M inp t K nstar → Prop
  | .inl n => t - n.val < min (t + 1) (K + 1)
  | .inr _ => True

/-- The suffix that a memory carries. -/
private def hstr : UMem M inp t K nstar → (ℕ → Out Q)
  | .inl n => path M inp K nstar (t - n.val)
  | .inr s => s.1

variable {M inp t K nstar}

omit [DecidableEq Q] in
private theorem path_mem (hn : nstar ≤ t) {i : ℕ} (hi : i < K + 1) :
    path M inp K nstar i ∈ suffixSet M inp t :=
  ⟨nstar, hn, K + 1 - i, by omega, rfl⟩

omit [DecidableEq Q] in
private theorem path_ne (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    (hsh : K = 0 ∨ stream M inp nstar K ≠ blankPair) {i i' : ℕ} (hii : i < i')
    (hi' : i' < K + 1) : path M inp K nstar i ≠ path M inp K nstar i' := by
  intro h
  have hK0 : K ≠ 0 := by omega
  have hne := hsh.resolve_left hK0
  have h1 := congrFun h (i' - 1)
  simp only [path, sfx] at h1
  rw [show i' - 1 + (K + 1 - i') = K by omega, stream_blank hK hn (by omega)] at h1
  exact hne h1.symm

omit [DecidableEq Q] in
private theorem path_injOn (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    (hsh : K = 0 ∨ stream M inp nstar K ≠ blankPair) :
    Set.InjOn (path M inp K nstar) (Finset.range (min (t + 1) (K + 1)) : Set ℕ) := by
  intro i hi i' hi' h
  simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd h (path_ne hK hn hsh hlt (by omega))
  · exact heq
  · exact absurd h.symm (path_ne hK hn hsh hgt (by omega))

omit [DecidableEq Q] in
private theorem pathFinset_subset (hK : TapeBound M inp t K) (hn : nstar ≤ t) :
    pathFinset M inp t K nstar ⊆ suffixFinset M inp t K := by
  classical
  intro s hs
  unfold pathFinset at hs
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
  exact (mem_suffixFinset hK).mpr (path_mem hn (by have := Finset.mem_range.mp hi; omega))

omit [DecidableEq Q] in
private theorem card_pathFinset (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    (hsh : K = 0 ∨ stream M inp nstar K ≠ blankPair) :
    (pathFinset M inp t K nstar).card = min (t + 1) (K + 1) := by
  classical
  unfold pathFinset
  rw [Finset.card_image_of_injOn (path_injOn hK hn hsh), Finset.card_range]

omit [DecidableEq Q] in
private theorem card_restFinset (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    (hsh : K = 0 ∨ stream M inp nstar K ≠ blankPair) :
    (restFinset M inp t K nstar).card =
      (suffixFinset M inp t K).card - min (t + 1) (K + 1) := by
  classical
  unfold restFinset
  rw [Finset.card_sdiff_of_subset (pathFinset_subset hK hn), card_pathFinset hK hn hsh]

omit [DecidableEq Q] in
private theorem sfx_path_succ {i : ℕ} (hi : i + 1 ≤ K + 1) :
    sfx 1 (path M inp K nstar (i + 1)) = path M inp K nstar i := by
  rw [path, path, sfx_sfx]
  congr 1
  omega

omit [DecidableEq Q] in
private theorem sfx_path_zero (hK : TapeBound M inp t K) (hn : nstar ≤ t) :
    sfx 1 (path M inp K nstar 0) = path M inp K nstar 0 := by
  funext i
  simp only [path, sfx]
  rw [stream_blank hK hn (by omega), stream_blank hK hn (by omega)]

omit [DecidableEq Q] in
private theorem host_spec (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    {s : ℕ → Out Q} (hs : s ∈ suffixSet M inp t) :
    Hosted M inp t K nstar (host M inp t K nstar s) ∧
      hstr M inp t K nstar (host M inp t K nstar s) = s := by
  classical
  unfold host
  split_ifs with h1 h2
  · exact h1.choose_spec
  · exact ⟨trivial, rfl⟩
  · exfalso
    have hsD : s ∈ suffixFinset M inp t K := (mem_suffixFinset hK).mpr hs
    have hsP : s ∈ pathFinset M inp t K nstar := by
      by_contra hsP
      exact h2 (by unfold restFinset; exact Finset.mem_sdiff.mpr ⟨hsD, hsP⟩)
    unfold pathFinset at hsP
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hsP
    have hi' := Finset.mem_range.mp hi
    exact h1 ⟨⟨t - i, by omega⟩, by simp only; omega,
      by simp only; rw [show t - (t - i) = i by omega]⟩

omit [DecidableEq Q] in
private theorem waitStep_inl (n : Fin (t + 1)) :
    waitStep (up M inp t K nstar) (.inl n) = .inl ⟨min (n.val + 1) t, by omega⟩ := rfl

omit [DecidableEq Q] in
private theorem step_spec (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    {y : UMem M inp t K nstar} (hy : Hosted M inp t K nstar y) :
    ((up M inp t K nstar).choose y () false).1 = hstr M inp t K nstar y 0 ∧
      Hosted M inp t K nstar (waitStep (up M inp t K nstar) y) ∧
      hstr M inp t K nstar (waitStep (up M inp t K nstar) y) =
        sfx 1 (hstr M inp t K nstar y) := by
  classical
  cases y with
  | inl n =>
    simp only [Hosted] at hy
    refine ⟨?_, ?_, ?_⟩
    · show (if t - n.val < min (t + 1) (K + 1) then path M inp K nstar (t - n.val) 0
        else blankPair) = _
      rw [if_pos hy]
      rfl
    · rw [waitStep_inl]
      simp only [Hosted]
      omega
    · rw [waitStep_inl]
      simp only [hstr]
      rcases Nat.lt_or_ge n.val t with h | h
      · rw [show t - n.val = (t - min (n.val + 1) t) + 1 by omega, sfx_path_succ (by omega)]
      · rw [show t - min (n.val + 1) t = 0 by omega, show t - n.val = 0 by omega,
          sfx_path_zero hK hn]
  | inr s =>
    have hsD : s.1 ∈ suffixSet M inp t := by
      have := s.2
      unfold restFinset at this
      exact (mem_suffixFinset hK).mp (Finset.mem_sdiff.mp this).1
    exact ⟨rfl, host_spec hK hn (sfx_mem hsD 1)⟩

omit [DecidableEq Q] in
private theorem wstream_up (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    {y : UMem M inp t K nstar} (hy : Hosted M inp t K nstar y) :
    wstream (up M inp t K nstar) y = hstr M inp t K nstar y := by
  funext k
  induction k generalizing y with
  | zero => exact (step_spec hK hn hy).1
  | succ k ih =>
    obtain ⟨-, hw, hs⟩ := step_spec hK hn hy
    have := ih hw
    simp only [wstream, Function.iterate_succ_apply] at this ⊢
    rw [this, hs]
    rfl

omit [DecidableEq Q] in
private theorem memAt_up (n : ℕ) : memAt (up M inp t K nstar) n = .inl ⟨min n t, by omega⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [memAt, Function.iterate_succ_apply', ← memAt, ih, waitStep_inl]
    simp only [Sum.inl.injEq, Fin.mk.injEq]
    omega

omit [DecidableEq Q] in
/-- With a halt at `t` and a tape bound `K`, the adapter `up` has the genuine responses,
for each `nstar ≤ t`. -/
theorem response_up (hh : (TM0.step M (run M inp t)).isNone = true) (hK : TapeBound M inp t K)
    (hn : nstar ≤ t) (n : ℕ) : response (up M inp t K nstar) n = stream M inp n := by
  have hmin : stream M inp (min n t) = stream M inp n := by
    unfold stream
    rw [run_min hh]
  have hsfx : sfx 1 (response (up M inp t K nstar) n) = sfx 1 (stream M inp n) := by
    rw [sfx_response, memAt_up]
    have hmem : sfx 1 (stream M inp (min n t)) ∈ suffixSet M inp t :=
      ⟨min n t, Nat.min_le_right n t, 1, le_rfl, rfl⟩
    obtain ⟨hh1, hh2⟩ := host_spec hK hn hmem
    show wstream (up M inp t K nstar) (host M inp t K nstar (sfx 1 (stream M inp (min n t)))) = _
    rw [wstream_up hK hn hh1, hh2, hmin]
  funext k
  cases k with
  | zero =>
    rw [response, memAt_up]
    show stream M inp (min n t) 0 = _
    rw [hmin]
  | succ k => exact congrFun hsfx k

/-- With a halt at `t` and a tape bound `K`, the adapter `up` is good, for each
`nstar ≤ t`. -/
theorem good_up (hh : (TM0.step M (run M inp t)).isNone = true) (hK : TapeBound M inp t K)
    (hn : nstar ≤ t) : (hardOf M inp).Good (up M inp t K nstar) :=
  good_iff_response.mpr (response_up hh hK hn)

omit [DecidableEq Q] in
private theorem card_UMem (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    (hsh : K = 0 ∨ stream M inp nstar K ≠ blankPair) :
    Fintype.card (UMem M inp t K nstar) =
      t + 1 + ((suffixFinset M inp t K).card - min (t + 1) (K + 1)) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_restFinset hK hn hsh]

/-- The upper bound: with a halt at `t` and a tape bound `K` that is sharp at `nstar ≤ t`
(`K = 0`, or the stream at `nstar` has a mark at position `K`), some good adapter has at
most `t + 1 + |D| - min (t + 1) (K + 1)` memories: `up`, renamed onto `Fin`. -/
theorem exactWithin_up (hh : (TM0.step M (run M inp t)).isNone = true)
    (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    (hsh : K = 0 ∨ stream M inp nstar K ≠ .pair false false) :
    (hardOf M inp).ExactWithin (t + 1 + suffixCount M inp t - min (t + 1) (K + 1)) := by
  classical
  rw [suffixCount_eq hK]
  refine ⟨Fintype.card (UMem M inp t K nstar), ?_,
    (up M inp t K nstar).relabel (Fintype.equivFin _), good_relabel (good_up hh hK hn) _⟩
  have hsub := Finset.card_le_card (pathFinset_subset hK hn)
  rw [card_pathFinset hK hn hsh] at hsub
  rw [card_UMem hK hn hsh]
  omega

end Upper

/-! ## The least memory -/

section Main

variable {Q : Type} [DecidableEq Q] [Inhabited Q] {M : TM0.Machine Bool Q} {inp : List Bool}
  {t : ℕ}

/-- Existence: after a halt at `t`, some good adapter has at most `least M inp t`
memories. Only the halt at `t` is used, not its minimality. -/
theorem exactWithin_least (hh : (TM0.step M (run M inp t)).isNone = true) :
    (hardOf M inp).ExactWithin (least M inp t) := by
  obtain ⟨nstar, hn, hsh⟩ : ∃ nstar ≤ t, tapeExtent M inp t = 0 ∨
      stream M inp nstar (tapeExtent M inp t) ≠ .pair false false := by
    rcases tapeExtent_sharp M inp t with h | ⟨n, hn, hne⟩
    · exact ⟨0, Nat.zero_le _, Or.inl h⟩
    · exact ⟨n, hn, Or.inr hne⟩
  exact exactWithin_up hh (tapeBound_tapeExtent M inp t) hn hsh

/-- The least memory of a halting hard instance: with a first halt at `t`, a good adapter
with at most `m` memories exists exactly when `least M inp t ≤ m`. -/
theorem leastMemory (ht : FirstHalt M inp t) (m : ℕ) :
    (hardOf M inp).ExactWithin m ↔ least M inp t ≤ m := by
  constructor
  · rintro ⟨m', hm', T, hT⟩
    exact (least_le_of_good ht hT).trans hm'
  · intro hm
    exact (exactWithin_least ht.1).mono hm

omit [DecidableEq Q] in
/-- The full path has `K + 1` distinct suffixes, so `K + 1 ≤ |D|` for a sharp bound. -/
private theorem card_suffixFinset_ge {K nstar : ℕ} (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    (hsh : K = 0 ∨ stream M inp nstar K ≠ blankPair) :
    K + 1 ≤ (suffixFinset M inp t K).card := by
  classical
  have hinj : Set.InjOn (path M inp K nstar) (Finset.range (K + 1) : Set ℕ) := by
    intro i hi i' hi' h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · exact absurd h (path_ne hK hn hsh hlt hi')
    · exact heq
    · exact absurd h.symm (path_ne hK hn hsh hgt hi)
  have hsub : (Finset.range (K + 1)).image (path M inp K nstar) ⊆ suffixFinset M inp t K := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    exact (mem_suffixFinset hK).mpr (path_mem hn (Finset.mem_range.mp hi))
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at this

omit [DecidableEq Q] in
/-- `K* + 1 ≤ |D|`: the path of the sharp configuration. -/
private theorem tapeExtent_succ_le_suffixCount (M : TM0.Machine Bool Q) (inp : List Bool)
    (t : ℕ) : tapeExtent M inp t + 1 ≤ suffixCount M inp t := by
  have hK := tapeBound_tapeExtent M inp t
  rw [suffixCount_eq hK]
  rcases tapeExtent_sharp M inp t with h | ⟨n, hn, hne⟩
  · exact card_suffixFinset_ge (nstar := 0) hK (Nat.zero_le _) (Or.inl h)
  · exact card_suffixFinset_ge hK hn (Or.inr hne)

omit [DecidableEq Q] in
/-- The bracket `max (t + 1) (K* + 1) ≤ least M inp t ≤ (t + 1) * (K* + 1)`. The upper end
is below the trace bound `(t + 1) * (K* + 2)` of `exactWithin_trace`. -/
theorem least_bounds (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) :
    max (t + 1) (tapeExtent M inp t + 1) ≤ least M inp t ∧
      least M inp t ≤ (t + 1) * (tapeExtent M inp t + 1) := by
  have hle := suffixCount_le (tapeBound_tapeExtent M inp t)
  have hge := tapeExtent_succ_le_suffixCount M inp t
  rw [least, Nat.mul_succ]
  generalize suffixCount M inp t = d at *
  generalize (t + 1) * tapeExtent M inp t = p at *
  constructor <;> omega

omit [DecidableEq Q] in
/-- The lower bound `t + 1` holds with equality exactly when `|D| = K* + 1` and `K* ≤ t`. -/
theorem least_eq_succ_iff (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) :
    least M inp t = t + 1 ↔
      suffixCount M inp t = tapeExtent M inp t + 1 ∧ tapeExtent M inp t ≤ t := by
  have h := tapeExtent_succ_le_suffixCount M inp t
  rw [least]
  generalize suffixCount M inp t = d at *
  generalize tapeExtent M inp t = k at *
  omega

end Main

/-! ## A decidable form -/

section Compute

variable {Q : Type} [Inhabited Q]

/-- A half tape is blank from distance `K`. -/
private def HalfBlank (K : ℕ) (l : ListBlank Bool) : Prop := ∀ k, K ≤ k → l.nth k = false

private theorem halfBlank_mono {K K' : ℕ} {l : ListBlank Bool} (h : HalfBlank K l)
    (hK : K ≤ K') : HalfBlank K' l := fun k hk => h k (by omega)

private theorem halfBlank_cons {K : ℕ} {l : ListBlank Bool} (h : HalfBlank K l) (a : Bool) :
    HalfBlank (K + 1) (l.cons a) := by
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [ListBlank.nth_succ, ListBlank.tail_cons]
  exact h k (by omega)

private theorem halfBlank_tail {K : ℕ} {l : ListBlank Bool} (h : HalfBlank K l) :
    HalfBlank K l.tail := fun k hk => by
  rw [← ListBlank.nth_succ]
  exact h _ (by omega)

private theorem halfBlank_mk (l : List Bool) : HalfBlank l.length (ListBlank.mk l) :=
  fun k hk => by
    rw [ListBlank.nth_mk]
    exact List.getI_eq_default _ hk

/-- The tape extent grows by at most one per step. -/
private theorem halfBlank_next (M : TM0.Machine Bool Q) {K : ℕ} {c : TM0.Cfg Bool Q}
    (h : HalfBlank K c.Tape.left ∧ HalfBlank K c.Tape.right) :
    HalfBlank (K + 1) (next M c).Tape.left ∧ HalfBlank (K + 1) (next M c).Tape.right := by
  obtain ⟨q, ⟨a, L, R⟩⟩ := c
  obtain ⟨hL, hR⟩ := h
  unfold next
  cases hM : M q a with
  | none =>
    simp only [TM0.step, hM, Option.map_none, Option.getD_none]
    exact ⟨halfBlank_mono hL (by omega), halfBlank_mono hR (by omega)⟩
  | some p =>
    obtain ⟨q', st⟩ := p
    cases st with
    | move d =>
      cases d with
      | left =>
        simp only [TM0.step, hM, Option.map_some, Option.getD_some, Tape.move]
        exact ⟨halfBlank_mono (halfBlank_tail hL) (by omega), halfBlank_cons hR a⟩
      | right =>
        simp only [TM0.step, hM, Option.map_some, Option.getD_some, Tape.move]
        exact ⟨halfBlank_cons hL a, halfBlank_mono (halfBlank_tail hR) (by omega)⟩
    | write b =>
      simp only [TM0.step, hM, Option.map_some, Option.getD_some, Tape.write]
      exact ⟨halfBlank_mono hL (by omega), halfBlank_mono hR (by omega)⟩

/-- The reach bound: `inp.length + t` is a tape bound up to time `t`, because the tape
extent grows by at most one per step. -/
theorem tapeBound_reach (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) :
    TapeBound M inp t (inp.length + t) := by
  have hrun : ∀ n, HalfBlank (inp.length + n) (run M inp n).Tape.left ∧
      HalfBlank (inp.length + n) (run M inp n).Tape.right := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun k _ => ?_, ?_⟩
      · show (ListBlank.mk ([] : List Bool)).nth k = false
        rw [ListBlank.nth_mk]
        exact List.getI_eq_default _ (by simp)
      · show HalfBlank _ (ListBlank.mk inp).tail
        exact halfBlank_mono (halfBlank_tail (halfBlank_mk inp)) (by omega)
    | succ n ih =>
      have := halfBlank_next M ih
      rw [run, Function.iterate_succ_apply', ← run]
      exact ⟨halfBlank_mono this.1 (by omega), halfBlank_mono this.2 (by omega)⟩
  intro n hn k hk
  obtain ⟨hL, hR⟩ := hrun n
  show Out.pair _ _ = _
  rw [hL k (by omega), hR k (by omega)]

/-- The tape extent within a bound `B`: the last marked position up to `B`. -/
private def extentWithin [DecidableEq Q] (M : TM0.Machine Bool Q) (inp : List Bool)
    (t B : ℕ) : ℕ :=
  Nat.findGreatest (fun i => 1 ≤ i ∧ ∃ n ≤ t, stream M inp n i ≠ blankPair) B

variable {M : TM0.Machine Bool Q} {inp : List Bool} {t : ℕ}

private theorem tapeExtent_eq_extentWithin [DecidableEq Q] {B : ℕ}
    (hB : TapeBound M inp t B) : tapeExtent M inp t = extentWithin M inp t B := by
  apply tapeExtent_eq
  · intro n hn k hk
    by_contra hne
    rcases le_or_gt (k + 1) B with h | h
    · have := Nat.le_findGreatest (P := fun i => 1 ≤ i ∧ ∃ n ≤ t, stream M inp n i ≠ blankPair)
        h ⟨by omega, n, hn, hne⟩
      unfold extentWithin at hk
      omega
    · exact hne (hB n hn k (by omega))
  · rcases Nat.eq_zero_or_pos (extentWithin M inp t B) with h | h
    · exact Or.inl h
    · have := Nat.findGreatest_of_ne_zero
        (P := fun i => 1 ≤ i ∧ ∃ n ≤ t, stream M inp n i ≠ blankPair) (n := B)
        (m := extentWithin M inp t B) rfl (by omega)
      exact Or.inr this.2

/-- The decidable form of the least memory. With `E` the last marked stream position up to
`inp.length + t` (the tape extent, by `tapeBound_reach`), it is `t + 1 + w - min (t + 1)
(E + 1)`, where `w` counts the distinct windows of length `E` of the suffixes
`sfx (j + 1) (stream M inp n)` with `n ≤ t` and `j ≤ E`. -/
def leastCompute [DecidableEq Q] (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) : ℕ :=
  t + 1 + (windows M inp t (extentWithin M inp t (inp.length + t))).card -
    min (t + 1) (extentWithin M inp t (inp.length + t) + 1)

/-- `least` is computable: it is `leastCompute`. -/
theorem least_eq_compute [DecidableEq Q] : least M inp t = leastCompute M inp t := by
  have hK := tapeBound_tapeExtent M inp t
  rw [least, suffixCount_eq hK, ← card_windows hK, leastCompute,
    ← tapeExtent_eq_extentWithin (tapeBound_reach M inp t)]

/-- The least memory, in decidable form: with a first halt at `t`, a good adapter with at
most `m` memories exists exactly when `leastCompute M inp t ≤ m`. -/
theorem leastMemory_compute [DecidableEq Q] (ht : FirstHalt M inp t) (m : ℕ) :
    (hardOf M inp).ExactWithin m ↔ leastCompute M inp t ≤ m := by
  rw [leastMemory ht, least_eq_compute]

end Compute

/-! ## The locality bound -/

section Locality

variable {Q : Type} [Inhabited Q]

/-- The head-offset invariant at time `n` with head cell `h` (the start cell is 0): `h` is
in `[-n, n]`, the left half is blank from distance `h + n - 1`, and the right half is the
input at each cell that no step before `n` reaches. -/
def Offset (inp : List Bool) (n : ℕ) (h : ℤ) (c : TM0.Cfg Bool Q) : Prop :=
  -(n : ℤ) ≤ h ∧ h ≤ n ∧
    (∀ k : ℕ, h + n - 1 ≤ k → c.Tape.left.nth k = false) ∧
    (∀ k : ℕ, (n : ℤ) ≤ h + 1 + k → c.Tape.right.nth k = inp.getI (h + 1 + k).toNat)

private theorem offset_init (inp : List Bool) :
    Offset inp 0 0 (TM0.init inp : TM0.Cfg Bool Q) := by
  refine ⟨le_rfl, le_rfl, fun k _ => ?_, fun k _ => ?_⟩
  · show (ListBlank.mk ([] : List Bool)).nth k = false
    rw [ListBlank.nth_mk]
    exact List.getI_eq_default _ (by simp)
  · show (ListBlank.mk inp).tail.nth k = _
    rw [← ListBlank.nth_succ, ListBlank.nth_mk]
    congr 1
    omega

private theorem offset_next (M : TM0.Machine Bool Q) {inp : List Bool} {n : ℕ} {h : ℤ}
    {c : TM0.Cfg Bool Q} (hc : Offset inp n h c) : ∃ h', Offset inp (n + 1) h' (next M c) := by
  obtain ⟨q, ⟨a, L, R⟩⟩ := c
  obtain ⟨h1, h2, hL, hR⟩ := hc
  unfold next
  cases hM : M q a with
  | none =>
    simp only [TM0.step, hM, Option.map_none, Option.getD_none]
    refine ⟨h, by push_cast; omega, by push_cast; omega,
      fun k hk => hL k (by push_cast at hk; omega),
      fun k hk => hR k (by push_cast at hk; omega)⟩
  | some p =>
    obtain ⟨q', st⟩ := p
    cases st with
    | move d =>
      cases d with
      | left =>
        simp only [TM0.step, hM, Option.map_some, Option.getD_some, Tape.move]
        refine ⟨h - 1, by push_cast; omega, by push_cast; omega, fun k hk => ?_, fun k hk => ?_⟩
        · show L.tail.nth k = false
          rw [← ListBlank.nth_succ]
          exact hL (k + 1) (by push_cast at hk ⊢; omega)
        · show (ListBlank.cons a R).nth k = _
          push_cast at hk
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [ListBlank.nth_succ, ListBlank.tail_cons, hR k (by push_cast at hk ⊢; omega)]
          congr 2
          push_cast
          omega
      | right =>
        simp only [TM0.step, hM, Option.map_some, Option.getD_some, Tape.move]
        refine ⟨h + 1, by push_cast; omega, by push_cast; omega, fun k hk => ?_, fun k hk => ?_⟩
        · show (ListBlank.cons a L).nth k = false
          push_cast at hk
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [ListBlank.nth_succ, ListBlank.tail_cons]
          exact hL k (by omega)
        · show R.tail.nth k = _
          rw [← ListBlank.nth_succ, hR (k + 1) (by push_cast at hk ⊢; omega)]
          congr 2
          push_cast
          omega
    | write b =>
      simp only [TM0.step, hM, Option.map_some, Option.getD_some, Tape.write]
      refine ⟨h, by push_cast; omega, by push_cast; omega,
        fun k hk => hL k (by push_cast at hk; omega),
        fun k hk => hR k (by push_cast at hk; omega)⟩

/-- Each configuration of a run has a head offset: induction on the time, with a case split
on the row (halt, write, left move, right move). -/
theorem offset_run (M : TM0.Machine Bool Q) (inp : List Bool) (n : ℕ) :
    ∃ h, Offset inp n h (run M inp n) := by
  induction n with
  | zero => exact ⟨0, offset_init inp⟩
  | succ n ih =>
    obtain ⟨h, hh⟩ := ih
    obtain ⟨h', hh'⟩ := offset_next M hh
    refine ⟨h', ?_⟩
    rw [run, Function.iterate_succ_apply', ← run]
    exact hh'

/-- The stream with a blank left half that reads the input from cell `b`:
`farStream inp b i = .pair false (inp.getI (b + i))`. -/
def farStream (inp : List Bool) (b : ℕ) : ℕ → Out Q := fun i => .pair false (inp.getI (b + i))

/-- A far suffix: for `j > 2 * n`, the suffix from position `j` of the stream at time `n`
has a blank left half and reads the input from some cell `b > n`. -/
theorem sfx_far (M : TM0.Machine Bool Q) (inp : List Bool) {n j : ℕ} (hj : 2 * n < j) :
    ∃ b, n < b ∧ sfx j (stream M inp n) = farStream inp b := by
  obtain ⟨h, h1, h2, hL, hR⟩ := offset_run M inp n
  refine ⟨(h + j).toNat, by omega, ?_⟩
  funext i
  obtain ⟨p, hp⟩ : ∃ p, i + j = p + 1 := ⟨i + j - 1, by omega⟩
  simp only [sfx, stream, farStream, hp, enc]
  rw [hL p (by omega), hR p (by omega)]
  congr 2
  omega

/-- The input is blank beyond the tape extent. -/
private theorem getI_of_extent (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) {c : ℕ}
    (hc : tapeExtent M inp t + 1 ≤ c) : inp.getI c = false := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  have := tapeBound_tapeExtent M inp t 0 (Nat.zero_le _) k (by omega)
  simp only [run, Function.iterate_zero, id, enc, TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk'_right,
    Out.pair.injEq] at this
  rw [← this.2, ← ListBlank.nth_succ, ListBlank.nth_mk]

/-- The near suffixes, as a list. -/
private noncomputable def nearList (M : TM0.Machine Bool Q) (inp : List Bool) (t K : ℕ) :
    List (ℕ → Out Q) :=
  (List.range (t + 1)).flatMap fun n => (List.range (min (2 * n) K)).map fun j =>
    sfx (j + 1) (stream M inp n)

/-- The locality bound: `|D| ≤ K* + 1 + Σ_{n ≤ t} min (2 * n) K*`. A suffix from a position
above `min (2 * n) K*` of the stream at time `n` is a far stream `farStream inp b` with
`1 ≤ b ≤ K*`, or the blank stream. -/
theorem suffixCount_le_local (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) :
    suffixCount M inp t ≤ tapeExtent M inp t + 1 +
      ((List.range (t + 1)).map fun n => min (2 * n) (tapeExtent M inp t)).sum := by
  classical
  set K := tapeExtent M inp t with hKdef
  have hK := tapeBound_tapeExtent M inp t
  rw [suffixCount_eq hK]
  set A : Finset (ℕ → Out Q) := insert (fun _ => blankPair)
    ((Finset.range K).image fun b => farStream inp (b + 1))
  set B : Finset (ℕ → Out Q) := (nearList M inp t K).toFinset
  have hsub : suffixFinset M inp t K ⊆ A ∪ B := by
    intro s hs
    rw [mem_suffixFinset hK] at hs
    obtain ⟨n, hn, j, hj, rfl⟩ := hs
    rcases le_or_gt j (min (2 * n) K) with h | h
    · refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
        ⟨n, List.mem_range.mpr (by omega),
          List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩⟩))
      rw [Nat.sub_add_cancel hj]
    · refine Finset.mem_union_left _ ?_
      rcases lt_or_ge K j with hjK | hjK
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        funext i
        exact stream_blank hK hn (by omega)
      · have h2n : 2 * n < j := by omega
        obtain ⟨b, hb, hbs⟩ := sfx_far M inp h2n
        rw [hbs]
        rcases le_or_gt b K with hbK | hbK
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨b - 1, Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel (by omega)]⟩)
        · refine Finset.mem_insert.mpr (Or.inl ?_)
          funext i
          simp only [farStream]
          rw [getI_of_extent M inp t (by omega)]
  have hA : A.card ≤ K + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := Finset.range K)
      (f := fun b => farStream (Q := Q) inp (b + 1))
    simp only [Finset.card_range] at this
    omega
  have hB : B.card ≤ ((List.range (t + 1)).map fun n => min (2 * n) K).sum := by
    refine (List.toFinset_card_le _).trans (le_of_eq ?_)
    simp only [nearList, List.length_flatMap, List.length_map, List.length_range]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

private theorem sum_two_mul (t K : ℕ) :
    ((List.range (t + 1)).map fun n => min (2 * n) K).sum ≤ t * (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hm : min (2 * (t + 1)) K ≤ 2 * (t + 1) := Nat.min_le_left _ _
    have e : (t + 1) * (t + 1 + 1) = t * (t + 1) + 2 * (t + 1) := by
      rw [Nat.mul_succ, Nat.succ_mul]
      generalize t * (t + 1) = p
      omega
    rw [e]
    generalize t * (t + 1) = p at *
    omega

/-- The least memory is at most `1 + K* + t * (t + 1)` when `t ≤ K*`: linear in `K*` for a
fixed `t`, against the bound `(t + 1) * (K* + 1)` of `least_bounds`. -/
theorem least_le_local (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ)
    (hKt : t ≤ tapeExtent M inp t) : least M inp t ≤ 1 + tapeExtent M inp t + t * (t + 1) := by
  have h1 := suffixCount_le_local M inp t
  have h2 := sum_two_mul t (tapeExtent M inp t)
  rw [least]
  generalize ((List.range (t + 1)).map fun n => min (2 * n) (tapeExtent M inp t)).sum = σ at *
  generalize suffixCount M inp t = d at *
  generalize tapeExtent M inp t = k at *
  generalize t * (t + 1) = p at *
  omega

end Locality

end Minerva.Transition.Adapter.Hard.Least

/-- info: 'Minerva.Transition.Adapter.Hard.Least.stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.stream

/-- info: 'Minerva.Transition.Adapter.Hard.Least.sfx' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.sfx

/-- info: 'Minerva.Transition.Adapter.Hard.Least.suffixSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.suffixSet

/-- info: 'Minerva.Transition.Adapter.Hard.Least.tapeExtent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.tapeExtent

/-- info: 'Minerva.Transition.Adapter.Hard.Least.suffixSet_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.suffixSet_finite

/-- info: 'Minerva.Transition.Adapter.Hard.Least.tapeBound_tapeExtent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.tapeBound_tapeExtent

/-- info: 'Minerva.Transition.Adapter.Hard.Least.tapeExtent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.tapeExtent_le

/-- info: 'Minerva.Transition.Adapter.Hard.Least.tapeExtent_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.tapeExtent_sharp

/-- info: 'Minerva.Transition.Adapter.Hard.Least.suffixCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.suffixCount

/-- info: 'Minerva.Transition.Adapter.Hard.Least.least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.least

/-- info: 'Minerva.Transition.Adapter.Hard.Least.suffixCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.suffixCount_le

/-- info: 'Minerva.Transition.Adapter.Hard.Least.wstream' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.wstream

/-- info: 'Minerva.Transition.Adapter.Hard.Least.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.realize

/-- info: 'Minerva.Transition.Adapter.Hard.Least.card_le_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.card_le_of_good

/-- info: 'Minerva.Transition.Adapter.Hard.Least.least_le_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.least_le_of_good

/-- info: 'Minerva.Transition.Adapter.Hard.Least.UMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.UMem

/-- info: 'Minerva.Transition.Adapter.Hard.Least.up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.up

/-- info: 'Minerva.Transition.Adapter.Hard.Least.response_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.response_up

/-- info: 'Minerva.Transition.Adapter.Hard.Least.good_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.good_up

/-- info: 'Minerva.Transition.Adapter.Hard.Least.exactWithin_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.exactWithin_up

/-- info: 'Minerva.Transition.Adapter.Hard.Least.exactWithin_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.exactWithin_least

/-- info: 'Minerva.Transition.Adapter.Hard.Least.leastMemory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.leastMemory

/-- info: 'Minerva.Transition.Adapter.Hard.Least.least_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.least_bounds

/-- info: 'Minerva.Transition.Adapter.Hard.Least.least_eq_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.least_eq_succ_iff

/-- info: 'Minerva.Transition.Adapter.Hard.Least.tapeBound_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.tapeBound_reach

/-- info: 'Minerva.Transition.Adapter.Hard.Least.leastCompute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.leastCompute

/-- info: 'Minerva.Transition.Adapter.Hard.Least.least_eq_compute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.least_eq_compute

/-- info: 'Minerva.Transition.Adapter.Hard.Least.leastMemory_compute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.leastMemory_compute

/-- info: 'Minerva.Transition.Adapter.Hard.Least.Offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.Offset

/-- info: 'Minerva.Transition.Adapter.Hard.Least.offset_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.offset_run

/-- info: 'Minerva.Transition.Adapter.Hard.Least.farStream' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.farStream

/-- info: 'Minerva.Transition.Adapter.Hard.Least.sfx_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.sfx_far

/-- info: 'Minerva.Transition.Adapter.Hard.Least.suffixCount_le_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.suffixCount_le_local

/-- info: 'Minerva.Transition.Adapter.Hard.Least.least_le_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Least.least_le_local

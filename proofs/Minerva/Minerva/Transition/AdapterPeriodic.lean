import Minerva.Transition.AdapterLeast

set_option autoImplicit false

/-!
# Finite exactness of a hard instance without a halt

 over the generic adapter model, continued from `Minerva.Transition.AdapterLeast`.
A hard instance `hardOf M inp` has a good adapter with finitely many memories exactly when
the run of `M` on `inp` returns to an earlier configuration (`finiteExact_iff_returns`).
A halt is one case: a halted run stutters, so it returns after one step. For a run that
first returns at time `t + 1` to the configuration of time `a`, the least memory is
`t + 1 + |D| - min (a + 1) (K* + 1)` (`leastMemory`), with `D` the suffix set and `K*` the
tape extent up to time `t`, as in `Minerva.Transition.AdapterLeast`. At `a = t` this is
`Least.least M inp t` by definition (`least_self`), and `leastMemory_of_firstHalt` reads
the law of `Least.leastMemory` from the general one.

Definitions. `Returns M inp`: some configuration of the run comes back, `run M inp (t + 1)
= run M inp a` with `a ≤ t`. `FirstReturn M inp a t` adds that the configurations up to
time `t` are pairwise distinct; then `t + 1` is the number of configurations of the run,
`a` is the length of the part before the cycle, and `t + 1 - a` is the period (a reading
of the definition, not stated as a theorem). `least M
inp a t` is `t + 1 + suffixCount M inp t - min (a + 1) (tapeExtent M inp t + 1)`. `UMem`
and `up` are the memories and the adapter of the upper bound: one waiting memory for each
time up to `t`, with the waiting step from `t` back to `a`, and one memory for each suffix
off the path of the configuration at time `nstar`.

Proofs. `exists_firstReturn`: a run that returns has a first return. `FirstReturn.unique`:
the two times of a first return are determined. `firstReturn_of_firstHalt`: a first halt at
`t` is a first return at `t` to `t`. `FirstReturn.gap`: two equal configurations lie on the
cycle, at least one period apart. `returns_of_good`: the trigger memories of a good adapter
over `Fin m` repeat, and equal trigger memories give equal responses, so the run returns.
`succ_le_of_good`: a good adapter has at least `t + 1` memories. `card_le_of_good`: a good
adapter has at least `t + 1 + |D| - min (a + 1) (K + 1)` memories, for each tape bound
`K`. The trigger memories are pairwise distinct up to their first repeat at `c`, back to
`c₀`; `gap` gives `a ≤ c₀` and `c₀ + (t + 1 - a) ≤ c`. Each suffix needs a memory of its
own. The trigger memories carry at most `min (c₀ + 1) (K + 1)` suffixes: their waiting
streams are the suffixes of one stream, a suffix shifted by `K` is blank, and a waiting
stream that repeats and is blank from some position is blank from `c₀`. `response_up`,
`good_up` and `exactWithin_up`: for a sharp tape bound the adapter `up` is good with that
many memories. `least_le_of_good`, `exactWithin_least` and `leastMemory` give the law at
`K*`. `least_of_blank`: when no tape up to time `t` has a mark, the least memory is
`t + 1`. `not_finiteExact_of_injective`: a run with pairwise distinct configurations has
no finite good adapter.

Not claimed. The module does not decide whether a run returns, and it states no
computability result for `FiniteExact` over a family of sources: a universal source (one
whose halting problem is undecidable) whose runs without a halt never return is not
constructed here. The worst case of `least` over the
sources with given `a`, `t` and `K*` is open, as for the halting case.

Evaluations. The module carries none; the examples are in
`Minerva.Transition.AdapterPeriodicExamples`.
-/

namespace Minerva.Transition.Adapter.Hard.Periodic

open Turing Least

section Defs

variable {Q : Type} [Inhabited Q]

/-- The run returns: the configuration of some time `a` comes back at a later time
`t + 1`. -/
def Returns (M : TM0.Machine Bool Q) (inp : List Bool) : Prop :=
  ∃ a t, a ≤ t ∧ run M inp (t + 1) = run M inp a

/-- The run first returns at time `t + 1`, to the configuration of time `a ≤ t`: the
configurations up to time `t` are pairwise distinct. -/
def FirstReturn (M : TM0.Machine Bool Q) (inp : List Bool) (a t : ℕ) : Prop :=
  a ≤ t ∧ run M inp (t + 1) = run M inp a ∧
    ∀ i ≤ t, ∀ j ≤ t, run M inp i = run M inp j → i = j

/-- The least memory of a hard instance whose run first returns at time `t + 1` to time
`a`: `t + 1 + |D| - min (a + 1) (K* + 1)`. -/
noncomputable def least (M : TM0.Machine Bool Q) (inp : List Bool) (a t : ℕ) : ℕ :=
  t + 1 + suffixCount M inp t - min (a + 1) (tapeExtent M inp t + 1)

/-- At `a = t` the least memory is the least memory of a halt at `t`. -/
theorem least_self (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) :
    least M inp t t = Least.least M inp t := rfl

end Defs

/-! ## Returns -/

section Run

variable {Q : Type} [Inhabited Q] {M : TM0.Machine Bool Q} {inp : List Bool} {a t p : ℕ}

private theorem run_add_period (h : run M inp (a + p) = run M inp a) (j : ℕ) :
    run M inp (a + j + p) = run M inp (a + j) := by
  rw [show a + j + p = a + p + j by omega, run_add, h, ← run_add]

private theorem run_add_mul (h : run M inp (a + p) = run M inp a) (j q : ℕ) :
    run M inp (a + j + p * q) = run M inp (a + j) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [show a + j + p * (q + 1) = a + (j + p * q) + p by rw [Nat.mul_succ]; omega,
      run_add_period h, ← Nat.add_assoc, ih]

private theorem run_mod (h : run M inp (a + p) = run M inp a) {n : ℕ} (hn : a ≤ n) :
    run M inp n = run M inp (a + (n - a) % p) := by
  rw [← run_add_mul h ((n - a) % p) ((n - a) / p)]
  congr 1
  have := Nat.mod_add_div (n - a) p
  omega

/-- A run that returns has a first return. -/
theorem exists_firstReturn (h : Returns M inp) : ∃ a t, FirstReturn M inp a t := by
  classical
  have hex : ∃ t, ∃ a, a ≤ t ∧ run M inp (t + 1) = run M inp a := by
    obtain ⟨a, t, hat, he⟩ := h
    exact ⟨t, a, hat, he⟩
  obtain ⟨a, hat, he⟩ := Nat.find_spec hex
  have key : ∀ i j, i < j → j ≤ Nat.find hex → run M inp i ≠ run M inp j := by
    intro i j hij hj heq
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact Nat.find_min hex (show j' < Nat.find hex by omega) ⟨i, by omega, heq.symm⟩
  refine ⟨a, Nat.find hex, hat, he, fun i hi j hj heq => ?_⟩
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd heq (key i j h1 hj)
  · exact h1
  · exact absurd heq.symm (key j i h1 hi)

/-- A first return is a return. -/
theorem FirstReturn.returns (h : FirstReturn M inp a t) : Returns M inp :=
  ⟨a, t, h.1, h.2.1⟩

/-- A run returns exactly when it has a first return. -/
theorem returns_iff : Returns M inp ↔ ∃ a t, FirstReturn M inp a t :=
  ⟨exists_firstReturn, fun ⟨_, _, h⟩ => h.returns⟩

/-- The two times of a first return are determined by the run. -/
theorem FirstReturn.unique {a' t' : ℕ} (h : FirstReturn M inp a t)
    (h' : FirstReturn M inp a' t') : a = a' ∧ t = t' := by
  have ht : t = t' := by
    rcases lt_trichotomy t t' with h1 | h1 | h1
    · have := h'.2.2 (t + 1) (by omega) a (by have := h.1; omega) h.2.1
      have := h.1
      omega
    · exact h1
    · have := h.2.2 (t' + 1) (by omega) a' (by have := h'.1; omega) h'.2.1
      have := h'.1
      omega
  subst ht
  exact ⟨h.2.2 a h.1 a' h'.1 (h.2.1.symm.trans h'.2.1), rfl⟩

/-- A first halt at `t` is a first return at `t + 1` to `t`: a halted run stutters. -/
theorem firstReturn_of_firstHalt (ht : FirstHalt M inp t) : FirstReturn M inp t t :=
  ⟨le_rfl, by rw [run_succ, next_of_halted ht.1], fun _ hi _ hj h => run_injOn ht hi hj h⟩

/-- Two equal configurations of a run with a first return lie on the cycle, at least one
period apart. -/
theorem FirstReturn.gap (h : FirstReturn M inp a t) {n n' : ℕ} (hlt : n < n')
    (he : run M inp n = run M inp n') : a ≤ n ∧ n + (t + 1 - a) ≤ n' := by
  obtain ⟨hat, hret, hinj⟩ := h
  obtain ⟨p, hp⟩ : ∃ p, a + p = t + 1 := ⟨t + 1 - a, by omega⟩
  have hp0 : 0 < p := by omega
  rw [← hp] at hret
  have hrep : ∀ k, a ≤ k → a + (k - a) % p ≤ t := fun k _ => by
    have := Nat.mod_lt (k - a) hp0
    omega
  have han : a ≤ n := by
    by_contra hna
    rcases Nat.lt_or_ge t n' with h1 | h1
    · have h2 := hinj n (by omega) _ (hrep n' (by omega))
        (he.trans (run_mod hret (by omega)))
      omega
    · have := hinj n (by omega) n' h1 he
      omega
  refine ⟨han, ?_⟩
  have h2 := hinj _ (hrep n han) _ (hrep n' (by omega))
    ((run_mod hret han).symm.trans (he.trans (run_mod hret (by omega))))
  have h3 : (n' - a - (n - a)) % p = 0 :=
    Nat.sub_mod_eq_zero_of_mod_eq (by omega)
  have h4 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h3)
  omega

end Run

/-! ## The lower bound -/

section Lower

variable {Q : Type} [DecidableEq Q] [Inhabited Q] {Mem : Type}

/-- The blank pair. -/
private abbrev blankPair : Out Q := .pair false false

omit [DecidableEq Q] [Inhabited Q] in
private theorem sfx_sfx (i j : ℕ) (s : ℕ → Out Q) : sfx i (sfx j s) = sfx (i + j) s := by
  funext k
  simp only [sfx]
  congr 1
  omega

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
private theorem sfx_response (T : Adapter Q Mem) (n : ℕ) :
    sfx 1 (response T n) = wstream T (T.choose (memAt T n) () true).2 := rfl

omit [DecidableEq Q] [Inhabited Q] in
private theorem memAt_add (T : Adapter Q Mem) (i n : ℕ) :
    memAt T (i + n) = (waitStep T)^[i] (memAt T n) := by
  simp only [memAt, Function.iterate_add_apply]

variable {M : TM0.Machine Bool Q} {inp : List Bool} {a t K : ℕ}

omit [DecidableEq Q] in
private theorem stream_blank (hK : TapeBound M inp t K) {n : ℕ} (hn : n ≤ t) {i : ℕ}
    (hi : K + 1 ≤ i) : stream M inp n i = blankPair := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact hK n hn k (by omega)

omit [DecidableEq Q] in
private theorem blank_of_mem (hK : TapeBound M inp t K) {s : ℕ → Out Q}
    (hs : s ∈ suffixSet M inp t) {i : ℕ} (hi : K ≤ i) : s i = blankPair := by
  obtain ⟨n, hn, j, hj, rfl⟩ := hs
  exact stream_blank hK hn (by omega)

omit [DecidableEq Q] in
private theorem sfx_eq_blank (hK : TapeBound M inp t K) {s : ℕ → Out Q}
    (hs : s ∈ suffixSet M inp t) {b : ℕ} (hb : K ≤ b) : sfx b s = fun _ => blankPair := by
  funext i
  exact blank_of_mem hK hs (by omega)

omit [DecidableEq Q] in
private theorem sfx_mem {s : ℕ → Out Q} (hs : s ∈ suffixSet M inp t) (i : ℕ) :
    sfx i s ∈ suffixSet M inp t := by
  obtain ⟨n, hn, j, hj, rfl⟩ := hs
  exact ⟨n, hn, i + j, by omega, sfx_sfx i j _⟩

omit [DecidableEq Q] [Inhabited Q] in
/-- A sequence of memories over `Fin m` repeats. -/
private theorem exists_repeat {m : ℕ} (f : ℕ → Fin m) : ∃ x y, x < y ∧ f x = f y := by
  by_contra hno
  exact not_injective_infinite_finite f fun x y he => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact hno ⟨x, y, h1, he⟩
    · exact hno ⟨y, x, h1, he.symm⟩

omit [DecidableEq Q] in
/-- Equal trigger memories give equal configurations. -/
private theorem run_eq_of_memAt {T : Adapter Q Mem}
    (hR : ∀ n, response T n = stream M inp n) {i j : ℕ} (h : memAt T i = memAt T j) :
    run M inp i = run M inp j := by
  have hr : response T i = response T j := by
    simp only [response]
    exact congrArg (respondFrom T) h
  rw [hR, hR] at hr
  exact enc_injective hr

/-- A good adapter with finitely many memories forces a return: two trigger memories are
equal, and equal trigger memories give equal responses. -/
theorem returns_of_good {m : ℕ} {T : Adapter Q (Fin m)} (hT : (hardOf M inp).Good T) :
    Returns M inp := by
  have hR : ∀ n, response T n = stream M inp n := good_iff_response.mp hT
  obtain ⟨x, y, hxy, he⟩ := exists_repeat (memAt T)
  exact ⟨x, y - 1, by omega, by
    rw [show y - 1 + 1 = y by omega]
    exact (run_eq_of_memAt hR he).symm⟩

/-- With a first return at `t + 1`, a good adapter has at least `t + 1` memories: the
trigger memories up to time `t` are pairwise distinct. -/
theorem succ_le_of_good (h : FirstReturn M inp a t) {m : ℕ} {T : Adapter Q (Fin m)}
    (hT : (hardOf M inp).Good T) : t + 1 ≤ m := by
  have hR : ∀ n, response T n = stream M inp n := good_iff_response.mp hT
  have hinj : Set.InjOn (memAt T) (Finset.range (t + 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact h.2.2 i (by omega) j (by omega) (run_eq_of_memAt hR hij)
  have := Finset.card_le_univ ((Finset.range (t + 1)).image (memAt T))
  rwa [Finset.card_image_of_injOn hinj, Finset.card_range, Fintype.card_fin] at this

/-- The lower bound: with a first return at time `t + 1` to time `a`, a good adapter of the
hard instance has at least `t + 1 + |D| - min (a + 1) (K + 1)` memories, for each tape
bound `K`. -/
theorem card_le_of_good (h : FirstReturn M inp a t) (hK : TapeBound M inp t K) {m : ℕ}
    {T : Adapter Q (Fin m)} (hT : (hardOf M inp).Good T) :
    t + 1 + suffixCount M inp t - min (a + 1) (K + 1) ≤ m := by
  classical
  have hR : ∀ n, response T n = stream M inp n := good_iff_response.mp hT
  unfold suffixCount
  set D := (suffixSet_finite M inp t).toFinset with hDdef
  have hDm : ∀ {s}, s ∈ D ↔ s ∈ suffixSet M inp t := Set.Finite.mem_toFinset _
  let g : (ℕ → Out Q) → Fin m := fun s =>
    if h : ∃ y, wstream T y = s then h.choose else T.init ()
  have hg : ∀ s ∈ D, wstream T (g s) = s := by
    intro s hs
    have h := realize hR (hDm.mp hs)
    simp only [g, dif_pos h]
    exact h.choose_spec
  have ginj : Set.InjOn g (D : Set (ℕ → Out Q)) := fun x hx y hy hxy => by
    rw [← hg x hx, ← hg y hy, hxy]
  -- The first repeat of the trigger memories.
  have hrep : ∃ c, ∃ c₀ < c, memAt T c₀ = memAt T c := by
    obtain ⟨x, y, hxy, he⟩ := exists_repeat (memAt T)
    exact ⟨y, x, hxy, he⟩
  obtain ⟨c₀, hc₀, hmem⟩ := Nat.find_spec hrep
  have hinj : Set.InjOn (memAt T) (Finset.range (Nat.find hrep) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact Nat.find_min hrep hj ⟨i, h1, hij⟩
    · exact Nat.find_min hrep hi ⟨j, h1, hij.symm⟩
  obtain ⟨hac, hpc⟩ := h.gap hc₀ (run_eq_of_memAt hR hmem)
  generalize Nat.find hrep = c at hc₀ hmem hinj hpc
  set X := (Finset.range c).image (memAt T) with hXdef
  have hX : X.card = c := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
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
  set Z := wstream T (memAt T 0) with hZdef
  have hPZ : ∀ s ∈ P, ∃ n < c, s = sfx n Z ∧ sfx n Z ∈ D := by
    intro s hs
    obtain ⟨hsD, hsX⟩ := Finset.mem_filter.mp hs
    obtain ⟨n, hn, hgn⟩ := Finset.mem_image.mp hsX
    have hsn : s = sfx n Z := by rw [← hg s hsD, ← hgn, wstream_memAt]
    exact ⟨n, Finset.mem_range.mp hn, hsn, hsn ▸ hsD⟩
  -- A suffix shifted by `K` is blank.
  have hP2 : P.card ≤ K + 1 := by
    set N := (Finset.range c).filter fun n => sfx n Z ∈ D
    by_cases hN : N.Nonempty
    · set b := N.min' hN
      have hb : sfx b Z ∈ D := (Finset.mem_filter.mp (N.min'_mem hN)).2
      have hsub : P ⊆ (Finset.range (K + 1)).image fun i => sfx (b + i) Z := by
        intro s hs
        obtain ⟨n, hn, rfl, hnD⟩ := hPZ s hs
        have hbn : b ≤ n :=
          N.min'_le n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hnD⟩)
        refine Finset.mem_image.mpr ⟨min (n - b) K, Finset.mem_range.mpr (by omega), ?_⟩
        rcases le_total (n - b) K with h' | h'
        · rw [min_eq_left h', show b + (n - b) = n by omega]
        · rw [min_eq_right h', show b + K = K + b by omega, ← sfx_sfx,
            show n = (n - b) + b by omega, ← sfx_sfx, sfx_eq_blank hK (hDm.mp hb) le_rfl,
            sfx_eq_blank hK (hDm.mp hb) h']
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      simp
    · have hP : P = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun s hs => hN ?_
        obtain ⟨n, hn, -, hnD⟩ := hPZ s hs
        exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hnD⟩⟩
      simp [hP]
  -- The waiting stream repeats from `c₀`, so a blank tail makes it blank from `c₀`.
  have hZ : ∀ k, Z k = (T.choose (memAt T k) () false).1 := fun _ => rfl
  have hper : ∀ r j, c₀ ≤ j → Z (j + (c - c₀) * r) = Z j := by
    intro r
    induction r with
    | zero => intro j _; rfl
    | succ r ih =>
      intro j hj
      rw [← ih j hj, hZ, hZ,
        show j + (c - c₀) * (r + 1) = (j + (c - c₀) * r - c₀) + c by
          rw [Nat.mul_succ]; omega,
        memAt_add, ← hmem, ← memAt_add]
      congr 3
      omega
  have hP1 : P.card ≤ c₀ + 1 := by
    have hsub : P ⊆ (Finset.range (c₀ + 1)).image fun i => sfx i Z := by
      intro s hs
      obtain ⟨n, hn, rfl, hnD⟩ := hPZ s hs
      refine Finset.mem_image.mpr ⟨min n c₀, Finset.mem_range.mpr (by omega), ?_⟩
      rcases le_total n c₀ with h' | h'
      · rw [min_eq_left h']
      · rw [min_eq_right h']
        have hblank : ∀ j, c₀ ≤ j → Z j = blankPair := by
          intro j hj
          rw [← hper (n + K) j hj]
          have := blank_of_mem hK (hDm.mp hnD)
            (show K ≤ j + (c - c₀) * (n + K) - n by
              have : n + K ≤ (c - c₀) * (n + K) := Nat.le_mul_of_pos_left _ (by omega)
              omega)
          simp only [sfx] at this
          rwa [show j + (c - c₀) * (n + K) - n + n = j + (c - c₀) * (n + K) by
            have : n + K ≤ (c - c₀) * (n + K) := Nat.le_mul_of_pos_left _ (by omega)
            omega] at this
        funext k
        simp only [sfx]
        rw [hblank _ (by omega), hblank _ (by omega)]
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    simp
  have hPD : P.card ≤ D.card := Finset.card_filter_le _ _
  have h1 : (D \ P).card = D.card - P.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  rw [h1, hX] at hcard
  have hat := h.1
  generalize P.card = q at *
  generalize D.card = d at *
  omega

end Lower

/-! ## The upper bound -/

section Upper

variable {Q : Type} [DecidableEq Q] [Inhabited Q]
variable (M : TM0.Machine Bool Q) (inp : List Bool) (a t K nstar : ℕ)

/-- The path of depths: `path i` is the suffix of the stream at `nstar` from position
`K + 1 - i`. With a sharp bound at `nstar`, `path i` is blank exactly from position `i`. -/
private def path (i : ℕ) : ℕ → Out Q := sfx (K + 1 - i) (stream M inp nstar)

/-- The path streams that the waiting memories before the cycle and one memory of the
cycle carry. -/
private noncomputable def pathFinset : Finset (ℕ → Out Q) := by
  classical
  exact (Finset.range (min (a + 1) (K + 1))).image (path M inp K nstar)

/-- The other suffixes: one memory each. -/
private noncomputable def restFinset : Finset (ℕ → Out Q) := by
  classical
  exact (suffixSet_finite M inp t).toFinset \ pathFinset M inp a K nstar

/-- The memories of the upper bound: a waiting memory for each time up to `t`, and a memory
for each suffix in `D` off the first `min (a + 1) (K + 1)` path streams of the
configuration at time `nstar`. -/
abbrev UMem : Type := Fin (t + 1) ⊕ {s // s ∈ restFinset M inp a t K nstar}

/-- The waiting memory after the waiting memory `n`: `n + 1` below `t`, and `a` at `t`. -/
private def nxt (n : Fin (t + 1)) : Fin (t + 1) :=
  if h : n.val < t then ⟨n.val + 1, by omega⟩ else ⟨min a t, by omega⟩

/-- The memory that carries a suffix: the waiting memory `n` when the suffix is
`path (a - n)`, and its own memory otherwise. -/
private noncomputable def host (s : ℕ → Out Q) : UMem M inp a t K nstar := by
  classical
  exact if h : ∃ n : Fin (t + 1), a - n.val < K + 1 ∧ path M inp K nstar (a - n.val) = s
    then .inl h.choose
    else if hs : s ∈ restFinset M inp a t K nstar then .inr ⟨s, hs⟩ else .inl 0

/-- The adapter of the upper bound. The waiting memory `n` waits to `n + 1`, and from `t`
back to `a`; when `a - n ≤ K`, its waiting output is the head of the path stream
`sfx (K + 1 - (a - n)) (stream M inp nstar)`, and otherwise the blank pair. On the cycle
that path stream is blank. A trigger at `n` gives the header of the stream at time `n` and
moves to the carrier of the suffix of that stream from position 1. A suffix memory gives
the head of its suffix and moves to the carrier of the suffix from position 1. -/
noncomputable def up : Adapter Q (UMem M inp a t K nstar) where
  init _ := .inl 0
  observe m _ := m
  choose m _ z :=
    match m, z with
    | .inl n, false =>
      (if a - n.val < K + 1 then path M inp K nstar (a - n.val) 0 else blankPair,
        .inl (nxt a t n))
    | .inl n, true => (stream M inp n 0, host M inp a t K nstar (sfx 1 (stream M inp n)))
    | .inr s, _ => (s.1 0, host M inp a t K nstar (sfx 1 s.1))
  receipt m _ := m

/-- The memories that carry a suffix. -/
private def Hosted : UMem M inp a t K nstar → Prop
  | .inl n => a - n.val < K + 1
  | .inr _ => True

/-- The suffix that a memory carries. -/
private def hstr : UMem M inp a t K nstar → (ℕ → Out Q)
  | .inl n => path M inp K nstar (a - n.val)
  | .inr s => s.1

variable {M inp a t K nstar}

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
    Set.InjOn (path M inp K nstar) (Finset.range (min (a + 1) (K + 1)) : Set ℕ) := by
  intro i hi i' hi' h
  simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd h (path_ne hK hn hsh hlt (by omega))
  · exact heq
  · exact absurd h.symm (path_ne hK hn hsh hgt (by omega))

omit [DecidableEq Q] in
private theorem pathFinset_subset (hn : nstar ≤ t) :
    pathFinset M inp a K nstar ⊆ (suffixSet_finite M inp t).toFinset := by
  classical
  intro s hs
  unfold pathFinset at hs
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
  exact (Set.Finite.mem_toFinset _).mpr
    (path_mem hn (by have := Finset.mem_range.mp hi; omega))

omit [DecidableEq Q] in
private theorem card_pathFinset (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    (hsh : K = 0 ∨ stream M inp nstar K ≠ blankPair) :
    (pathFinset M inp a K nstar).card = min (a + 1) (K + 1) := by
  classical
  unfold pathFinset
  rw [Finset.card_image_of_injOn (path_injOn hK hn hsh), Finset.card_range]

omit [DecidableEq Q] in
private theorem card_restFinset (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    (hsh : K = 0 ∨ stream M inp nstar K ≠ blankPair) :
    (restFinset M inp a t K nstar).card = suffixCount M inp t - min (a + 1) (K + 1) := by
  classical
  unfold restFinset suffixCount
  rw [Finset.card_sdiff_of_subset (pathFinset_subset hn), card_pathFinset hK hn hsh]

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
private theorem host_spec (hat : a ≤ t) {s : ℕ → Out Q}
    (hs : s ∈ suffixSet M inp t) :
    Hosted M inp a t K nstar (host M inp a t K nstar s) ∧
      hstr M inp a t K nstar (host M inp a t K nstar s) = s := by
  classical
  unfold host
  split_ifs with h1 h2
  · exact h1.choose_spec
  · exact ⟨trivial, rfl⟩
  · exfalso
    have hsD : s ∈ (suffixSet_finite M inp t).toFinset := (Set.Finite.mem_toFinset _).mpr hs
    have hsP : s ∈ pathFinset M inp a K nstar := by
      by_contra hsP
      exact h2 (by unfold restFinset; exact Finset.mem_sdiff.mpr ⟨hsD, hsP⟩)
    unfold pathFinset at hsP
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hsP
    have hi' := Finset.mem_range.mp hi
    exact h1 ⟨⟨a - i, by omega⟩, by simp only; omega,
      by simp only; rw [show a - (a - i) = i by omega]⟩

omit [DecidableEq Q] in
private theorem waitStep_inl (n : Fin (t + 1)) :
    waitStep (up M inp a t K nstar) (.inl n) = .inl (nxt a t n) := rfl

private theorem nxt_of_lt {n : Fin (t + 1)} (h : n.val < t) : (nxt a t n).val = n.val + 1 := by
  simp [nxt, h]

private theorem nxt_of_ge (hat : a ≤ t) {n : Fin (t + 1)} (h : t ≤ n.val) :
    (nxt a t n).val = a := by
  simp [nxt, Nat.not_lt.mpr h, Nat.min_eq_left hat]

omit [DecidableEq Q] in
private theorem step_spec (hat : a ≤ t) (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    {y : UMem M inp a t K nstar} (hy : Hosted M inp a t K nstar y) :
    ((up M inp a t K nstar).choose y () false).1 = hstr M inp a t K nstar y 0 ∧
      Hosted M inp a t K nstar (waitStep (up M inp a t K nstar) y) ∧
      hstr M inp a t K nstar (waitStep (up M inp a t K nstar) y) =
        sfx 1 (hstr M inp a t K nstar y) := by
  classical
  cases y with
  | inl n =>
    simp only [Hosted] at hy
    have hnt : n.val ≤ t := Nat.lt_succ_iff.mp n.isLt
    refine ⟨?_, ?_, ?_⟩
    · show (if a - n.val < K + 1 then path M inp K nstar (a - n.val) 0
        else blankPair) = _
      rw [if_pos hy]
      rfl
    · rw [waitStep_inl]
      simp only [Hosted]
      rcases Nat.lt_or_ge n.val t with h | h
      · rw [nxt_of_lt h]
        omega
      · rw [nxt_of_ge hat h]
        omega
    · rw [waitStep_inl]
      simp only [hstr]
      rcases Nat.lt_or_ge n.val t with h | h
      · rw [nxt_of_lt h]
        rcases Nat.lt_or_ge n.val a with h' | h'
        · rw [show a - n.val = (a - (n.val + 1)) + 1 by omega, sfx_path_succ (by omega)]
        · rw [show a - (n.val + 1) = 0 by omega, show a - n.val = 0 by omega,
            sfx_path_zero hK hn]
      · rw [nxt_of_ge hat h, show a - a = 0 by omega, show a - n.val = 0 by omega,
          sfx_path_zero hK hn]
  | inr s =>
    have hsD : s.1 ∈ suffixSet M inp t := by
      have := s.2
      unfold restFinset at this
      exact (Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp this).1
    exact ⟨rfl, host_spec hat (sfx_mem hsD 1)⟩

omit [DecidableEq Q] in
private theorem wstream_up (hat : a ≤ t) (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    {y : UMem M inp a t K nstar} (hy : Hosted M inp a t K nstar y) :
    wstream (up M inp a t K nstar) y = hstr M inp a t K nstar y := by
  funext k
  induction k generalizing y with
  | zero => exact (step_spec hat hK hn hy).1
  | succ k ih =>
    obtain ⟨-, hw, hs⟩ := step_spec hat hK hn hy
    have := ih hw
    simp only [wstream, Function.iterate_succ_apply] at this ⊢
    rw [this, hs]
    rfl

omit [DecidableEq Q] in
/-- The waiting memory of `up` after `n` waiting observations is a time up to `t` with the
configuration of time `n`. -/
private theorem memAt_up (hat : a ≤ t) (hret : run M inp (t + 1) = run M inp a) (n : ℕ) :
    ∃ j : Fin (t + 1), memAt (up M inp a t K nstar) n = .inl j ∧
      run M inp j.val = run M inp n := by
  induction n with
  | zero => exact ⟨0, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨j, hj, hrun⟩ := ih
    refine ⟨nxt a t j, ?_, ?_⟩
    · rw [memAt, Function.iterate_succ_apply', ← memAt, hj, waitStep_inl]
    · rcases Nat.lt_or_ge j.val t with h | h
      · rw [nxt_of_lt h, run_succ, run_succ, hrun]
      · have hjt : j.val = t := by have := j.isLt; omega
        rw [nxt_of_ge hat h, ← hret, run_succ, run_succ, ← hrun, hjt]

omit [DecidableEq Q] in
/-- With a return at time `t + 1` to time `a ≤ t` and a tape bound `K`, the adapter `up`
has the genuine responses, for each `nstar ≤ t`. -/
theorem response_up (hat : a ≤ t) (hret : run M inp (t + 1) = run M inp a)
    (hK : TapeBound M inp t K) (hn : nstar ≤ t) (n : ℕ) :
    response (up M inp a t K nstar) n = stream M inp n := by
  obtain ⟨j, hj, hrun⟩ := memAt_up (K := K) (nstar := nstar) hat hret n
  have hjt : j.val ≤ t := Nat.lt_succ_iff.mp j.isLt
  have hst : stream M inp j.val = stream M inp n := by
    unfold stream
    rw [hrun]
  have hsfx : sfx 1 (response (up M inp a t K nstar) n) = sfx 1 (stream M inp n) := by
    rw [sfx_response, hj]
    have hmem : sfx 1 (stream M inp j.val) ∈ suffixSet M inp t :=
      ⟨j.val, hjt, 1, le_rfl, rfl⟩
    obtain ⟨hh1, hh2⟩ := host_spec (K := K) (nstar := nstar) hat hmem
    show wstream (up M inp a t K nstar)
      (host M inp a t K nstar (sfx 1 (stream M inp j.val))) = _
    rw [wstream_up hat hK hn hh1, hh2, hst]
  funext k
  cases k with
  | zero =>
    rw [response, hj]
    show stream M inp j.val 0 = _
    rw [hst]
  | succ k => exact congrFun hsfx k

/-- With a return at time `t + 1` to time `a ≤ t` and a tape bound `K`, the adapter `up` is
good, for each `nstar ≤ t`. -/
theorem good_up (hat : a ≤ t) (hret : run M inp (t + 1) = run M inp a)
    (hK : TapeBound M inp t K) (hn : nstar ≤ t) :
    (hardOf M inp).Good (up M inp a t K nstar) :=
  good_iff_response.mpr (response_up hat hret hK hn)

omit [DecidableEq Q] in
private theorem card_UMem (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    (hsh : K = 0 ∨ stream M inp nstar K ≠ blankPair) :
    Fintype.card (UMem M inp a t K nstar) =
      t + 1 + (suffixCount M inp t - min (a + 1) (K + 1)) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_restFinset hK hn hsh]

omit [DecidableEq Q] in
/-- The path has `min (a + 1) (K + 1)` distinct suffixes in `D`, for a sharp bound. -/
private theorem min_le_suffixCount (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    (hsh : K = 0 ∨ stream M inp nstar K ≠ blankPair) :
    min (a + 1) (K + 1) ≤ suffixCount M inp t := by
  have hsub := Finset.card_le_card (pathFinset_subset (a := a) (K := K) (M := M) (inp := inp) hn)
  rwa [card_pathFinset hK hn hsh] at hsub

/-- The upper bound: with a return at time `t + 1` to time `a ≤ t` and a tape bound `K`
that is sharp at `nstar ≤ t` (`K = 0`, or the stream at `nstar` has a mark at position
`K`), some good adapter has at most `t + 1 + |D| - min (a + 1) (K + 1)` memories: `up`,
renamed onto `Fin`. -/
theorem exactWithin_up (hat : a ≤ t) (hret : run M inp (t + 1) = run M inp a)
    (hK : TapeBound M inp t K) (hn : nstar ≤ t)
    (hsh : K = 0 ∨ stream M inp nstar K ≠ .pair false false) :
    (hardOf M inp).ExactWithin (t + 1 + suffixCount M inp t - min (a + 1) (K + 1)) := by
  classical
  refine ⟨Fintype.card (UMem M inp a t K nstar), ?_,
    (up M inp a t K nstar).relabel (Fintype.equivFin _), good_relabel (good_up hat hret hK hn) _⟩
  have hsub := min_le_suffixCount (a := a) hK hn hsh
  rw [card_UMem hK hn hsh]
  omega

end Upper

/-! ## The least memory and finite exactness -/

section Main

variable {Q : Type} [DecidableEq Q] [Inhabited Q] {M : TM0.Machine Bool Q} {inp : List Bool}
  {a t : ℕ}

/-- The lower bound at the tape extent: with a first return at time `t + 1` to time `a`, a
good adapter has at least `least M inp a t` memories. -/
theorem least_le_of_good (h : FirstReturn M inp a t) {m : ℕ} {T : Adapter Q (Fin m)}
    (hT : (hardOf M inp).Good T) : least M inp a t ≤ m :=
  card_le_of_good h (tapeBound_tapeExtent M inp t) hT

/-- Existence: with a return at time `t + 1` to time `a ≤ t`, some good adapter has at most
`least M inp a t` memories. Only the return is used, not that it is the first. -/
theorem exactWithin_least (hat : a ≤ t) (hret : run M inp (t + 1) = run M inp a) :
    (hardOf M inp).ExactWithin (least M inp a t) := by
  obtain ⟨nstar, hn, hsh⟩ : ∃ nstar ≤ t, tapeExtent M inp t = 0 ∨
      stream M inp nstar (tapeExtent M inp t) ≠ .pair false false := by
    rcases tapeExtent_sharp M inp t with h | ⟨n, hn, hne⟩
    · exact ⟨0, Nat.zero_le _, Or.inl h⟩
    · exact ⟨n, hn, Or.inr hne⟩
  exact exactWithin_up hat hret (tapeBound_tapeExtent M inp t) hn hsh

/-- The least memory of a hard instance whose run returns: with a first return at time
`t + 1` to time `a`, a good adapter with at most `m` memories exists exactly when
`least M inp a t ≤ m`. -/
theorem leastMemory (h : FirstReturn M inp a t) (m : ℕ) :
    (hardOf M inp).ExactWithin m ↔ least M inp a t ≤ m := by
  constructor
  · rintro ⟨m', hm', T, hT⟩
    exact (least_le_of_good h hT).trans hm'
  · intro hm
    exact (exactWithin_least h.1 h.2.1).mono hm

/-- The law of `Least.leastMemory`, read from the general one: a first halt at `t` is a
first return at `t + 1` to `t`. -/
theorem leastMemory_of_firstHalt (ht : FirstHalt M inp t) (m : ℕ) :
    (hardOf M inp).ExactWithin m ↔ Least.least M inp t ≤ m :=
  leastMemory (firstReturn_of_firstHalt ht) m

/-- The number of configurations is a lower bound of the least memory. -/
theorem succ_le_least (h : FirstReturn M inp a t) : t + 1 ≤ least M inp a t := by
  obtain ⟨m, hm, T, hT⟩ := exactWithin_least h.1 h.2.1
  exact (succ_le_of_good h hT).trans hm

omit [DecidableEq Q] in
/-- The formula `least M inp a t` is antitone in `a`. This is arithmetic only: with `M`
and `inp` fixed, one pair `(a, t)` is a first return. -/
theorem least_antitone (M : TM0.Machine Bool Q) (inp : List Bool) {a a' : ℕ} (t : ℕ)
    (h : a ≤ a') : least M inp a' t ≤ least M inp a t := by
  unfold least
  omega

omit [DecidableEq Q] in
/-- When no tape up to time `t` has a mark, the least memory is the number of
configurations. -/
theorem least_of_blank (hK : TapeBound M inp t 0) : least M inp a t = t + 1 := by
  have h0 : tapeExtent M inp t = 0 := Nat.le_zero.mp (tapeExtent_le hK)
  have h1 : suffixCount M inp t ≤ 1 := by simpa using suffixCount_le hK
  have h2 : min (a + 1) (0 + 1) ≤ suffixCount M inp t :=
    min_le_suffixCount (nstar := 0) hK (Nat.zero_le _) (Or.inl rfl)
  unfold least
  rw [h0]
  omega

/-- Finite exactness without a halt: the hard instance has a good adapter with finitely
many memories exactly when the run returns to an earlier configuration. -/
theorem finiteExact_iff_returns :
    (hardOf M inp).FiniteExact ↔ Returns M inp := by
  constructor
  · rintro ⟨m, T, hT⟩
    exact returns_of_good hT
  · rintro ⟨a, t, hat, hret⟩
    obtain ⟨m, -, T, hT⟩ := exactWithin_least hat hret
    exact ⟨m, T, hT⟩

/-- A run with pairwise distinct configurations has no finite good adapter. -/
theorem not_finiteExact_of_injective (h : Function.Injective (run M inp)) :
    ¬ (hardOf M inp).FiniteExact := by
  rw [finiteExact_iff_returns]
  rintro ⟨a, t, hat, hret⟩
  have := h hret
  omega

omit [DecidableEq Q] in
/-- A halt is one way to return. -/
theorem returns_of_firstHalt (ht : FirstHalt M inp t) : Returns M inp :=
  (firstReturn_of_firstHalt ht).returns

end Main

end Minerva.Transition.Adapter.Hard.Periodic

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.least_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.least_self

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.exists_firstReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.exists_firstReturn

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.FirstReturn.returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.FirstReturn.returns

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.returns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.returns_iff

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.FirstReturn.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.FirstReturn.unique

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.firstReturn_of_firstHalt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.firstReturn_of_firstHalt

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.FirstReturn.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.FirstReturn.gap

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.returns_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.returns_of_good

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.succ_le_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.succ_le_of_good

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.card_le_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.card_le_of_good

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.response_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.response_up

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.good_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.good_up

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.exactWithin_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.exactWithin_up

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.least_le_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.least_le_of_good

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.exactWithin_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.exactWithin_least

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.leastMemory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.leastMemory

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.leastMemory_of_firstHalt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.leastMemory_of_firstHalt

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.succ_le_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.succ_le_least

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.least_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.least_antitone

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.least_of_blank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.least_of_blank

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.finiteExact_iff_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.finiteExact_iff_returns

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.not_finiteExact_of_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.not_finiteExact_of_injective

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.returns_of_firstHalt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.returns_of_firstHalt

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.Returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.Returns

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.FirstReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.FirstReturn

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.least

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.UMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.UMem

/-- info: 'Minerva.Transition.Adapter.Hard.Periodic.up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Periodic.up

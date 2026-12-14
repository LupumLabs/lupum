import Minerva.Process.Deadlock.SupersequenceLength

/-!
# Supersequences over any alphabet as prescribed counts

## The question

`SupersequenceLength` turns the length-bounded common supersequence of k binary strings into
one instance with prescribed counts over three letters, hence into stuck reachability with
2k + 7 locks. Does this work over d letters with a lock count linear in k + d, and is there a
map back from prescribed counts to a length bound (register O163, for Q410 and Q411)?

Yes to both. A length bound for k strings over d letters is one prescribed-count instance for
k strings over d + 1 letters, hence stuck reachability of k + d + 1 scripts over 2k + 2d + 3
locks. Prescribed counts for k strings over d letters are one length bound for k + d strings
over the same letters.

## What the module owns

* `cyc d w`: over `Option (Fin d)` with `none` the delimiter, the word, then its shifts by
  1, ..., d - 1, with d - 1 delimiters between them; the shift by `j` is `(· + j)` on `Fin d`.
  `count_cyc`: d - 1 delimiters and `w.length` of each letter. `cyc_length`, `cyc_sublist`.
* `cyc_two`: at d = 2 the code is `SupersequenceLength.tern`, read through `finTwoEquiv`.
* `sublist_split_count`: `SupersequenceLength.sublist_split` with the absence of the letter
  on the right replaced by a count bound, so that it splits at any of several delimiters.
* `scs_iff_cyc`: words `x i` over `Fin d` have a common supersequence of length at most
  `len` (`ScsA`) iff their codes have a common supersequence with d - 1 delimiters and
  exactly `len` of each letter. Every d, including 0, and any index type. `scsA_cap`: a
  budget above the total input length is the total input length.
* `stuck_scripts_iff_scsA`: under a ring successor, the k + d + 1 scripts of the coded
  instance, over 2k + 2d + 3 locks (`card_lock_cyc`), reach a stuck state iff `ScsA x len`.
  `stuck_oneWord_iff_scsA`: so do at least k + d + 1 copies of one word over 3k + 3d + 4
  locks (`card_oneWord_cyc`). `oneWord_cyc_length`: for 0 < d that word has
  4dS + 6dk + 6k + 4d len + 12d + 4 operations, S the total input length.
  `exists_one_word_scsA`: the packaging, with the capped budget.
* Packet Proposition 3: `pccs_iff_scs_guards` (prescribed counts `q` iff a word of length at
  most `∑ a, q a` containing the strings and every guard `a ^ q a`) and
  `pccs_iff_scsA_guards` (the packet's form: an `ScsA` instance on the strings and the
  guards `a ^ min (q a) (occ x a)`, with the sum of the caps as bound). Packet
  Proposition 2: `pccs_cap` (a quota may be capped at `occ x a`, the occurrences of `a` in
  all strings) and `pccs_upper` (exact quotas are upper quotas).

## Proof

Forward in `scs_iff_cyc`: pad a witness to length `len` and take its code. The shift by `j`
holds as many letters `a` as the witness holds letters `a - j`, and these add up to `len`.
Backward: cut the witness at its d - 1 delimiters into pieces (`exists_pieces`). A code
embeds piece by piece (`sublist_pieces`): its first delimiter goes to the first delimiter of
the witness, because the rest of the witness has no more delimiters than the rest of the code
(`sublist_split_count`, d - 1 times). So `x i` shifted by `j` is a sublist of piece `j`. The
pieces have total length d len, so one has length at most `len`, and its shift back is a
witness. This is the proof of `scs_iff_tern` with d pieces. Proposition 3: a word that
contains every guard has at least `q a` of each letter, and its length bound forces equality.
Proposition 2: while a letter occurs more often than in all strings together, one occurrence
is used by no string (`exists_delete`, by induction on the word); delete it. Upward, pad.

## Non-claims

These are model equivalences and size equalities. No complexity class is formalized, and
nothing is claimed about logarithmic space, parameterized logspace reductions or XNLP, or
about the hardness of any source problem. Pietrzak's W[1]-hardness of binary SHORTEST COMMON
SUPERSEQUENCE in the number of strings is not formalized. The lock corollaries use
`Supersequence` and `OneWord` unchanged: both are stated for any finite alphabet. No claim is
made about a Rust source program.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob builds it.

## Citations

Register O163, Q410 and Q411. The intake, 15 November 2026: the cyclic code with a
hand proof and a finite check (its explorer, E4), and the reading packet,
Propositions 2 and 3 (`R:385-411`; explorer E2, E3). Pietrzak, JCSS 67(4), 2003, as the
intake cites it: author copy of 13 March 2002, Theorems 1 and 2, p. 3. The cap has a published
parallel in Buzatu, Miclăuş and Popa, arXiv 2611.16551v1, proof of Lemma 3, p. 5. All are
deductions over lists, not quotations.
-/

namespace Minerva.Process.Deadlock.SupersequenceAlphabet

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Supersequence
open Minerva.Process.Deadlock.SupersequenceLength
open scoped List

-- Counts over `Option (Fin d)` read the same equality test as `Supersequence`.
attribute [local instance 2000] instBEqOfDecidableEq

/-! ## Definitions -/

/-- The cyclic code: the shifts of the word by `0, ..., d - 1`, between delimiters `none`. -/
def cyc (d : ℕ) (w : List (Fin d)) : List (Option (Fin d)) :=
  [none].intercalate (List.ofFn fun j : Fin d => (w.map (· + j)).map some)

/-- `d - 1` delimiters and `len` of each letter. -/
def cycCount (d len : ℕ) : Option (Fin d) → ℕ
  | none => d - 1
  | some _ => len

/-- The strings have a common supersequence of length at most `len`. -/
def ScsA {ι A : Type*} (x : ι → List A) (len : ℕ) : Prop :=
  ∃ w : List A, w.length ≤ len ∧ ∀ i, x i <+ w

/-- The total input length. -/
def totalLength {ι A : Type*} [Fintype ι] (x : ι → List A) : ℕ :=
  ∑ i, (x i).length

/-- The occurrences of `a` in all strings. -/
def occ {ι A : Type*} [Fintype ι] [DecidableEq A] (x : ι → List A) (a : A) : ℕ :=
  ∑ i, (x i).count a

/-! ## Words cut at a separator -/

section Pieces

variable {α : Type*} {s : α}

private theorem intercalate_succ {m : ℕ} (P : Fin (m + 2) → List α) :
    [s].intercalate (List.ofFn P) =
      P 0 ++ s :: [s].intercalate (List.ofFn fun j : Fin (m + 1) => P j.succ) := by
  rw [List.ofFn_succ, List.intercalate_cons_of_ne_nil (by rw [List.ofFn_succ]; simp)]
  simp

private theorem intercalate_one (P : Fin 1 → List α) : [s].intercalate (List.ofFn P) = P 0 := by
  simp [List.ofFn_succ]

private theorem intercalate_sublist : ∀ {n : ℕ} (U P : Fin n → List α),
    (∀ j, U j <+ P j) → [s].intercalate (List.ofFn U) <+ [s].intercalate (List.ofFn P)
  | 0, _, _, _ => by simp
  | 1, U, P, h => by rw [intercalate_one, intercalate_one]; exact h 0
  | m + 2, U, P, h => by
    rw [intercalate_succ, intercalate_succ]
    exact (h 0).append
      ((intercalate_sublist (fun j => U j.succ) (fun j => P j.succ) fun j => h j.succ).cons_cons s)

variable [DecidableEq α]

/-- Synchronization: a sublist through a letter `a` absent from `p` splits at `a` when the
rest of the right word has no more letters `a` than the rest of the left word. -/
theorem sublist_split_count {a : α} {u v p q : List α} (h : u ++ a :: v <+ p ++ a :: q)
    (hp : a ∉ p) (hq : q.count a ≤ v.count a) : u <+ p ∧ v <+ q := by
  obtain ⟨l₁, l₂, heq, h₁, h₂⟩ := List.sublist_append_iff.mp h
  have ha₁ : a ∉ l₁ := fun ha => hp (h₁.subset ha)
  rcases List.append_eq_append_iff.mp heq with ⟨c, rfl, hc⟩ | ⟨c, rfl, rfl⟩
  · cases c with
    | nil =>
      rw [List.nil_append] at hc
      subst hc
      exact ⟨by simpa using h₁, List.cons_sublist_cons.mp h₂⟩
    | cons b c =>
      rw [List.cons_append, List.cons.injEq] at hc
      exact absurd (by simp [← hc.1]) ha₁
  · cases c with
    | nil => exact ⟨by simpa using h₁, by simpa using h₂⟩
    | cons b c =>
      exfalso
      have hav : a :: v <+ q := by
        rcases List.sublist_cons_iff.mp h₂ with h' | ⟨r, hr, h'⟩
        · exact (List.sublist_append_right _ _).trans h'
        · rw [List.cons_append, List.cons.injEq] at hr
          rw [← hr.2] at h'
          exact (List.sublist_append_right _ _).trans h'
      have := hav.count_le a
      rw [List.count_cons_self] at this
      omega

private theorem count_sep : ∀ {m : ℕ} (P : Fin (m + 1) → List α), (∀ j, s ∉ P j) →
    ([s].intercalate (List.ofFn P)).count s = m
  | 0, P, h => by rw [intercalate_one, List.count_eq_zero.mpr (h 0)]
  | m + 1, P, h => by
    rw [intercalate_succ, List.count_append, List.count_cons_self,
      count_sep _ fun j => h j.succ, List.count_eq_zero.mpr (h 0)]
    omega

private theorem count_other {b : α} (hb : b ≠ s) : ∀ {m : ℕ} (P : Fin (m + 1) → List α),
    ([s].intercalate (List.ofFn P)).count b = ∑ j, (P j).count b
  | 0, P => by rw [intercalate_one, Fin.sum_univ_one]
  | m + 1, P => by
    rw [intercalate_succ, List.count_append, List.count_cons_of_ne (Ne.symm hb), count_other hb]
    exact (Fin.sum_univ_succ fun j => (P j).count b).symm

private theorem sublist_pieces : ∀ {m : ℕ} (U P : Fin (m + 1) → List α),
    (∀ j, s ∉ U j) → (∀ j, s ∉ P j) →
      [s].intercalate (List.ofFn U) <+ [s].intercalate (List.ofFn P) → ∀ j, U j <+ P j
  | 0, U, P, _, _, h, j => by
    rw [intercalate_one, intercalate_one] at h
    exact Fin.cases h (fun j => j.elim0) j
  | m + 1, U, P, hU, hP, h, j => by
    rw [intercalate_succ, intercalate_succ] at h
    obtain ⟨h0, hrest⟩ := sublist_split_count h (hP 0)
      (by rw [count_sep _ fun j => hP j.succ, count_sep _ fun j => hU j.succ])
    exact Fin.cases h0 (sublist_pieces (fun j => U j.succ) (fun j => P j.succ)
      (fun j => hU j.succ) (fun j => hP j.succ) hrest) j

private theorem exists_pieces : ∀ (y : List α) (m : ℕ), y.count s = m →
    ∃ P : Fin (m + 1) → List α, (∀ j, s ∉ P j) ∧ y = [s].intercalate (List.ofFn P)
  | [], m, h => by
    rw [List.count_nil] at h
    subst h
    exact ⟨fun _ => [], fun _ => List.not_mem_nil, by rw [intercalate_one]⟩
  | b :: y, m, h => by
    by_cases hb : b = s
    · subst b
      rw [List.count_cons_self] at h
      subst h
      obtain ⟨P, hP, hy⟩ := exists_pieces y _ rfl
      refine ⟨Fin.cons [] P, fun j => Fin.cases (by simp) (fun j => by simpa using hP j) j, ?_⟩
      rw [intercalate_succ]
      simpa using hy
    · rw [List.count_cons_of_ne hb] at h
      obtain ⟨P, hP, rfl⟩ := exists_pieces y m h
      refine ⟨Fin.cons (b :: P 0) fun j => P j.succ,
        fun j => Fin.cases (by simp [Ne.symm hb, hP 0]) (fun j => by simpa using hP j.succ) j, ?_⟩
      have e : List.ofFn (Fin.cons (b :: P 0) fun j => P j.succ : Fin (m + 1) → List α) =
          (b :: P 0) :: List.ofFn fun j => P j.succ := by
        rw [List.ofFn_succ]
        simp
      rw [e, List.intercalate_cons_cons_left, List.ofFn_succ]

end Pieces

private theorem eq_map_some {β : Type*} : ∀ {p : List (Option β)}, none ∉ p →
    ∃ P : List β, p = P.map some
  | [], _ => ⟨[], rfl⟩
  | none :: _, h => absurd List.mem_cons_self h
  | some b :: p, h => by
    obtain ⟨P, rfl⟩ := eq_map_some fun hm => h (List.mem_cons_of_mem _ hm)
    exact ⟨b :: P, rfl⟩

private theorem sublist_of_map_inj {β γ : Type*} {f : β → γ} (hf : Function.Injective f)
    {P Q : List β} (h : P.map f <+ Q.map f) : P <+ Q := by
  obtain ⟨l, hl, heq⟩ := List.sublist_map_iff.mp h
  rwa [hf.list_map heq]

private theorem sum_count {A : Type*} [Fintype A] [DecidableEq A] (w : List A) :
    ∑ a, w.count a = w.length := by
  have h := Multiset.sum_count_eq_card (s := Finset.univ) (m := (w : Multiset A))
    fun a _ => Finset.mem_univ a
  simpa using h

variable {d k : ℕ}

/-! ## The cyclic code -/

theorem count_cyc_none (w : List (Fin d)) : (cyc d w).count none = d - 1 := by
  cases d with
  | zero => simp [cyc]
  | succ m => exact (count_sep _ fun j => by simp).trans (by omega)

theorem count_cyc_some (w : List (Fin d)) (a : Fin d) : (cyc d w).count (some a) = w.length := by
  cases d with
  | zero => exact a.elim0
  | succ m =>
    rw [cyc, count_other (by simp)]
    have h : ∀ j : Fin (m + 1), ((w.map (· + j)).map some).count (some a) = w.count (a - j) := by
      intro j
      rw [List.count_map_of_injective _ some (Option.some_injective _)]
      have := List.count_map_of_injective w (· + j) (add_left_injective j) (a - j)
      rwa [sub_add_cancel] at this
    simp only [h]
    rw [Fintype.sum_equiv (Equiv.subLeft a) (fun j => w.count (a - j)) (fun c => w.count c)
      (fun _ => rfl), sum_count]

theorem count_cyc (w : List (Fin d)) (a : Option (Fin d)) :
    (cyc d w).count a = cycCount d w.length a := by
  cases a with
  | none => exact count_cyc_none w
  | some b => exact count_cyc_some w b

theorem cyc_length (w : List (Fin d)) : (cyc d w).length = d * w.length + (d - 1) := by
  rw [← sum_count, Fintype.sum_option]
  simp only [count_cyc, cycCount, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  omega

theorem cyc_sublist {x w : List (Fin d)} (h : x <+ w) : cyc d x <+ cyc d w :=
  intercalate_sublist _ _ fun _ => (h.map _).map some

/-- At two letters the code is `tern`. -/
theorem cyc_two (w : List (Fin 2)) :
    (cyc 2 w).map (Option.map finTwoEquiv) = tern (w.map finTwoEquiv) := by
  have h1 : ∀ a : Fin 2, finTwoEquiv (a + 1) = !finTwoEquiv a := by decide
  simp [cyc, tern, List.ofFn_succ, List.intercalate_cons_cons, Function.comp_def, h1]

/-- Length-bounded supersequences over `d` letters are prescribed-count supersequences of the
cyclic codes. -/
theorem scs_iff_cyc {ι : Type*} (x : ι → List (Fin d)) (len : ℕ) :
    ScsA x len ↔ ∃ y : List (Option (Fin d)), (∀ a, y.count a = cycCount d len a) ∧
      ∀ i, cyc d (x i) <+ y := by
  cases d with
  | zero =>
    have hx : ∀ i, x i = [] := fun i => List.eq_nil_iff_forall_not_mem.mpr fun a => a.elim0
    refine ⟨fun _ => ⟨[], fun a => ?_, fun i => by simp [cyc]⟩,
      fun _ => ⟨[], by simp, fun i => by rw [hx i]⟩⟩
    cases a with
    | none => rfl
    | some a => exact a.elim0
  | succ m =>
    constructor
    · rintro ⟨w, hw, hx⟩
      refine ⟨cyc (m + 1) (w ++ List.replicate (len - w.length) 0), fun a => ?_, fun i =>
        cyc_sublist ((hx i).trans (List.sublist_append_left _ _))⟩
      rw [count_cyc]
      congr 1
      simp
      omega
    · rintro ⟨y, hcount, hx⟩
      obtain ⟨Q, hQ, rfl⟩ := exists_pieces (s := none) y m (hcount none)
      choose P hP using fun j => eq_map_some (hQ j)
      have hcnt : ∀ a, ∑ j, (P j).count a = len := fun a => by
        have h := hcount (some a)
        rw [count_other (by simp)] at h
        simpa [hP, cycCount, List.count_map_of_injective _ some (Option.some_injective _)] using h
      have hsum : ∑ j, (P j).length = ∑ _j : Fin (m + 1), len := by
        calc ∑ j, (P j).length = ∑ j, ∑ a, (P j).count a := by simp only [sum_count]
          _ = ∑ a, ∑ j, (P j).count a := Finset.sum_comm
          _ = ∑ _a : Fin (m + 1), len := by simp only [hcnt]
      obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum.le
      refine ⟨(P j).map (· - j), by simpa using hj, fun i => ?_⟩
      have h := sublist_pieces (s := none) _ _ (fun j => by simp) hQ (hx i) j
      rw [hP j] at h
      have h2 := (sublist_of_map_inj (Option.some_injective _) h).map (· - j)
      simpa [Function.comp_def] using h2

/-- A bound above the total input length is the total input length. -/
theorem scsA_cap {A : Type*} (x : Fin k → List A) (len : ℕ) :
    ScsA x len ↔ ScsA x (min len (totalLength x)) := by
  constructor
  · rintro ⟨w, hw, hx⟩
    by_cases h : len ≤ totalLength x
    · exact ⟨w, by rwa [min_eq_left h], hx⟩
    · refine ⟨(List.ofFn x).flatten, ?_, fun i =>
        List.sublist_flatten_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
      rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
      exact le_min (by unfold totalLength at h; simp only [Function.comp_apply]; omega) le_rfl
  · rintro ⟨w, hw, hx⟩
    exact ⟨w, hw.trans (min_le_left _ _), hx⟩

/-! ## Locks -/

/-- The lock count of the scripts of a coded instance. -/
theorem card_lock_cyc : Fintype.card (Lock k (Option (Fin d))) = 2 * k + 2 * d + 3 := by
  rw [Supersequence.card_lock]
  simp
  omega

/-- The lock count of the one word of a coded instance. -/
theorem card_oneWord_cyc :
    Fintype.card (Lock k (Option (Fin d)) ⊕ (Fin k ⊕ Option (Fin d))) = 3 * k + 3 * d + 4 := by
  rw [OneWord.card_lock]
  simp
  omega

/-- The k + d + 1 scripts of the coded instance reach a stuck state iff the strings have a
common supersequence of length at most `len`. -/
theorem stuck_scripts_iff_scsA {succ : Fin k ⊕ Option (Fin d) → Fin k ⊕ Option (Fin d)}
    (hfix : ∀ t, succ t ≠ t) (hcyc : ∀ t t', ∃ n, succ^[n] t = t')
    (x : Fin k → List (Fin d)) (len : ℕ) :
    system.closure (Stuck system Final)
        (root (scripts succ (fun i => cyc d (x i)) (cycCount d len))) ↔ ScsA x len :=
  (stuck_iff_supersequence hfix hcyc _ _).trans (scs_iff_cyc x len).symm

section OneWord

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- At least k + d + 1 copies of the one word of the coded instance reach a stuck state iff
the strings have a common supersequence of length at most `len`. -/
theorem stuck_oneWord_iff_scsA {succ : Fin k ⊕ Option (Fin d) → Fin k ⊕ Option (Fin d)}
    (hfix : ∀ t, succ t ≠ t) (hcyc : ∀ t t', ∃ n, succ^[n] t = t')
    {order : List (Fin k ⊕ Option (Fin d))} (hnd : order.Nodup) (hall : ∀ t, t ∈ order)
    (hΘ : k + d + 1 ≤ Fintype.card Θ) (x : Fin k → List (Fin d)) (len : ℕ) :
    system.closure (Stuck system Final)
        (root fun _ : Θ => OneWord.oneWord succ order (fun i => cyc d (x i)) (cycCount d len)) ↔
      ScsA x len :=
  (OneWord.stuck_oneWord_iff hfix hcyc hnd hall
    (by rw [Fintype.card_option, Fintype.card_fin]; omega) _ _).trans (scs_iff_cyc x len).symm

/-- The length of the one word of a coded instance, with S the total input length. -/
theorem oneWord_cyc_length (hd : 0 < d)
    (succ : Fin k ⊕ Option (Fin d) → Fin k ⊕ Option (Fin d))
    (x : Fin k → List (Fin d)) (len : ℕ) :
    (OneWord.oneWord succ Finset.univ.toList (fun i => cyc d (x i)) (cycCount d len)).length =
      4 * d * totalLength x + 6 * d * k + 6 * k + 4 * d * len + 12 * d + 4 := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [OneWord.oneWord_length, Fintype.sum_option]
  have hterm : ∀ i, 4 * (cyc (e + 1) (x i)).length + 8 = 4 * (e + 1) * (x i).length + 4 * e + 8 :=
    fun i => by
      rw [cyc_length, Nat.add_sub_cancel]
      ring
  simp only [hterm, cycCount, Nat.add_sub_cancel, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, totalLength]
  ring

/-- The reduction from length-bounded supersequences over `d` letters to one word. The budget
is capped at the total input length S, so the word has at most 8d S + 6d k + 6k + 12d + 4
operations, over 3k + 3d + 4 locks. At least k + d + 1 copies reach a stuck state iff the
strings have a common supersequence of length at most `len`. -/
theorem exists_one_word_scsA (k : ℕ) (hd : 0 < d) :
    ∃ W : (Fin k → List (Fin d)) → ℕ →
        List (Op (Lock k (Option (Fin d)) ⊕ (Fin k ⊕ Option (Fin d)))),
      ∀ (x : Fin k → List (Fin d)) (len : ℕ),
        (W x len).length = 4 * d * totalLength x + 6 * d * k + 6 * k +
          4 * d * min len (totalLength x) + 12 * d + 4 ∧
        WF (fun _ : Θ => W x len) ∧ Balanced (fun _ : Θ => W x len) ∧
        Reduction.NoReacquire (fun _ : Θ => W x len) ∧
        (k + d + 1 ≤ Fintype.card Θ →
          (system.closure (Stuck system Final) (root fun _ : Θ => W x len) ↔ ScsA x len)) := by
  obtain ⟨succ, hfix, hcyc⟩ := exists_ring (k := k) (A := Option (Fin d))
    (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  refine ⟨fun x len => OneWord.oneWord succ Finset.univ.toList (fun i => cyc d (x i))
    (cycCount d (min len (totalLength x))), fun x len => ⟨oneWord_cyc_length hd succ x _,
    Guarded.wf_copies (scripts_wf succ hfix _ _) (scripts_balanced succ hfix _ _) _,
    Guarded.balanced_copies (scripts_balanced succ hfix _ _) _,
    Guarded.noReacquire_copies (scripts_noReacquire succ hfix _ _)
      (scripts_balanced succ hfix _ _) _,
    fun hΘ => (stuck_oneWord_iff_scsA hfix hcyc (Finset.nodup_toList _)
      (fun t => Finset.mem_toList.mpr (Finset.mem_univ t)) hΘ x _).trans
        (scsA_cap x len).symm⟩⟩

end OneWord

/-! ## Guards and quotas -/

section Guards

variable {ι A : Type*} [DecidableEq A]

/-- Prescribed counts are one length-bounded instance with a guard `a ^ q a` for each letter
and the bound `∑ a, q a`. -/
theorem pccs_iff_scs_guards [Fintype A] (x : ι → List A) (q : A → ℕ) :
    (∃ y : List A, (∀ a, y.count a = q a) ∧ ∀ i, x i <+ y) ↔
      ∃ w : List A, w.length ≤ ∑ a, q a ∧ (∀ i, x i <+ w) ∧
        ∀ a, List.replicate (q a) a <+ w := by
  constructor
  · rintro ⟨y, hy, hx⟩
    refine ⟨y, ?_, hx, fun a => List.replicate_sublist_iff.mpr (hy a).ge⟩
    rw [← sum_count]
    simp [hy]
  · rintro ⟨w, hw, hx, hg⟩
    have hle : ∀ a, q a ≤ w.count a := fun a => List.replicate_sublist_iff.mp (hg a)
    have heq : ∑ a, q a = ∑ a, w.count a :=
      le_antisymm (Finset.sum_le_sum fun a _ => hle a) (by rw [sum_count]; exact hw)
    exact ⟨w, fun a =>
      ((Finset.sum_eq_sum_iff_of_le fun a _ => hle a).mp heq a (Finset.mem_univ a)).symm, hx⟩

/-- Padding a word to prescribed counts above its own. -/
private theorem exists_pad [Fintype A] (y : List A) (q : A → ℕ) (h : ∀ a, y.count a ≤ q a) :
    ∃ z, y <+ z ∧ ∀ a, z.count a = q a := by
  refine ⟨y ++ Finset.univ.toList.flatMap fun b => List.replicate (q b - y.count b) b,
    List.sublist_append_left _ _, fun a => ?_⟩
  rw [List.count_append, List.count_flatMap, Finset.sum_map_toList]
  simp only [Function.comp_def, List.count_replicate, beq_iff_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have := h a
  omega

/-- Exact quotas are upper quotas. -/
theorem pccs_upper [Fintype A] (x : ι → List A) (q : A → ℕ) :
    (∃ y : List A, (∀ a, y.count a = q a) ∧ ∀ i, x i <+ y) ↔
      ∃ y : List A, (∀ a, y.count a ≤ q a) ∧ ∀ i, x i <+ y := by
  constructor
  · rintro ⟨y, hy, hx⟩
    exact ⟨y, fun a => (hy a).le, hx⟩
  · rintro ⟨y, hy, hx⟩
    obtain ⟨z, hz, hzc⟩ := exists_pad y q hy
    exact ⟨z, hzc, fun i => (hx i).trans hz⟩

/-- A letter with more occurrences than all strings together has one that no string needs. -/
private theorem exists_delete [Fintype ι] {a : A} : ∀ (y : List A) (x : ι → List A),
    (∀ i, x i <+ y) → ∑ i, (x i).count a < y.count a →
      ∃ u v, y = u ++ a :: v ∧ ∀ i, x i <+ u ++ v
  | [], _, _, h => by simp at h
  | b :: y, x, hx, h => by
    have hc : ∀ i, ∃ r, (x i <+ y ∧ r = x i) ∨ (x i = b :: r ∧ r <+ y) := fun i =>
      (List.sublist_cons_iff.mp (hx i)).elim (fun h => ⟨x i, Or.inl ⟨h, rfl⟩⟩)
        fun ⟨r, hr, h⟩ => ⟨r, Or.inr ⟨hr, h⟩⟩
    choose x' hx' using hc
    have hsub : ∀ i, x' i <+ y := fun i =>
      (hx' i).elim (fun h => h.2 ▸ h.1) fun h => h.2
    have hback : ∀ i l, x' i <+ l → x i <+ b :: l := fun i l hl =>
      (hx' i).elim (fun h => h.2 ▸ hl.cons b) fun h => h.1 ▸ hl.cons_cons b
    have hle : ∀ i, (x' i).count a ≤ (x i).count a := fun i =>
      (hx' i).elim (fun h => h.2 ▸ le_rfl) fun h => by
        rw [h.1]
        exact (List.sublist_cons_self b _).count_le a
    by_cases hba : b = a
    · subst hba
      by_cases hall : ∀ i, x i <+ y
      · exact ⟨[], y, rfl, hall⟩
      · obtain ⟨i0, hi0⟩ := not_forall.mp hall
        have hlt : ∑ i, (x' i).count b < ∑ i, (x i).count b :=
          Finset.sum_lt_sum (fun i _ => hle i) ⟨i0, Finset.mem_univ _, by
            rcases hx' i0 with h | h
            · exact absurd h.1 hi0
            · rw [h.1, List.count_cons_self]
              omega⟩
        rw [List.count_cons_self] at h
        obtain ⟨u, v, rfl, huv⟩ := exists_delete (a := b) y x' hsub (by omega)
        exact ⟨b :: u, v, rfl, fun i => hback i _ (huv i)⟩
    · rw [List.count_cons_of_ne hba] at h
      have hle' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i
      obtain ⟨u, v, rfl, huv⟩ := exists_delete (a := a) y x' hsub (by omega)
      exact ⟨b :: u, v, rfl, fun i => hback i _ (huv i)⟩

/-- Deleting letters that no string needs caps every count at its occurrences. -/
private theorem exists_cap [Fintype ι] (x : ι → List A) (n : ℕ) :
    ∀ y : List A, y.length ≤ n → (∀ i, x i <+ y) →
      ∃ z, (∀ a, z.count a = min (y.count a) (occ x a)) ∧ ∀ i, x i <+ z := by
  induction n with
  | zero =>
    intro y hy hx
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hy)
    exact ⟨[], fun a => by simp, hx⟩
  | succ n ih =>
    intro y hy hx
    by_cases h : ∃ a, occ x a < y.count a
    · obtain ⟨a, ha⟩ := h
      obtain ⟨u, v, rfl, huv⟩ := exists_delete y x hx ha
      obtain ⟨z, hz, hzx⟩ := ih (u ++ v) (by simp at hy ⊢; omega) huv
      refine ⟨z, fun b => ?_, hzx⟩
      rw [hz]
      by_cases hb : b = a
      · subst hb
        simp only [List.count_append, List.count_cons_self] at ha ⊢
        rw [min_eq_right (by omega), min_eq_right (by omega)]
      · simp [List.count_cons_of_ne (Ne.symm hb)]
    · exact ⟨y, fun a => (min_eq_left (not_lt.mp fun ha => h ⟨a, ha⟩)).symm, hx⟩

/-- A quota may be capped at the number of occurrences of its letter in the strings. -/
theorem pccs_cap [Fintype ι] [Fintype A] (x : ι → List A) (q : A → ℕ) :
    (∃ y : List A, (∀ a, y.count a = q a) ∧ ∀ i, x i <+ y) ↔
      ∃ y : List A, (∀ a, y.count a = min (q a) (occ x a)) ∧ ∀ i, x i <+ y := by
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨z, hz, hzx⟩ := exists_cap x y.length y le_rfl hx
    exact ⟨z, fun a => by rw [hz, hy], hzx⟩
  · rintro ⟨y, hy, hx⟩
    exact (pccs_upper x q).mpr ⟨y, fun a => (hy a).le.trans (min_le_left _ _), hx⟩

/-- Prescribed counts as a length-bounded instance with the capped guards: the strings and
`a ^ min (q a) (occ x a)` for each letter, with the bound the sum of the caps. -/
theorem pccs_iff_scsA_guards [Fintype ι] [Fintype A] (x : ι → List A) (q : A → ℕ) :
    (∃ y : List A, (∀ a, y.count a = q a) ∧ ∀ i, x i <+ y) ↔
      ScsA (Sum.elim x fun a => List.replicate (min (q a) (occ x a)) a)
        (∑ a, min (q a) (occ x a)) := by
  rw [pccs_cap, pccs_iff_scs_guards]
  constructor
  · rintro ⟨w, hw, hx, hg⟩
    refine ⟨w, hw, ?_⟩
    rintro (i | a)
    exacts [hx i, hg a]
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, fun i => h (.inl i), fun a => h (.inr a)⟩

end Guards

end Minerva.Process.Deadlock.SupersequenceAlphabet

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.sublist_split_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.sublist_split_count

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.count_cyc_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.count_cyc_none

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.count_cyc_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.count_cyc_some

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.count_cyc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.count_cyc

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.cyc_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.cyc_length

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.cyc_sublist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.cyc_sublist

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.cyc_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.cyc_two

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.scs_iff_cyc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.scs_iff_cyc

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.scsA_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.scsA_cap

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.card_lock_cyc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.card_lock_cyc

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.card_oneWord_cyc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.card_oneWord_cyc

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.stuck_scripts_iff_scsA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.stuck_scripts_iff_scsA

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.stuck_oneWord_iff_scsA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.stuck_oneWord_iff_scsA

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.oneWord_cyc_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.oneWord_cyc_length

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.exists_one_word_scsA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.exists_one_word_scsA

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.pccs_iff_scs_guards' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.pccs_iff_scs_guards

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.pccs_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.pccs_upper

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.pccs_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.pccs_cap

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabet.pccs_iff_scsA_guards' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabet.pccs_iff_scsA_guards

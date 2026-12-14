import Minerva.Process.Deadlock.OneWord
import Mathlib.Data.Bool.Count

/-!
# Length-bounded binary supersequences as prescribed counts over three letters

## The question

`Supersequence` decides a common supersequence with a prescribed count of each letter.
The classical problem bounds the length only: do k binary strings have a common
supersequence of length at most `len`? A length bound does not fix the two letter
counts, and trying every count vector is a Turing reduction. Is there one instance?

## What the module owns

* `tern w`: the word, a delimiter, then the complemented word, over `Option Bool`
  with `none` the delimiter. It has one delimiter and `w.length` of each bit.
* `Scs x len`: the strings `x i` have a common supersequence of length at most `len`.
* `sublist_split`, the synchronization step: if the letter `a` occurs in neither `p`
  nor `q`, a sublist `u ++ a :: v` of `p ++ a :: q` splits at `a`.
* `scs_iff_tern`: `Scs x len` iff the strings `tern (x i)` have a common supersequence
  with one delimiter and exactly `len` of each bit. Forward: pad a witness to length
  `len` and take its `tern`. Backward: the witness is `p`, the delimiter, `q`; every
  `x i` embeds in `p` and in the complement of `q`, the two have total length `2 len`,
  and the shorter one is a witness.
* `scs_cap`: a bound above the total input length is the total input length, so the
  prescribed counts can be taken at most that large.
* `stuck_scripts_iff_scs`: under a ring successor, the k + 3 supersequence scripts of
  the ternary instance, over 2k + 7 locks (`card_lock_tern`), reach a stuck state iff
  `Scs x len`. `stuck_oneWord_iff_scs`: so do at least k + 3 copies of one word over
  3k + 10 locks (`card_oneWord_tern`). `oneWord_tern_length`: that word has
  8 S + 18 k + 8 len + 28 operations, with S the total input length.
* `exists_one_word_scs`: the packaging, for every k, with the capped budget.

## Non-claims

These are model equivalences and size equalities. The W[1]-hardness of binary
length-bounded common supersequence in the number of strings is Pietrzak's theorem
(JCSS 67(4), 2003, Theorem 1); it is not formalized, and neither is any complexity
class or reduction time. With it, the equivalences here are the correctness of a
many-one reduction to stuck reachability with 2k + 7 locks, and with one literal word
and 3k + 10 locks. The alphabet has three letters: the binary prescribed-count
reduction from Partitioned Clique is in `SupersequenceClique`. No claim is
made about a Rust source program.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.

## Citations

The report, 9 November 2026, the ternary generic map; the backward direction
through the shorter of the two halves and the cap are intake. All are
deductions over lists, not quotations.
-/

namespace Minerva.Process.Deadlock.SupersequenceLength

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Supersequence
open scoped List

-- Counts over `Option Bool` read the same equality test as `Supersequence`.
attribute [local instance 2000] instBEqOfDecidableEq

/-! ## Strings -/

/-- The word, a delimiter, then the complemented word. -/
def tern (w : List Bool) : List (Option Bool) :=
  w.map some ++ none :: (w.map not).map some

/-- One delimiter and `len` of each bit. -/
def ternCount (len : ℕ) : Option Bool → ℕ
  | none => 1
  | some _ => len

variable {k : ℕ}

/-- The strings have a common supersequence of length at most `len`. -/
def Scs (x : Fin k → List Bool) (len : ℕ) : Prop :=
  ∃ w : List Bool, w.length ≤ len ∧ ∀ i, x i <+ w

/-- The total input length. -/
def total (x : Fin k → List Bool) : ℕ :=
  ∑ i, (x i).length

theorem count_tern_none (w : List Bool) : (tern w).count none = 1 := by
  simp [tern, List.count_eq_zero.mpr]

theorem count_tern_some (w : List Bool) (b : Bool) : (tern w).count (some b) = w.length := by
  have h1 : (w.map some).count (some b) = w.count b :=
    List.count_map_of_injective w some (Option.some_injective _) b
  have h2 : ((w.map not).map some).count (some b) = w.count (!b) := by
    rw [List.count_map_of_injective _ some (Option.some_injective _) b]
    have hinj : Function.Injective not := fun a c h => by simpa using h
    have h := List.count_map_of_injective w not hinj (!b)
    rwa [Bool.not_not] at h
  rw [tern, List.count_append, List.count_cons, h1, h2]
  simp

theorem tern_length (w : List Bool) : (tern w).length = 2 * w.length + 1 := by
  simp [tern]
  omega

theorem count_tern (w : List Bool) (a : Option Bool) : (tern w).count a = ternCount w.length a := by
  cases a with
  | none => exact count_tern_none w
  | some b => exact count_tern_some w b

theorem tern_sublist {x w : List Bool} (h : x <+ w) : tern x <+ tern w :=
  (h.map some).append (List.cons_sublist_cons.mpr ((h.map not).map some))

/-- A letter that occurs once splits the word. -/
theorem split_of_count_one {α : Type*} [DecidableEq α] {a : α} {y : List α}
    (h : y.count a = 1) : ∃ p q, y = p ++ a :: q ∧ a ∉ p ∧ a ∉ q := by
  have hmem : a ∈ y := List.count_pos_iff.mp (by omega)
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hmem
  rw [List.count_append, List.count_cons_self] at h
  exact ⟨p, q, rfl, List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega)⟩

/-- Synchronization: a sublist through a letter that occurs once on the right splits at
that letter. -/
theorem sublist_split {α : Type*} {a : α} {u v p q : List α} (h : u ++ a :: v <+ p ++ a :: q)
    (hp : a ∉ p) (hq : a ∉ q) : u <+ p ∧ v <+ q := by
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
      refine hq ?_
      rcases List.sublist_cons_iff.mp h₂ with h' | ⟨r, hr, h'⟩
      · exact h'.subset (by simp)
      · rw [List.cons_append, List.cons.injEq] at hr
        exact h'.subset (by simp [← hr.2])

/-- A word with no delimiter is a word of bits. -/
theorem exists_map_some : ∀ {p : List (Option Bool)}, none ∉ p → ∃ P : List Bool, p = P.map some
  | [], _ => ⟨[], rfl⟩
  | none :: _, h => absurd List.mem_cons_self h
  | some b :: p, h => by
    obtain ⟨P, rfl⟩ := exists_map_some fun hm => h (List.mem_cons_of_mem _ hm)
    exact ⟨b :: P, rfl⟩

theorem sublist_of_map_some {P Q : List Bool} (h : P.map some <+ Q.map some) : P <+ Q := by
  obtain ⟨l, hl, heq⟩ := List.sublist_map_iff.mp h
  rwa [(Option.some_injective Bool).list_map heq]

/-- Length-bounded supersequences of the strings are prescribed-count supersequences of
their ternary codes. -/
theorem scs_iff_tern (x : Fin k → List Bool) (len : ℕ) :
    Scs x len ↔ ∃ y : List (Option Bool), (∀ a, y.count a = ternCount len a) ∧
      ∀ i, tern (x i) <+ y := by
  constructor
  · rintro ⟨w, hw, hx⟩
    refine ⟨tern (w ++ List.replicate (len - w.length) false), fun a => ?_, fun i =>
      tern_sublist ((hx i).trans (List.sublist_append_left _ _))⟩
    rw [count_tern]
    congr 1
    simp
    omega
  · rintro ⟨y, hcount, hx⟩
    obtain ⟨p, q, rfl, hp, hq⟩ := split_of_count_one (hcount none)
    obtain ⟨P, rfl⟩ := exists_map_some hp
    obtain ⟨Q, rfl⟩ := exists_map_some hq
    have hc : ∀ b : Bool, P.count b + Q.count b = len := fun b => by
      have h := hcount (some b)
      rw [List.count_append, List.count_cons,
        List.count_map_of_injective P some (Option.some_injective _) b,
        List.count_map_of_injective Q some (Option.some_injective _) b] at h
      simpa [ternCount] using h
    have hlen : P.length + Q.length = 2 * len := by
      have h1 := List.count_true_add_count_false P
      have h2 := List.count_true_add_count_false Q
      have h3 := hc true
      have h4 := hc false
      omega
    have hsplit : ∀ i, x i <+ P ∧ (x i).map not <+ Q := fun i => by
      obtain ⟨h1, h2⟩ := sublist_split (hx i) hp hq
      exact ⟨sublist_of_map_some h1, sublist_of_map_some h2⟩
    by_cases hP : P.length ≤ len
    · exact ⟨P, hP, fun i => (hsplit i).1⟩
    · refine ⟨Q.map not, by simp; omega, fun i => ?_⟩
      have h := ((hsplit i).2).map not
      have hnn : (not ∘ not) = id := by
        funext b
        simp
      rwa [List.map_map, hnn, List.map_id] at h

/-- Every string is a sublist of the concatenation of all of them. -/
theorem sublist_flatten (x : Fin k → List Bool) (i : Fin k) : x i <+ (List.ofFn x).flatten :=
  List.sublist_flatten_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem length_flatten (x : Fin k → List Bool) : (List.ofFn x).flatten.length = total x := by
  rw [List.length_flatten, total, List.map_ofFn, List.sum_ofFn]
  rfl

/-- A bound above the total input length is the total input length. -/
theorem scs_cap (x : Fin k → List Bool) (len : ℕ) : Scs x len ↔ Scs x (min len (total x)) := by
  constructor
  · rintro ⟨w, hw, hx⟩
    by_cases h : len ≤ total x
    · exact ⟨w, by rwa [min_eq_left h], hx⟩
    · exact ⟨(List.ofFn x).flatten, by rw [length_flatten]; exact le_min (by omega) le_rfl,
        sublist_flatten x⟩
  · rintro ⟨w, hw, hx⟩
    exact ⟨w, hw.trans (min_le_left _ _), hx⟩

/-! ## Locks -/

/-- The lock count of the scripts of a ternary instance. -/
theorem card_lock_tern : Fintype.card (Lock k (Option Bool)) = 2 * k + 7 := by
  rw [Supersequence.card_lock]
  simp

/-- The lock count of the one word of a ternary instance. -/
theorem card_oneWord_tern :
    Fintype.card (Lock k (Option Bool) ⊕ (Fin k ⊕ Option Bool)) = 3 * k + 10 := by
  rw [OneWord.card_lock]
  simp

/-- The k + 3 scripts of the ternary instance reach a stuck state iff the binary strings
have a common supersequence of length at most `len`. -/
theorem stuck_scripts_iff_scs {succ : Fin k ⊕ Option Bool → Fin k ⊕ Option Bool}
    (hfix : ∀ t, succ t ≠ t) (hcyc : ∀ t t', ∃ n, succ^[n] t = t') (x : Fin k → List Bool)
    (len : ℕ) :
    system.closure (Stuck system Final)
        (root (scripts succ (fun i => tern (x i)) (ternCount len))) ↔ Scs x len :=
  (stuck_iff_supersequence hfix hcyc _ _).trans (scs_iff_tern x len).symm

section OneWord

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- At least k + 3 copies of the one word of the ternary instance reach a stuck state
iff the binary strings have a common supersequence of length at most `len`. -/
theorem stuck_oneWord_iff_scs {succ : Fin k ⊕ Option Bool → Fin k ⊕ Option Bool}
    (hfix : ∀ t, succ t ≠ t) (hcyc : ∀ t t', ∃ n, succ^[n] t = t')
    {order : List (Fin k ⊕ Option Bool)} (hnd : order.Nodup) (hall : ∀ t, t ∈ order)
    (hΘ : k + 3 ≤ Fintype.card Θ) (x : Fin k → List Bool) (len : ℕ) :
    system.closure (Stuck system Final)
        (root fun _ : Θ => OneWord.oneWord succ order (fun i => tern (x i)) (ternCount len)) ↔
      Scs x len :=
  (OneWord.stuck_oneWord_iff hfix hcyc hnd hall (by simpa using hΘ) _ _).trans
    (scs_iff_tern x len).symm

/-- The length of the one word of a ternary instance. -/
theorem oneWord_tern_length (succ : Fin k ⊕ Option Bool → Fin k ⊕ Option Bool)
    (x : Fin k → List Bool) (len : ℕ) :
    (OneWord.oneWord succ Finset.univ.toList (fun i => tern (x i)) (ternCount len)).length =
      8 * total x + 18 * k + 8 * len + 28 := by
  rw [OneWord.oneWord_length, Fintype.sum_option, Fintype.sum_bool]
  have hterm : ∀ i, 4 * (tern (x i)).length + 8 = 8 * (x i).length + 12 := fun i => by
    rw [tern_length]
    omega
  have hsum : ∑ i : Fin k, (4 * (tern (x i)).length + 8) = 8 * total x + 12 * k := by
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, total]
    omega
  rw [hsum]
  simp only [ternCount]
  omega

/-- The reduction from length-bounded binary supersequences to one word. The budget is
capped at the total input length, so the word has at most 16 S + 18 k + 28 operations,
over 3k + 10 locks. At least k + 3 copies reach a stuck state iff the strings have a
common supersequence of length at most `len`. -/
theorem exists_one_word_scs (k : ℕ) :
    ∃ W : (Fin k → List Bool) → ℕ → List (Op (Lock k (Option Bool) ⊕ (Fin k ⊕ Option Bool))),
      ∀ (x : Fin k → List Bool) (len : ℕ),
        (W x len).length = 8 * total x + 18 * k + 8 * min len (total x) + 28 ∧
        WF (fun _ : Θ => W x len) ∧ Balanced (fun _ : Θ => W x len) ∧
        Reduction.NoReacquire (fun _ : Θ => W x len) ∧
        (k + 3 ≤ Fintype.card Θ →
          (system.closure (Stuck system Final) (root fun _ : Θ => W x len) ↔ Scs x len)) := by
  obtain ⟨succ, hfix, hcyc⟩ := exists_ring (k := k) (A := Option Bool) (by simp)
  have hne : Nonempty (Fin k ⊕ Option Bool) := ⟨.inr none⟩
  refine ⟨fun x len => OneWord.oneWord succ Finset.univ.toList (fun i => tern (x i))
    (ternCount (min len (total x))), fun x len => ⟨oneWord_tern_length succ x _,
    Guarded.wf_copies (scripts_wf succ hfix _ _) (scripts_balanced succ hfix _ _) _,
    Guarded.balanced_copies (scripts_balanced succ hfix _ _) _,
    Guarded.noReacquire_copies (scripts_noReacquire succ hfix _ _)
      (scripts_balanced succ hfix _ _) _,
    fun hΘ => (stuck_oneWord_iff_scs hfix hcyc (Finset.nodup_toList _)
      (fun t => Finset.mem_toList.mpr (Finset.mem_univ t)) hΘ x _).trans (scs_cap x len).symm⟩⟩

end OneWord

end Minerva.Process.Deadlock.SupersequenceLength

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.count_tern_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.count_tern_none

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.count_tern_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.count_tern_some

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.tern_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.tern_length

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.count_tern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.count_tern

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.tern_sublist' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.tern_sublist

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.split_of_count_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.split_of_count_one

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.sublist_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.sublist_split

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.exists_map_some' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.exists_map_some

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.sublist_of_map_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.sublist_of_map_some

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.scs_iff_tern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.scs_iff_tern

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.sublist_flatten' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.sublist_flatten

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.length_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.length_flatten

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.scs_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.scs_cap

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.card_lock_tern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.card_lock_tern

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.card_oneWord_tern' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.card_oneWord_tern

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.stuck_scripts_iff_scs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.stuck_scripts_iff_scs

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.stuck_oneWord_iff_scs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.stuck_oneWord_iff_scs

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.oneWord_tern_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.oneWord_tern_length

/-- info: 'Minerva.Process.Deadlock.SupersequenceLength.exists_one_word_scs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLength.exists_one_word_scs

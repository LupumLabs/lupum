import Minerva.Process.Deadlock.Supersequence

/-!
# Contextual classes of lock words over a fixed lock set

## The question

Fix a finite set of locks. Call two balanced words equivalent when every balanced
context gives the same answer to stuck reachability. `Ratchet` shows that three locks
carry infinitely many classes (register Q393): its family has one word of about 4k
operations for each k, separated by one-thread contexts. How fast does the number of
classes grow with the length of the words?

## What the module owns

* `Equiv u v`: in every program whose words are `Balanced`, giving one thread the word
  `u` or the word `v` yields the same stuck reachability. It is reflexive, symmetric
  and transitive.
* `Separates P t u v`: with `u` at thread `t` the program reaches a stuck state, with
  `v` it reaches none, and both programs are `WF`, `Balanced` and free of re-acquires of
  a held lock. `Separated u v`: some context separates the two words in one direction.
  `not_equiv_of_separated`.
* `separates_of_no_supersequence`: in the supersequence scripts where every string is
  `x` and the prescribed counts are the letter counts of `x`, the follower of `x`
  reaches a stuck state. `separates_of_count_lt`: the follower of a string with more of
  some letter reaches none. `separates_of_not_sublist`: with a second string, neither
  does the follower of a string that is not a subsequence of `x`.
* `separated_followers`: with two strings, the followers of distinct strings are
  separated. `separated_followers_of_count`: so are the followers of strings with
  distinct letter counts, for one string.
* `exists_binary_family`: over the nine locks of `Lock 2 Bool`, distinct binary strings
  of length N give pairwise separated words of 4N + 6 operations, so the number of
  classes among words of that length is at least 2 ^ N. This is the new statement.
* `exists_unary_family`: over the five locks of `Lock 1 Unit` there are words of
  4n + 6 operations, one for each n, that end with no lock held and are pairwise
  separated. `not_finite_classes`: no finite set of words meets every class of `Equiv`.
  These restate the result of `Ratchet` for the relation `Equiv` with more locks; they
  add nothing to the lock count.

## Non-claims

`Ratchet.no_finite_summary` already refutes the representative route with three
locks; this module does not improve the lock count and does not settle Q393, which
`Ratchet` settled. The growth bound 2 ^ N is for nine locks; no growth rate is stated
for fewer. Neither module refutes fixed-parameter tractability. The separating contexts
have two threads over five locks and four threads over nine locks. `Equiv` quantifies over
`Balanced` contexts as the register states it; the separating contexts lie in the
smaller class of `WF`, `Balanced` programs without re-acquires, so the statement holds
for every class of contexts between the two. No complexity statement is formalized. No
claim is made about a Rust source program.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.
-/

namespace Minerva.Process.Deadlock.Classes

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Supersequence
open scoped List

-- Counts read the same equality test as `Supersequence`.
attribute [local instance 2000] instBEqOfDecidableEq

/-! ## The contextual relation -/

section Relation

variable {L : Type} [DecidableEq L]

/-- The two words give the same answer in every balanced context: whenever a thread of
a `Balanced` program is given the one word or the other, stuck reachability agrees. -/
def Equiv (u v : List (Op L)) : Prop :=
  ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ] (P : Θ → List (Op L)) (t : Θ), Balanced P →
    (system.closure (Stuck system Final) (root (Function.update P t u)) ↔
      system.closure (Stuck system Final) (root (Function.update P t v)))

/-- A context separates the two words, and both programs are `WF`, `Balanced` and free
of re-acquires of a held lock: with the first word a stuck state is reachable, with the
second none is. -/
def Separates {Θ : Type} [Fintype Θ] [DecidableEq Θ] (P : Θ → List (Op L)) (t : Θ)
    (u v : List (Op L)) : Prop :=
  (WF (Function.update P t u) ∧ Balanced (Function.update P t u) ∧
      Reduction.NoReacquire (Function.update P t u)) ∧
    (WF (Function.update P t v) ∧ Balanced (Function.update P t v) ∧
      Reduction.NoReacquire (Function.update P t v)) ∧
    system.closure (Stuck system Final) (root (Function.update P t u)) ∧
    ¬system.closure (Stuck system Final) (root (Function.update P t v))

/-- Some context separates the two words, in one direction or the other. -/
def Separated (u v : List (Op L)) : Prop :=
  ∃ (Θ : Type) (_ : Fintype Θ) (_ : DecidableEq Θ) (P : Θ → List (Op L)) (t : Θ),
    Separates P t u v ∨ Separates P t v u

theorem Equiv.refl (u : List (Op L)) : Equiv u u :=
  fun _ _ _ _ _ _ => Iff.rfl

theorem Equiv.symm {u v : List (Op L)} (h : Equiv u v) : Equiv v u :=
  fun Θ _ _ P t bal => (h Θ P t bal).symm

theorem Equiv.trans {u v w : List (Op L)} (h : Equiv u v) (h' : Equiv v w) : Equiv u w :=
  fun Θ _ _ P t bal => (h Θ P t bal).trans (h' Θ P t bal)

/-- Separated words are not equivalent. -/
theorem not_equiv_of_separated {u v : List (Op L)} (h : Separated u v) : ¬Equiv u v := by
  obtain ⟨Θ, _, _, P, t, h | h⟩ := h
  · intro he
    obtain ⟨⟨-, bal, -⟩, -, hu, hv⟩ := h
    have := he Θ (Function.update P t u) t bal
    rw [Function.update_idem, Function.update_idem] at this
    exact hv (this.mp hu)
  · intro he
    obtain ⟨⟨-, bal, -⟩, -, hv, hu⟩ := h
    have := he Θ (Function.update P t v) t bal
    rw [Function.update_idem, Function.update_idem] at this
    exact hu (this.mpr hv)

end Relation

/-! ## Followers of distinct strings -/

section Followers

variable {k : ℕ} {A : Type} [DecidableEq A] [Fintype A]

omit [Fintype A] in
theorem update_scripts (succ : Fin k ⊕ A → Fin k ⊕ A) (x : Fin k → List A) (L : A → ℕ)
    (i : Fin k) (w : List A) :
    Function.update (scripts succ x L) (.inl i) (follower succ i w) =
      scripts succ (Function.update x i w) L := by
  funext t
  cases t with
  | inl j =>
    by_cases hj : j = i
    · subst hj
      simp [scripts]
    · simp [scripts, Function.update_of_ne hj, Function.update_of_ne (fun h => hj (Sum.inl.inj h))]
  | inr a => simp [scripts]

variable [Nonempty (Fin k ⊕ A)] {succ : Fin k ⊕ A → Fin k ⊕ A}

/-- The context of a string `x`: every string is `x` and the prescribed counts are the
letter counts of `x`. The follower of `x` reaches a stuck state in it. The follower of
`w` reaches none unless `w` has a supersequence with the letter counts of `x` that also
contains `x` whenever there is a second string. -/
theorem separates_of_no_supersequence (hfix : ∀ t, succ t ≠ t)
    (hcyc : ∀ t t', ∃ n, succ^[n] t = t') (i : Fin k) (x w : List A)
    (hno : ¬∃ y : List A, (∀ a, y.count a = x.count a) ∧
      ∀ j, Function.update (fun _ : Fin k => x) i w j <+ y) :
    Separates (scripts succ (fun _ => x) fun a => x.count a) (.inl i)
      (follower succ i x) (follower succ i w) := by
  rw [Separates, update_scripts, update_scripts]
  refine ⟨⟨scripts_wf succ hfix _ _, scripts_balanced succ hfix _ _,
    scripts_noReacquire succ hfix _ _⟩, ⟨scripts_wf succ hfix _ _,
    scripts_balanced succ hfix _ _, scripts_noReacquire succ hfix _ _⟩, ?_, ?_⟩
  · refine (stuck_iff_supersequence hfix hcyc _ _).mpr ⟨x, fun _ => rfl, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  · exact fun h => hno ((stuck_iff_supersequence hfix hcyc _ _).mp h)

/-- A string with more of some letter is separated from `x`, for any number of
strings. -/
theorem separates_of_count_lt (hfix : ∀ t, succ t ≠ t)
    (hcyc : ∀ t t', ∃ n, succ^[n] t = t') (i : Fin k) {x w : List A} {a : A}
    (h : x.count a < w.count a) :
    Separates (scripts succ (fun _ => x) fun a => x.count a) (.inl i)
      (follower succ i x) (follower succ i w) := by
  refine separates_of_no_supersequence hfix hcyc i x w ?_
  rintro ⟨y, hy, hsub⟩
  have hw := hsub i
  rw [Function.update_self] at hw
  have := hw.count_le a
  rw [hy a] at this
  omega

/-- With a second string, a string that is not a subsequence of `x` is separated from
`x`. -/
theorem separates_of_not_sublist (hfix : ∀ t, succ t ≠ t)
    (hcyc : ∀ t t', ∃ n, succ^[n] t = t') {i j : Fin k} (hij : j ≠ i) {x w : List A}
    (h : ¬w <+ x) :
    Separates (scripts succ (fun _ => x) fun a => x.count a) (.inl i)
      (follower succ i x) (follower succ i w) := by
  refine separates_of_no_supersequence hfix hcyc i x w ?_
  rintro ⟨y, hy, hsub⟩
  have hw := hsub i
  have hx := hsub j
  rw [Function.update_self] at hw
  rw [Function.update_of_ne hij] at hx
  have hperm : y ~ x := List.perm_iff_count.mpr hy
  have hxy : x = y := hx.eq_of_length hperm.length_eq.symm
  exact h (hxy ▸ hw)

/-- With a second string, the followers of distinct strings are separated. -/
theorem separated_followers (hfix : ∀ t, succ t ≠ t) (hcyc : ∀ t t', ∃ n, succ^[n] t = t')
    {i j : Fin k} (hij : j ≠ i) {x w : List A} (h : x ≠ w) :
    Separated (follower succ i x) (follower succ i w) := by
  by_cases hwx : w <+ x
  · have hxw : ¬x <+ w := fun hxw => h (hxw.antisymm hwx)
    exact ⟨_, inferInstance, inferInstance, _, _,
      .inr (separates_of_not_sublist hfix hcyc hij hxw)⟩
  · exact ⟨_, inferInstance, inferInstance, _, _,
      .inl (separates_of_not_sublist hfix hcyc hij hwx)⟩

/-- The followers of strings with distinct letter counts are separated, for any number
of strings. -/
theorem separated_followers_of_count (hfix : ∀ t, succ t ≠ t)
    (hcyc : ∀ t t', ∃ n, succ^[n] t = t') (i : Fin k) {x w : List A} {a : A}
    (h : x.count a ≠ w.count a) : Separated (follower succ i x) (follower succ i w) := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · exact ⟨_, inferInstance, inferInstance, _, _,
      .inl (separates_of_count_lt hfix hcyc i hlt)⟩
  · exact ⟨_, inferInstance, inferInstance, _, _,
      .inr (separates_of_count_lt hfix hcyc i hgt)⟩

omit [Fintype A] [Nonempty (Fin k ⊕ A)] in
/-- A follower ends with no lock held. -/
theorem held_follower (hfix : ∀ t, succ t ≠ t) (i : Fin k) (w : List A) :
    held (follower succ i w) = ∅ :=
  scripts_balanced succ hfix (fun _ => w) (fun _ => 0) (.inl i)

end Followers

/-! ## Infinitely many classes -/

/-- The five locks of one string over one letter. -/
theorem card_lock_unary : Fintype.card (Lock 1 Unit) = 5 := by
  rw [Supersequence.card_lock]
  simp

/-- The nine locks of two strings over two letters. -/
theorem card_lock_binary : Fintype.card (Lock 2 Bool) = 9 := by
  rw [Supersequence.card_lock]
  simp

/-- Over five locks there are infinitely many contextual classes of balanced words: the
words `f n` have `4 n + 6` operations, end with no lock held, and are pairwise separated
by contexts that are `WF`, `Balanced` and free of re-acquires. `Ratchet` has the same
with three locks. -/
theorem exists_unary_family :
    ∃ f : ℕ → List (Op (Lock 1 Unit)),
      (∀ n, held (f n) = ∅) ∧ (∀ n, (f n).length = 4 * n + 6) ∧
        ∀ n n', n ≠ n' → Separated (f n) (f n') := by
  obtain ⟨succ, hfix, hcyc⟩ := exists_ring (k := 1) (A := Unit) (by simp)
  have hne : Nonempty (Fin 1 ⊕ Unit) := ⟨.inr ()⟩
  refine ⟨fun n => follower succ 0 (List.replicate n ()), fun n => held_follower hfix 0 _,
    fun n => by rw [follower_length, List.length_replicate], fun n n' hn => ?_⟩
  exact separated_followers_of_count hfix hcyc 0 (a := ())
    (by simpa [List.count_replicate] using hn)

/-- Over nine locks the number of classes among words of length `4 N + 6` is at least
`2 ^ N`: the words of distinct binary strings are pairwise separated. -/
theorem exists_binary_family :
    ∃ f : List Bool → List (Op (Lock 2 Bool)),
      (∀ x, held (f x) = ∅) ∧ (∀ x, (f x).length = 4 * x.length + 6) ∧
        ∀ x x', x ≠ x' → Separated (f x) (f x') := by
  obtain ⟨succ, hfix, hcyc⟩ := exists_ring (k := 2) (A := Bool) (by simp)
  have hne : Nonempty (Fin 2 ⊕ Bool) := ⟨.inr true⟩
  exact ⟨fun x => follower succ 0 x, fun x => held_follower hfix 0 _,
    fun x => follower_length succ 0 x,
    fun x x' hx => separated_followers hfix hcyc (i := 0) (j := 1) (by decide) hx⟩

/-- No finite set of words meets every contextual class over five locks. -/
theorem not_finite_classes (S : Finset (List (Op (Lock 1 Unit)))) :
    ∃ w : List (Op (Lock 1 Unit)), held w = ∅ ∧ ∀ s ∈ S, ¬Equiv w s := by
  obtain ⟨f, hbal, -, hsep⟩ := exists_unary_family
  by_contra hno
  have hrep : ∀ n, ∃ s ∈ S, Equiv (f n) s := by
    intro n
    by_contra hn
    exact hno ⟨f n, hbal n, fun s hs he => hn ⟨s, hs, he⟩⟩
  choose g hg1 hg2 using hrep
  have hinj : Function.Injective fun n => (⟨g n, hg1 n⟩ : S) := by
    intro n n' hnn
    by_contra hne
    have hgg : g n = g n' := congrArg Subtype.val hnn
    exact not_equiv_of_separated (hsep n n' hne)
      ((hg2 n).trans (hgg ▸ (hg2 n').symm))
  exact not_injective_infinite_finite _ hinj

end Minerva.Process.Deadlock.Classes

/-- info: 'Minerva.Process.Deadlock.Classes.Equiv.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.Equiv.refl

/-- info: 'Minerva.Process.Deadlock.Classes.Equiv.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.Equiv.symm

/-- info: 'Minerva.Process.Deadlock.Classes.Equiv.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.Equiv.trans

/-- info: 'Minerva.Process.Deadlock.Classes.not_equiv_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.not_equiv_of_separated

/-- info: 'Minerva.Process.Deadlock.Classes.update_scripts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.update_scripts

/-- info: 'Minerva.Process.Deadlock.Classes.separates_of_no_supersequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.separates_of_no_supersequence

/-- info: 'Minerva.Process.Deadlock.Classes.separates_of_count_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.separates_of_count_lt

/-- info: 'Minerva.Process.Deadlock.Classes.separates_of_not_sublist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.separates_of_not_sublist

/-- info: 'Minerva.Process.Deadlock.Classes.separated_followers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.separated_followers

/-- info: 'Minerva.Process.Deadlock.Classes.separated_followers_of_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.separated_followers_of_count

/-- info: 'Minerva.Process.Deadlock.Classes.held_follower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.held_follower

/-- info: 'Minerva.Process.Deadlock.Classes.card_lock_unary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.card_lock_unary

/-- info: 'Minerva.Process.Deadlock.Classes.card_lock_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.card_lock_binary

/-- info: 'Minerva.Process.Deadlock.Classes.exists_unary_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.exists_unary_family

/-- info: 'Minerva.Process.Deadlock.Classes.exists_binary_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.exists_binary_family

/-- info: 'Minerva.Process.Deadlock.Classes.not_finite_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Classes.not_finite_classes

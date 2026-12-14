import Minerva.Process.Deadlock.HistoryWords

/-!
# Acquisition histories: exact joint reachability of nested lock endpoints

THEOREM AH. For a `Nested` and `NoReacquire` program over finitely many threads, a
tuple of executed prefixes, one for each thread, is jointly reachable from the root
exactly when the held sets are pairwise disjoint and the union of the acquisition
histories is acyclic (`reaches_iff`, `jointlyReachable_iff`).

## Setting

The step rule of `Locks`. A prefix `u i` of the script `P i` is an endpoint of thread
`i`. A tuple of endpoints is jointly reachable when one reachable state has each
thread at its endpoint (`Reaches`). `JointlyReachable P k` is the same test at the
positions `k i` (`take`). `Nested` and `NoReacquire` are the predicates of
`Reduction`.

## What the module owns

* Vocabulary: `Reaches`, `JointlyReachable`, `HistU u` (the union of the histories of
  `HistoryWords`), `Acyclic u`, `HeldDisjoint u`, and `acyclic_of_rank`. `HistU` and
  `HeldDisjoint` are decidable over finitely many threads.
* Necessity, with no premise on the program: a reachable tuple has disjoint held sets
  (`heldDisjoint_of_reaches`) and an acyclic union (`acyclic_of_reaches`). The proof
  goes along the path. An acquire adds edges into its lock only, and that lock was
  free, so it has no outgoing edge.
* Solo runs: `reach_solo` runs one thread along a word while the other holders stay;
  `reach_solo_suffix` is the form for a suffix of a nested script.
* Sufficiency (`reaches_of_acyclic`): strong induction on the total prefix length.
  With all held sets empty, the threads run their prefixes one after another
  (`reaches_of_empty`). Otherwise a held lock `c` has no history edge into the held
  union (a sink). Its owner runs its suffix from the last acquire of `c` last: the
  suffix acquires no lock that another thread holds, because each such acquire is a
  history edge from `c`, and it releases no earlier held lock (`persist`). This is the
  topological schedule of the report, read from the end.

## Non-claims

`Nested` alone does not give AH: `+A +A -A` is `StackOk` and `WF` and blocks at its
second acquire, while its end tuple has no held lock and no edge
(`HistoryExamples.reacquire_excluded`). So the sufficiency premise is `Nested` and
`NoReacquire`. This is the premise of the report made explicit, not a deviation: its
well-formed words never acquire a lock they hold (`R:51`). `reaches_of_acyclic` assumes
`Nested` and `NoReacquire` on all of `P`; the proof uses them only up to the prefixes.
`Nested` does not give `Balanced`. The 17-state pair of `HistoryExamples` pins the
failure of sufficiency off `Nested`. No executable
acyclicity test is given; the pins use a rank (`acyclic_of_rank`). These are model
theorems over the script semantics of `Locks`; they make no claim about a Rust source
program.

## Placement

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it. It imports `HistoryWords`;
`Pattern` consumes it.

## Citations

The report, Theorem AH (`R:103-113`), and the intake, Audit 2 (O63). The
statement is a deduction over our semantics, not a quotation.
-/

namespace Minerva.Process.Deadlock.History

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Reduction

variable {L Θ : Type*}

/-! ## Joint reachability -/

section Joint

variable [DecidableEq L] [DecidableEq Θ]

/-- One reachable state has each thread at the end of its prefix `u i`. -/
def Reaches (P u : Θ → List (Op L)) : Prop :=
  ∃ s, system.Reach (root P) s ∧ ∀ i, P i = u i ++ s.program i

/-- The positions `k` are jointly reachable. -/
def JointlyReachable (P : Θ → List (Op L)) (k : Θ → ℕ) : Prop :=
  Reaches P fun i => (P i).take (k i)

/-- The union of the acquisition histories. -/
def HistU (u : Θ → List (Op L)) (a b : L) : Prop :=
  ∃ i, Hist (u i) a b

/-- The union of the acquisition histories has no cycle. -/
def Acyclic (u : Θ → List (Op L)) : Prop :=
  ∀ a, ¬Relation.TransGen (HistU u) a a

/-- The held sets of distinct threads are disjoint. -/
def HeldDisjoint (u : Θ → List (Op L)) : Prop :=
  ∀ i j, i ≠ j → Disjoint (held (u i)) (held (u j))

omit [DecidableEq L] [DecidableEq Θ] in
/-- A rank that increases along every edge excludes a cycle. -/
theorem acyclic_of_rank {u : Θ → List (Op L)} (f : L → ℕ)
    (h : ∀ a b, HistU u a b → f a < f b) : Acyclic u := by
  have key : ∀ {a b}, Relation.TransGen (HistU u) a b → f a < f b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ _ hab
    | tail _ hbc ih => exact ih.trans (h _ _ hbc)
  exact fun a ha => lt_irrefl _ (key ha)

/-- On a reachable state, the holder of each lock is read off the executed prefixes. -/
theorem holder_of_reach {P : Θ → List (Op L)} {s : State L Θ} (hs : system.Reach (root P) s)
    {u : Θ → List (Op L)} (hu : ∀ i, P i = u i ++ s.program i) (i : Θ) (l : L) :
    s.holder l = some i ↔ l ∈ held (u i) := by
  obtain ⟨u', hP, hH⟩ := tracks_of_reach hs i
  rw [hH, List.append_cancel_right (hP.symm.trans (hu i))]

/-- A reachable tuple has pairwise disjoint held sets. -/
theorem heldDisjoint_of_reaches {P u : Θ → List (Op L)} (h : Reaches P u) : HeldDisjoint u := by
  obtain ⟨s, hs, hu⟩ := h
  intro i j hij
  rw [Finset.disjoint_left]
  intro l hi hj
  have h1 := (holder_of_reach hs hu i l).mpr hi
  have h2 := (holder_of_reach hs hu j l).mpr hj
  exact hij (Option.some.inj (h1.symm.trans h2))

/-- A reachable tuple has an acyclic history union. No premise on the program. -/
theorem acyclic_of_reaches {P u : Θ → List (Op L)} (h : Reaches P u) : Acyclic u := by
  obtain ⟨s, hs, hu⟩ := h
  induction hs generalizing u with
  | refl =>
    have hnil : ∀ i, u i = [] := fun i => by
      have := congrArg List.length (hu i)
      simp only [root, List.length_append] at this
      exact List.length_eq_zero_iff.mp (by omega)
    intro a ha
    obtain ⟨b, ⟨i, x, y, hw, -⟩, -⟩ := Relation.TransGen.head'_iff.mp ha
    rw [hnil i] at hw
    simp at hw
  | @tail s₀ s hs₀ hm ih =>
    obtain ⟨j, hj⟩ := hm
    have ht := tracks_of_reach hs₀
    choose u₀ hu₀ hH₀ using ht
    have hacyc := ih hu₀
    have hj' : fire s₀ j = some s := hj
    -- The step moves thread `j` by one operation.
    obtain ⟨op, hop, hprog⟩ : ∃ op, s₀.program j = op :: s.program j ∧
        ∀ i, i ≠ j → s.program i = s₀.program i := by
      rcases fire_eq_some_iff.mp hj' with ⟨l, rest, hk, -, rfl⟩ | ⟨l, rest, hk, -, rfl⟩
      · exact ⟨.acquire l, by simp [hk], fun i hi => by simp [hi]⟩
      · exact ⟨.release l, by simp [hk], fun i hi => by simp [hi]⟩
    have hui : ∀ i, i ≠ j → u i = u₀ i := fun i hi => by
      have := (hu i).symm.trans (hu₀ i)
      rw [hprog i hi] at this
      exact List.append_cancel_right this
    have huj : u j = u₀ j ++ [op] := by
      have := (hu j).symm.trans (hu₀ j)
      rw [hop] at this
      exact List.append_cancel_right (this.trans (by simp))
    have hedge : ∀ a b, HistU u a b → HistU u₀ a b ∨ (op = .acquire b ∧ a ∈ held (u₀ j)) := by
      rintro a b ⟨i, hi⟩
      by_cases hij : i = j
      · subst hij
        rw [huj] at hi
        rcases hist_snoc hi with h | h
        · exact Or.inl ⟨i, h⟩
        · exact Or.inr h
      · rw [hui i hij] at hi
        exact Or.inl ⟨i, hi⟩
    cases op with
    | release l =>
      intro a ha
      refine hacyc a (Relation.TransGen.mono (fun x y hxy => ?_) ha)
      rcases hedge x y hxy with h | ⟨h, -⟩
      · exact h
      · cases h
    | acquire l =>
      have hfree : s₀.holder l = none := by
        rcases fire_eq_some_iff.mp hj' with ⟨l', rest, hk, hf, -⟩ | ⟨l', rest, hk, -, -⟩
        · rw [hop] at hk
          cases hk
          exact hf
        · rw [hop] at hk
          cases hk
      have hnot : ∀ i, l ∉ held (u₀ i) := fun i hl => by
        rw [← hH₀ i l, hfree] at hl
        cases hl
      have hR : ∀ x y, HistU u x y → HistU u₀ x y ∨ y = l := by
        intro x y hxy
        rcases hedge x y hxy with h | ⟨h, -⟩
        · exact Or.inl h
        · cases h
          exact Or.inr rfl
      have hl : ∀ y, ¬HistU u l y := by
        rintro y hy
        rcases hedge l y hy with ⟨i, hi⟩ | ⟨-, h⟩
        · exact hnot i hi.src_mem
        · exact hnot j h
      intro a ha
      have ha' : a ≠ l := by
        rintro rfl
        obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp ha
        exact hl b hb
      exact hacyc a (transGen_of_sink hR hl ha ha')

/-! ## Solo runs -/

/-- One thread runs a word while every other holder stays. Each acquire takes a lock
that the thread does not hold and that no other thread holds (`busy` covers the other
holders); each release returns a lock the thread holds. -/
theorem reach_solo {busy : L → Prop} {i : Θ} :
    ∀ (w : List (Op L)) (s : State L Θ) (H : Finset L) (rest : List (Op L)),
      (∀ l, s.holder l = some i ↔ l ∈ H) →
      (∀ l j, j ≠ i → s.holder l = some j → busy l) →
      s.program i = w ++ rest →
      (∀ x l y, w = x ++ .acquire l :: y → l ∉ x.foldl record H ∧ ¬busy l) →
      (∀ x l y, w = x ++ .release l :: y → l ∈ x.foldl record H) →
      ∃ t, system.Reach s t ∧ t.program = Function.update s.program i rest
  | [], s, H, rest, _, _, hp, _, _ => by
    refine ⟨s, .refl _ _, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj
      simpa using hp
    · simp [hj]
  | .acquire l :: w, s, H, rest, hH, hbusy, hp, hacq, hrel => by
    obtain ⟨hlH, hlb⟩ := hacq [] l w rfl
    have hfree : s.holder l = none := by
      cases hsl : s.holder l with
      | none => rfl
      | some j =>
        by_cases hj : j = i
        · subst hj
          exact absurd ((hH l).mp hsl) hlH
        · exact absurd (hbusy l j hj hsl) hlb
    have hstep : system.step s i ⟨Function.update s.program i (w ++ rest),
        Function.update s.holder l (some i)⟩ :=
      fire_eq_some_iff.mpr (Or.inl ⟨l, _, by simpa using hp, hfree, rfl⟩)
    obtain ⟨t, ht, htp⟩ := reach_solo (busy := busy) (i := i) w
      ⟨Function.update s.program i (w ++ rest),
        Function.update s.holder l (some i)⟩ (insert l H) rest
      (fun l' => by
        by_cases hl' : l' = l
        · subst hl'
          simp
        · simp [hH l', hl'])
      (fun l' j hj h => by
        dsimp only at h
        by_cases hl' : l' = l
        · subst hl'
          simp only [Function.update_self, Option.some.injEq] at h
          exact absurd h.symm hj
        · rw [Function.update_of_ne hl'] at h
          exact hbusy l' j hj h)
      (by simp)
      (fun x l' y hw => hacq (.acquire l :: x) l' y (by rw [hw]; rfl))
      (fun x l' y hw => hrel (.acquire l :: x) l' y (by rw [hw]; rfl))
    exact ⟨t, LTS.Reach.head hstep ht, by rw [htp]; simp⟩
  | .release l :: w, s, H, rest, hH, hbusy, hp, hacq, hrel => by
    have hlH : l ∈ H := hrel [] l w rfl
    have hstep : system.step s i ⟨Function.update s.program i (w ++ rest),
        Function.update s.holder l none⟩ :=
      fire_eq_some_iff.mpr (Or.inr ⟨l, _, by simpa using hp, (hH l).mpr hlH, rfl⟩)
    obtain ⟨t, ht, htp⟩ := reach_solo (busy := busy) (i := i) w
      ⟨Function.update s.program i (w ++ rest),
        Function.update s.holder l none⟩ (H.erase l) rest
      (fun l' => by
        by_cases hl' : l' = l
        · subst hl'
          simp
        · simp [hH l', hl'])
      (fun l' j hj h => by
        dsimp only at h
        by_cases hl' : l' = l
        · subst hl'
          simp at h
        · rw [Function.update_of_ne hl'] at h
          exact hbusy l' j hj h)
      (by simp)
      (fun x l' y hw => hacq (.release l :: x) l' y (by rw [hw]; rfl))
      (fun x l' y hw => hrel (.release l :: x) l' y (by rw [hw]; rfl))
    exact ⟨t, LTS.Reach.head hstep ht, by rw [htp]; simp⟩

/-- A word that runs from the held set of its prefix, with no other holder in the way. -/
theorem reach_solo_suffix {P : Θ → List (Op L)} {s : State L Θ} {i : Θ} {busy : L → Prop}
    {v w r : List (Op L)} (hs : StackOk [] (P i)) (hf : Fresh (P i)) (hP : P i = v ++ w ++ r)
    (hH : ∀ l, s.holder l = some i ↔ l ∈ held v)
    (hbusy : ∀ l j, j ≠ i → s.holder l = some j → busy l) (hp : s.program i = w ++ r)
    (hacq : ∀ x l y, w = x ++ .acquire l :: y → ¬busy l) :
    ∃ t, system.Reach s t ∧ t.program = Function.update s.program i r := by
  refine reach_solo w s (held v) r hH hbusy hp (fun x l y hw => ⟨?_, hacq x l y hw⟩)
    (fun x l y hw => ?_)
  · have := hf (v ++ x) l (y ++ r) (by rw [hP, hw]; simp)
    rwa [held, List.foldl_append] at this
  · have := wf_of_nested hs hf (v ++ x) l (y ++ r) (by rw [hP, hw]; simp)
    rwa [held, List.foldl_append] at this

/-! ## Theorem AH -/

/-- With every held set empty, the threads run their prefixes one after another. -/
theorem reaches_of_empty [Fintype Θ] {P u : Θ → List (Op L)} (hn : Nested P)
    (hr : NoReacquire P) (hpre : ∀ i, ∃ r, P i = u i ++ r) (hemp : ∀ i, held (u i) = ∅) :
    Reaches P u := by
  choose r hr' using hpre
  have key : ∀ ts : List Θ, ts.Nodup → ∃ s, system.Reach (root P) s ∧
      ∀ i, s.program i = if i ∈ ts then r i else P i := by
    intro ts
    induction ts with
    | nil => exact fun _ => ⟨root P, .refl _ _, fun i => by simp [root]⟩
    | cons t ts ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨s, hs, hp⟩ := ih hnd.2
      have hnone : ∀ l j, s.holder l ≠ some j := by
        intro l j h
        obtain ⟨u', hP, hH⟩ := tracks_of_reach hs j
        have hl := (hH l).mp h
        by_cases hj : j ∈ ts
        · rw [hp j, if_pos hj, hr' j] at hP
          rw [List.append_cancel_right hP.symm, hemp j] at hl
          simp at hl
        · rw [hp j, if_neg hj] at hP
          have : u' = [] := by
            have := congrArg List.length hP
            simp only [List.length_append] at this
            exact List.length_eq_zero_iff.mp (by omega)
          rw [this] at hl
          simp [held] at hl
      obtain ⟨t', ht', htp⟩ := reach_solo_suffix (P := P) (s := s) (i := t)
        (busy := fun _ => False) (v := []) (w := u t) (r := r t) (hn t) (hr t)
        (by simpa using hr' t) (fun l => by simp [held, hnone l t])
        (fun l j _ h => hnone l j h) (by rw [hp t, if_neg hnd.1, hr' t])
        (fun _ _ _ _ h => h)
      refine ⟨t', hs.trans ht', fun i => ?_⟩
      rw [htp]
      by_cases hit : i = t
      · subst hit
        simp
      · simp [hit, hp i]
  obtain ⟨s, hs, hp⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  exact ⟨s, hs, fun i => by rw [hp i, if_pos (by simp), hr' i]⟩

/-- Sufficiency of AH: disjoint held sets and an acyclic union give a reachable tuple. -/
theorem reaches_of_acyclic [Fintype Θ] {P : Θ → List (Op L)} (hn : Nested P)
    (hr : NoReacquire P) :
    ∀ u : Θ → List (Op L), (∀ i, ∃ r, P i = u i ++ r) → HeldDisjoint u → Acyclic u →
      Reaches P u := by
  suffices H : ∀ N, ∀ u : Θ → List (Op L), ∑ i, (u i).length = N →
      (∀ i, ∃ r, P i = u i ++ r) → HeldDisjoint u → Acyclic u → Reaches P u from
    fun u => H _ u rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro u hN hpre hdisj hacyc
  by_cases hall : ∀ i, held (u i) = ∅
  · exact reaches_of_empty hn hr hpre hall
  push Not at hall
  obtain ⟨i₀, hi₀⟩ := hall
  let U : Finset L := Finset.univ.biUnion fun i => held (u i)
  have hU : ∀ l, l ∈ U ↔ ∃ j, l ∈ held (u j) := by simp [U]
  have hne : U.Nonempty := by
    obtain ⟨l, hl⟩ := hi₀
    exact ⟨l, (hU l).mpr ⟨i₀, hl⟩⟩
  obtain ⟨c, hcU, hsink⟩ := exists_sink U hne hacyc
  obtain ⟨i, hci⟩ := (hU c).mp hcU
  obtain ⟨w', B, hui, h1, h2⟩ := mem_held_iff.mp hci
  obtain ⟨r, hr'⟩ := hpre i
  have hPi : P i = w' ++ .acquire c :: B ++ r := by simp [hr', hui]
  have hpers := persist (hn i) (hr i) hPi h2
  have hfi : Fresh (u i) := by have := hr i; rw [hr'] at this; exact Fresh.prefix this
  -- The prefix of thread `i` before the last acquire of `c`.
  let u' := Function.update u i w'
  have hsub : ∀ j, held (u' j) ⊆ held (u j) := by
    intro j
    by_cases hj : j = i
    · subst hj
      intro a ha
      simp only [u', Function.update_self] at ha
      rw [hui, held_split]
      exact mem_foldl_of_not_release (Finset.mem_insert_of_mem ha) (hpers a ha)
    · simp [u', hj]
  have hhist : ∀ a b, HistU u' a b → HistU u a b := by
    rintro a b ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      simp only [u', Function.update_self] at hj
      refine ⟨j, ?_⟩
      have hfz : Fresh (w' ++ .acquire c :: B) := by rw [← hui]; exact hfi
      have := hist_append hfz (fun a ha h => ?_) hj
      · rwa [← hui] at this
      · rw [List.mem_cons] at h
        rcases h with h | h
        · cases h
        · exact hpers a ha h
    · exact ⟨j, by simpa [u', hji] using hj⟩
  have hlt : ∑ j, (u' j).length < N := by
    rw [← hN]
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · subst hj
        simp [u', hui]
      · simp [u', hj]
    · exact ⟨i, Finset.mem_univ _, by simp [u', hui]⟩
  obtain ⟨s', hs', hp'⟩ := ih _ hlt u' rfl
    (fun j => by
      by_cases hj : j = i
      · subst hj
        exact ⟨.acquire c :: B ++ r, by simp [u', hPi]⟩
      · simpa [u', hj] using hpre j)
    (fun j k hjk => Finset.disjoint_of_subset_left (hsub j)
      (Finset.disjoint_of_subset_right (hsub k) (hdisj j k hjk)))
    (fun a ha => hacyc a (Relation.TransGen.mono hhist ha))
  have hprog : s'.program i = (.acquire c :: B) ++ r := by
    have := (hp' i).symm.trans hPi
    simp only [u', Function.update_self] at this
    exact List.append_cancel_left (this.trans (by simp))
  obtain ⟨t, ht, htp⟩ := reach_solo_suffix (P := P) (s := s') (i := i)
    (busy := fun l => ∃ j, j ≠ i ∧ l ∈ held (u j)) (v := w') (w := .acquire c :: B) (r := r)
    (hn i) (hr i) (by simp [hPi])
    (fun l => by rw [holder_of_reach hs' hp' i l]; simp [u'])
    (fun l j hj h => ⟨j, hj, by
      have := (holder_of_reach hs' hp' j l).mp h
      simpa [u', hj] using this⟩)
    hprog
    (by
      rintro x l y hw ⟨j, hj, hl⟩
      cases x with
      | nil =>
        cases hw
        exact Finset.disjoint_left.mp (hdisj i j (Ne.symm hj)) hci hl
      | cons op x =>
        simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨-, rfl⟩ := hw
        refine hsink l ((hU l).mpr ⟨j, hl⟩) ⟨i, ?_⟩
        exact (hist_iff_of_last hui h1 h2).mpr (by simp))
  refine ⟨t, hs'.trans ht, fun j => ?_⟩
  rw [htp]
  by_cases hj : j = i
  · subst hj
    simp [hr']
  · rw [Function.update_of_ne hj]
    simpa [u', hj] using hp' j

/-- THEOREM AH. For `Nested` and `NoReacquire` scripts, a tuple of prefixes is jointly
reachable exactly when its held sets are pairwise disjoint and the union of its
acquisition histories is acyclic. -/
theorem reaches_iff [Fintype Θ] {P u : Θ → List (Op L)} (hn : Nested P) (hr : NoReacquire P)
    (hpre : ∀ i, ∃ r, P i = u i ++ r) : Reaches P u ↔ HeldDisjoint u ∧ Acyclic u :=
  ⟨fun h => ⟨heldDisjoint_of_reaches h, acyclic_of_reaches h⟩,
    fun h => reaches_of_acyclic hn hr u hpre h.1 h.2⟩

/-- AH at positions: the exact endpoint test, the specification of the Q306 validator. -/
theorem jointlyReachable_iff [Fintype Θ] {P : Θ → List (Op L)} (hn : Nested P)
    (hr : NoReacquire P) (k : Θ → ℕ) :
    JointlyReachable P k ↔
      HeldDisjoint (fun i => (P i).take (k i)) ∧ Acyclic (fun i => (P i).take (k i)) :=
  reaches_iff hn hr fun i => ⟨(P i).drop (k i), (List.take_append_drop _ _).symm⟩

end Joint

section DecideJoint

variable [DecidableEq L]

instance [Fintype Θ] (u : Θ → List (Op L)) (a b : L) : Decidable (HistU u a b) :=
  inferInstanceAs (Decidable (∃ i, Hist (u i) a b))

instance [Fintype Θ] [DecidableEq Θ] (u : Θ → List (Op L)) : Decidable (HeldDisjoint u) :=
  inferInstanceAs (Decidable (∀ i j, i ≠ j → Disjoint (held (u i)) (held (u j))))

end DecideJoint

end Minerva.Process.Deadlock.History

/-- info: 'Minerva.Process.Deadlock.History.acyclic_of_rank' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.acyclic_of_rank

/-- info: 'Minerva.Process.Deadlock.History.holder_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.holder_of_reach

/-- info: 'Minerva.Process.Deadlock.History.heldDisjoint_of_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.heldDisjoint_of_reaches

/-- info: 'Minerva.Process.Deadlock.History.acyclic_of_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.acyclic_of_reaches

/-- info: 'Minerva.Process.Deadlock.History.reach_solo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.reach_solo

/-- info: 'Minerva.Process.Deadlock.History.reach_solo_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.reach_solo_suffix

/-- info: 'Minerva.Process.Deadlock.History.reaches_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.reaches_of_empty

/-- info: 'Minerva.Process.Deadlock.History.reaches_of_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.reaches_of_acyclic

/-- info: 'Minerva.Process.Deadlock.History.reaches_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.reaches_iff

/-- info: 'Minerva.Process.Deadlock.History.jointlyReachable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.jointlyReachable_iff

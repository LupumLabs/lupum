import Minerva.Process.Deadlock.Locks
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic

/-!
# Projection of lock programs to thread sets, the lock-count cutoff, and word copies

## The question

`Locks.stuck_waitCycle` reads a reachable stuck state of a `WF` and `Balanced`
program as a reachable wait-for cycle. How many threads does such a cycle need, and
which threads can we delete without a change of the verdict?

## What the module owns

* `Locks.restrict P S`, the padded form: the threads of `S` keep their words, the
  other threads get the empty word. The thread type stays `Θ`. This form composes
  with `Tracks`, `stuck_waitCycle` and `WaitCycle.closure_stuck` over one
  `Fintype Θ`, and a word copy is a permutation of `Θ`, not a map between subtypes.
  `wf_restrict` and `balanced_restrict` keep the premises. The bridge
  `stuck_reachable_restrict_iff_subtype` gives the renumbered form: under `WF` and
  `Balanced`, the program `fun j : S => P j` over the subtype reaches a stuck state
  iff `restrict P S` does (`State.pad`, `State.unpad`, `reach_pad`, `reach_unpad`).
* Projection (packet Theorem P). `reach_project`: for each reachable state of `P`
  there is a reachable state of `restrict P S` with the same remaining words on
  `S`. The schedule can use threads outside `S`: delete their steps. A deleted
  thread takes its acquires with its releases, and on `S` the holders are the held
  sets of the same prefixes (`Tracks.holder_iff`). `reach_lift` is the converse,
  with the threads outside `S` at the root. `reach_restrict_iff` is the exact form:
  a position tuple on `S` is reachable in the projection iff it is the `S` part of
  a reachable state of `P`. Neither direction keeps the positions outside `S`.
* `waitCycle_project`: a wait-for cycle through `j` in a reachable state of `P`
  whose forward wait-for closure lies in `C ⊆ S` is a wait-for cycle of a reachable
  state of `restrict P S`, and `stuck_restrict_of_cycle` extends it to a stuck state
  of `restrict P S`. No `WF` or `Balanced` premise. `stuck_of_restrict`: under `WF` and `Balanced`, a stuck state
  of a projection gives a stuck state of `P`.
* Support. `exists_cycle_support`: the forward wait-for closure of a thread on a
  cycle is closed, and each of its threads holds a lock. Holders are exclusive, so
  the closure has at most as many threads as locks (`card_le_of_holds`), and at most
  `(alph w).card` threads with the word `w` (`card_le_alph`). `alph w` is the set of
  locks that `w` acquires.
* The cutoff `stuck_reachable_iff_exists_projection`: for `WF` and `Balanced`
  programs over finite thread and lock types, `P` reaches a stuck state iff some
  projection to at most min (card Θ) (card L) threads does.
  `stuck_reachable_iff_exists_projection_used` bounds the set by the locks that the
  words acquire, with no finite lock type (`card_le_used`).
* Renaming. `State.rename σ` moves a state along `σ : Θ ≃ Θ'`. `reach_rename`: it
  maps reachable states of `P` to reachable states of `P ∘ σ.symm`. The step rule
  reads thread identity only to match a release with its holder.
* The copy theorem `stuck_reachable_iff_restrict_of_copies`: let every thread
  `i ∉ S` have at least `(alph (P i)).card` threads in `S` with the word `P i`.
  Then `P` reaches a stuck state iff `restrict P S` does. Proof: take the closure
  of a cycle; while a thread `i` of it is outside `S`, its word has more threads in
  the closure than the word acquires locks unless `S` has a copy `j` of the word
  outside the closure; swap `i` and `j`. `stuck_reachable_iff_restrict_of_min_copies`: the
  packet form, where `S` keeps min (c, card L) of the c threads of each word.
* A re-acquire is a wait-for cycle of length one, so no pre-scan for re-acquires
  is needed. The pins are in `ProjectionExamples`.

## Non-claims

These are model theorems over the script semantics of `Locks`. The module states no
FPT, XNLP or W[1] result and no complexity or cost bound. It makes no claim about a
Rust program, and the shipped explorer does not project: it explores the full
product. The copy theorem is a statement about stuck reachability only. It does not
claim that the schedules or position tuples of the deleted copies survive. It
reads literal word equality, not equal held-set types or words equal up to a
permutation of the locks. Both premises stay: without
`Balanced` two copies of `+a` reach a stuck state and one copy does not
(`ProjectionExamples.balanced_needed`); without `WF` one unowned release is stuck at
the root and its projection to `∅` is not (`ProjectionExamples.wf_needed`).
`stuck_of_restrict` and the subtype bridge keep both premises; the module does not
try to drop them. The pins do not include the 38-state non-nested pair or the
P/Q/C pair of the report.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.

## Citations

The report, 9 November 2026: Theorem P (restriction is exact for retained
positions), Theorem C (support at most min(n, m)), the cutoff, and Theorem K (keep
min(c, m) copies of each word). The per-word cap |alph w| and the `Balanced`
premise are intake, Audit 1. All are deductions over our semantics,
not quotations.
-/

namespace Minerva.Process.Deadlock.Locks

open MinervaOrder.Spine

variable {L Θ Θ' : Type*}

section Projection

variable [DecidableEq L] [DecidableEq Θ]

/-- The locks that a word acquires. -/
def alph : List (Op L) → Finset L
  | [] => ∅
  | .acquire l :: w => insert l (alph w)
  | .release _ :: w => alph w

/-- The threads of `S` keep their words; the other threads get the empty word. -/
def restrict (P : Θ → List (Op L)) (S : Finset Θ) : Θ → List (Op L) :=
  fun i => if i ∈ S then P i else []

omit [DecidableEq Θ] in
theorem alph_append (u v : List (Op L)) : alph (u ++ v) = alph u ∪ alph v := by
  induction u with
  | nil => simp [alph]
  | cons op u ih => cases op <;> simp [alph, ih, Finset.insert_union]

omit [DecidableEq Θ] in
theorem foldl_record_subset :
    ∀ (H : Finset L) (u : List (Op L)), u.foldl record H ⊆ H ∪ alph u
  | H, [] => by simp
  | H, .acquire l :: u => by
    refine (foldl_record_subset (insert l H) u).trans fun x hx => ?_
    simp only [alph, Finset.mem_union, Finset.mem_insert] at hx ⊢
    tauto
  | H, .release l :: u => by
    refine (foldl_record_subset (H.erase l) u).trans fun x hx => ?_
    simp only [alph, Finset.mem_union, Finset.mem_erase] at hx ⊢
    tauto

omit [DecidableEq Θ] in
/-- A thread holds only locks that its executed prefix acquires. -/
theorem held_subset_alph (u : List (Op L)) : held u ⊆ alph u := by
  simpa [held] using foldl_record_subset ∅ u

theorem wf_restrict {P : Θ → List (Op L)} (wf : WF P) (S : Finset Θ) : WF (restrict P S) := by
  intro i u l v h
  by_cases hi : i ∈ S
  · exact wf i u l v (by simpa [restrict, hi] using h)
  · simp [restrict, hi] at h

theorem balanced_restrict {P : Θ → List (Op L)} (bal : Balanced P) (S : Finset Θ) :
    Balanced (restrict P S) := by
  intro i
  by_cases hi : i ∈ S
  · simpa [restrict, hi] using bal i
  · simp [restrict, hi, held]

/-! ## Holders from prefixes -/

omit [DecidableEq Θ] in
/-- A thread at the start of its word holds no lock. -/
theorem Tracks.not_holder_of_start {P : Θ → List (Op L)} {s : State L Θ} (hs : Tracks P s)
    {i : Θ} (h : s.program i = P i) (l : L) : s.holder l ≠ some i := by
  obtain ⟨u, hP, hH⟩ := hs i
  rw [h, eq_comm, List.append_left_eq_self] at hP
  subst hP
  intro hl
  simpa [held] using (hH l).mp hl

omit [DecidableEq Θ] in
/-- A thread with the empty word holds no lock. -/
theorem Tracks.not_holder_of_nil {P : Θ → List (Op L)} {s : State L Θ} (hs : Tracks P s)
    {i : Θ} (h : P i = []) (l : L) : s.holder l ≠ some i := by
  obtain ⟨u, hP, hH⟩ := hs i
  rw [h, eq_comm, List.append_eq_nil_iff] at hP
  obtain ⟨rfl, -⟩ := hP
  intro hl
  simpa [held] using (hH l).mp hl

omit [DecidableEq Θ] in
/-- Two systems agree on the holdings of a thread with the same word and the same
remaining word. -/
theorem Tracks.holder_iff {P Q : Θ → List (Op L)} {s t : State L Θ} (hs : Tracks P s)
    (ht : Tracks Q t) {i : Θ} (hPQ : P i = Q i) (hst : s.program i = t.program i) (l : L) :
    s.holder l = some i ↔ t.holder l = some i := by
  obtain ⟨u, hP, hH⟩ := hs i
  obtain ⟨v, hQ, hH'⟩ := ht i
  have huv : u = v := List.append_cancel_right (bs := t.program i) <| by
    rw [← hst, ← hP, hPQ, hQ, hst]
  subst huv
  exact (hH l).trans (hH' l).symm

/-! ## Moving one step between systems -/

theorem step_program_ne {s t : State L Θ} {k i : Θ} (h : system.step s k t) (hi : i ≠ k) :
    t.program i = s.program i := by
  rcases fire_eq_some_iff.mp h with ⟨l, rest, -, -, rfl⟩ | ⟨l, rest, -, -, rfl⟩ <;>
    exact Function.update_of_ne hi _ _

theorem step_program_ne_nil {s t : State L Θ} {k : Θ} (h : system.step s k t) :
    s.program k ≠ [] := by
  rcases fire_eq_some_iff.mp h with ⟨l, rest, hk, -, -⟩ | ⟨l, rest, hk, -, -⟩ <;> simp [hk]

/-- A step of `k` from `s` is a step of `k` from `t` when `k` has the same remaining
word, `t` gives `k` every lock that `s` gives it, and every lock free in `s` is free
in `t`. -/
theorem step_transfer {s s' t : State L Θ} {k : Θ} (h : system.step s k s')
    (hk : s.program k = t.program k)
    (hown : ∀ l, s.holder l = some k → t.holder l = some k)
    (hfree : ∀ l, s.holder l = none → t.holder l = none) :
    ∃ t', system.step t k t' ∧ ∀ i, t'.program i = if i = k then s'.program k else t.program i := by
  rcases fire_eq_some_iff.mp h with ⟨l, rest, hprog, hl, rfl⟩ | ⟨l, rest, hprog, hl, rfl⟩
  · refine ⟨_, fire_eq_some_iff.mpr (Or.inl ⟨l, rest, hk.symm.trans hprog, hfree l hl, rfl⟩),
      fun i => ?_⟩
    by_cases hi : i = k <;> simp [hi]
  · refine ⟨_, fire_eq_some_iff.mpr (Or.inr ⟨l, rest, hk.symm.trans hprog, hown l hl, rfl⟩),
      fun i => ?_⟩
    by_cases hi : i = k <;> simp [hi]

/-! ## Projection and lift -/

/-- Projection: delete the steps of the threads outside `S`. The projection reaches a
state with the same remaining words on `S`. -/
theorem reach_project {P : Θ → List (Op L)} (S : Finset Θ) {s : State L Θ}
    (hs : system.Reach (root P) s) :
    ∃ t, system.Reach (root (restrict P S)) t ∧ ∀ i ∈ S, t.program i = s.program i := by
  induction hs with
  | refl => exact ⟨_, Relation.ReflTransGen.refl, fun i hi => by simp [root, restrict, hi]⟩
  | @tail s s' hs hm ih =>
    obtain ⟨k, hk⟩ := hm
    obtain ⟨t, ht, hagree⟩ := ih
    have hTs := tracks_of_reach hs
    have hTt := tracks_of_reach ht
    have hres : ∀ i ∈ S, P i = restrict P S i := fun i hi => by simp [restrict, hi]
    by_cases hkS : k ∈ S
    · obtain ⟨t', ht', hprog⟩ := step_transfer hk (hagree k hkS).symm
        (fun l hl => (hTs.holder_iff hTt (hres k hkS) (hagree k hkS).symm l).mp hl)
        (fun l hl => by
          cases htl : t.holder l with
          | none => rfl
          | some j =>
            exfalso
            by_cases hjS : j ∈ S
            · have := (hTs.holder_iff hTt (hres j hjS) (hagree j hjS).symm l).mpr htl
              rw [hl] at this
              cases this
            · exact hTt.not_holder_of_nil (by simp [restrict, hjS]) l htl)
      refine ⟨t', ht.tail ht', fun i hi => ?_⟩
      rw [hprog i]
      split_ifs with hik
      · subst hik
        rfl
      · rw [step_program_ne hk hik, hagree i hi]
    · refine ⟨t, ht, fun i hi => ?_⟩
      have hik : i ≠ k := fun h => hkS (h ▸ hi)
      rw [step_program_ne hk hik, hagree i hi]

/-- Lift: run the projected schedule in `P`. The threads outside `S` stay at the root
and hold nothing. -/
theorem reach_lift {P : Θ → List (Op L)} (S : Finset Θ) {t : State L Θ}
    (ht : system.Reach (root (restrict P S)) t) :
    ∃ s, system.Reach (root P) s ∧ (∀ i ∈ S, s.program i = t.program i) ∧
      ∀ i ∉ S, s.program i = P i := by
  induction ht with
  | refl =>
    exact ⟨_, Relation.ReflTransGen.refl, fun i hi => by simp [root, restrict, hi],
      fun i _ => rfl⟩
  | @tail t t' ht hm ih =>
    obtain ⟨k, hk⟩ := hm
    obtain ⟨s, hs, hagree, hidle⟩ := ih
    have hTs := tracks_of_reach hs
    have hTt := tracks_of_reach ht
    have hres : ∀ i ∈ S, restrict P S i = P i := fun i hi => by simp [restrict, hi]
    have hkS : k ∈ S := by
      by_contra hkS
      obtain ⟨u, hu, -⟩ := hTt k
      have hnil : restrict P S k = [] := by simp [restrict, hkS]
      rw [hnil, eq_comm, List.append_eq_nil_iff] at hu
      exact step_program_ne_nil hk hu.2
    obtain ⟨s', hs', hprog⟩ := step_transfer hk (hagree k hkS).symm
      (fun l hl => (hTt.holder_iff hTs (hres k hkS) (hagree k hkS).symm l).mp hl)
      (fun l hl => by
        cases hsl : s.holder l with
        | none => rfl
        | some j =>
          exfalso
          by_cases hjS : j ∈ S
          · have := (hTt.holder_iff hTs (hres j hjS) (hagree j hjS).symm l).mpr hsl
            rw [hl] at this
            cases this
          · exact hTs.not_holder_of_start (hidle j hjS) l hsl)
    refine ⟨s', hs.tail hs', fun i hi => ?_, fun i hi => ?_⟩
    · rw [hprog i]
      split_ifs with hik
      · subst hik
        rfl
      · rw [step_program_ne hk hik, hagree i hi]
    · have hik : i ≠ k := fun h => hi (h ▸ hkS)
      rw [hprog i, if_neg hik, hidle i hi]

/-- Theorem P: a position tuple on `S` is reachable in the projection iff it is the `S`
part of a reachable state of `P`. -/
theorem reach_restrict_iff {P : Θ → List (Op L)} (S : Finset Θ) (p : Θ → List (Op L)) :
    (∃ t, system.Reach (root (restrict P S)) t ∧ ∀ i ∈ S, t.program i = p i) ↔
      ∃ s, system.Reach (root P) s ∧ ∀ i ∈ S, s.program i = p i := by
  constructor
  · rintro ⟨t, ht, hp⟩
    obtain ⟨s, hs, hagree, -⟩ := reach_lift S ht
    exact ⟨s, hs, fun i hi => (hagree i hi).trans (hp i hi)⟩
  · rintro ⟨s, hs, hp⟩
    obtain ⟨t, ht, hagree⟩ := reach_project S hs
    exact ⟨t, ht, fun i hi => (hagree i hi).trans (hp i hi)⟩

/-! ## Wait-for cycles across a projection -/

omit [DecidableEq Θ] in
theorem waitsFor_transfer {P Q : Θ → List (Op L)} {s t : State L Θ} (hs : Tracks P s)
    (ht : Tracks Q t) {x y : Θ} (hx : s.program x = t.program x) (hPQ : P y = Q y)
    (hy : s.program y = t.program y) (h : WaitsFor s x y) : WaitsFor t x y := by
  obtain ⟨l, rest, hprog, hl⟩ := h
  exact ⟨l, rest, hx.symm.trans hprog, (hs.holder_iff ht hPQ hy l).mp hl⟩

omit [DecidableEq L] [DecidableEq Θ] in
/-- A wait-for path from a thread of a forward-closed set stays in the set, and moves
along edges that transfer. -/
theorem transGen_transfer {s t : State L Θ} {C : Finset Θ}
    (hC : ∀ x ∈ C, ∀ y, WaitsFor s x y → y ∈ C)
    (hedge : ∀ x ∈ C, ∀ y ∈ C, WaitsFor s x y → WaitsFor t x y) {j k : Θ} (hj : j ∈ C)
    (h : Relation.TransGen (WaitsFor s) j k) : Relation.TransGen (WaitsFor t) j k ∧ k ∈ C := by
  induction h with
  | single h => exact ⟨.single (hedge _ hj _ (hC _ hj _ h) h), hC _ hj _ h⟩
  | tail _ hbc ih =>
    obtain ⟨ih, hb⟩ := ih
    exact ⟨ih.tail (hedge _ hb _ (hC _ hb _ hbc) hbc), hC _ hb _ hbc⟩

/-- A wait-for cycle whose forward closure lies in `C ⊆ S` is a wait-for cycle of a
reachable state of the projection to `S`. -/
theorem waitCycle_project {P : Θ → List (Op L)} {s : State L Θ} (hs : system.Reach (root P) s)
    {C S : Finset Θ} (hCS : C ⊆ S) (hC : ∀ x ∈ C, ∀ y, WaitsFor s x y → y ∈ C) {j : Θ}
    (hjC : j ∈ C) (hj : Relation.TransGen (WaitsFor s) j j) :
    ∃ t, system.Reach (root (restrict P S)) t ∧ WaitCycle t := by
  obtain ⟨t, ht, hagree⟩ := reach_project S hs
  obtain ⟨hc, -⟩ := transGen_transfer hC (fun x hx y hy h =>
    waitsFor_transfer (tracks_of_reach hs) (tracks_of_reach ht) (hagree x (hCS hx)).symm
      (by simp [restrict, hCS hy]) (hagree y (hCS hy)).symm h) hjC hj
  exact ⟨t, ht, j, hc⟩

/-- With finitely many threads, such a cycle gives a stuck state of the projection. -/
theorem stuck_restrict_of_cycle [Fintype Θ] {P : Θ → List (Op L)} {s : State L Θ}
    (hs : system.Reach (root P) s) {C S : Finset Θ} (hCS : C ⊆ S)
    (hC : ∀ x ∈ C, ∀ y, WaitsFor s x y → y ∈ C) {j : Θ} (hjC : j ∈ C)
    (hj : Relation.TransGen (WaitsFor s) j j) :
    system.closure (Stuck system Final) (root (restrict P S)) := by
  obtain ⟨t, ht, hc⟩ := waitCycle_project hs hCS hC hjC hj
  obtain ⟨z, hz, hstuck⟩ := hc.closure_stuck
  exact ⟨z, ht.trans hz, hstuck⟩

/-- A stuck state of a projection gives a stuck state of `P`. -/
theorem stuck_of_restrict [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P) (bal : Balanced P)
    (S : Finset Θ) (h : system.closure (Stuck system Final) (root (restrict P S))) :
    system.closure (Stuck system Final) (root P) := by
  obtain ⟨t, ht, hstuck⟩ := h
  obtain ⟨j, hj⟩ := stuck_waitCycle (wf_restrict wf S) (balanced_restrict bal S) ht hstuck
  obtain ⟨s, hs, hagree, -⟩ := reach_lift S ht
  have hTs := tracks_of_reach hs
  have hTt := tracks_of_reach ht
  have hmem : ∀ x y, WaitsFor t x y → x ∈ S ∧ y ∈ S := by
    rintro x y ⟨l, rest, hx, hl⟩
    constructor
    · by_contra hxS
      obtain ⟨u, hu, -⟩ := hTt x
      rw [hx] at hu
      simp [restrict, hxS] at hu
    · by_contra hyS
      exact hTt.not_holder_of_nil (by simp [restrict, hyS]) l hl
  obtain ⟨b, hjb, -⟩ := Relation.TransGen.head'_iff.mp hj
  obtain ⟨hc, -⟩ := transGen_transfer (C := S) (fun x _ y h => (hmem x y h).2)
    (fun x hx y hy h => waitsFor_transfer hTt hTs (hagree x hx).symm
      (by simp [restrict, hy]) (hagree y hy).symm h) (hmem _ _ hjb).1 hj
  obtain ⟨z, hz, hstuck⟩ := (show WaitCycle s from ⟨j, hc⟩).closure_stuck
  exact ⟨z, hs.trans hz, hstuck⟩

/-! ## The support of a cycle -/

omit [DecidableEq L] [DecidableEq Θ] in
/-- Every thread forward of a thread on a cycle is waited for, so it holds a lock. -/
theorem orbit_holds {s : State L Θ} {j : Θ} (hj : Relation.TransGen (WaitsFor s) j j) {x : Θ}
    (hx : Relation.ReflTransGen (WaitsFor s) j x) : ∃ l, s.holder l = some x := by
  rcases Relation.ReflTransGen.cases_tail hx with rfl | ⟨b, -, l, rest, -, hl⟩
  · obtain ⟨b, -, l, rest, -, hl⟩ := Relation.TransGen.tail'_iff.mp hj
    exact ⟨l, hl⟩
  · exact ⟨l, hl⟩

omit [DecidableEq L] [DecidableEq Θ] in
/-- The forward wait-for closure of a thread on a cycle: closed, and each thread in it
holds a lock. -/
theorem exists_cycle_support [Fintype Θ] {s : State L Θ} {j : Θ}
    (hj : Relation.TransGen (WaitsFor s) j j) :
    ∃ C : Finset Θ, j ∈ C ∧ (∀ x ∈ C, ∀ y, WaitsFor s x y → y ∈ C) ∧
      ∀ x ∈ C, ∃ l, s.holder l = some x := by
  classical
  refine ⟨Finset.univ.filter (Relation.ReflTransGen (WaitsFor s) j ·),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩, fun x hx y hxy => ?_, fun x hx => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.tail hxy
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact orbit_holds hj hx

omit [DecidableEq L] [DecidableEq Θ] in
/-- Holders are exclusive: a set of holders has at most as many threads as locks. -/
theorem card_le_of_holds [Fintype L] {s : State L Θ} {C : Finset Θ}
    (h : ∀ x ∈ C, ∃ l, s.holder l = some x) : C.card ≤ Fintype.card L := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  haveI : Nonempty L := ⟨(h x₀ hx₀).choose⟩
  choose! g hg using h
  rw [← Finset.card_univ]
  exact Finset.card_le_card_of_injOn g (fun x _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    fun x hx y hy hxy =>
      Option.some.inj ((hg x hx).symm.trans ((congrArg s.holder hxy).trans (hg y hy)))

omit [DecidableEq Θ] in
/-- Holders of one word `w` hold pairwise distinct locks of `alph w`. -/
theorem card_le_alph {P : Θ → List (Op L)} {s : State L Θ} (hs : Tracks P s) {C : Finset Θ}
    (h : ∀ x ∈ C, ∃ l, s.holder l = some x) (w : List (Op L)) (hw : ∀ x ∈ C, P x = w) :
    C.card ≤ (alph w).card := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  haveI : Nonempty L := ⟨(h x₀ hx₀).choose⟩
  choose! g hg using h
  refine Finset.card_le_card_of_injOn g (fun x hx => Finset.mem_coe.mpr ?_)
    fun x hx y hy hxy =>
      Option.some.inj ((hg x hx).symm.trans ((congrArg s.holder hxy).trans (hg y hy)))
  obtain ⟨u, hP, hH⟩ := hs x
  rw [← hw x hx, hP, alph_append]
  exact Finset.mem_union_left _ (held_subset_alph u ((hH (g x)).mp (hg x hx)))

/-! ## The cutoff -/

/-- The cutoff: a `WF` and `Balanced` program reaches a stuck state iff its projection
to some set of at most min (card Θ) (card L) threads does. -/
theorem stuck_reachable_iff_exists_projection [Fintype Θ] [Fintype L] {P : Θ → List (Op L)}
    (wf : WF P) (bal : Balanced P) :
    system.closure (Stuck system Final) (root P) ↔
      ∃ S : Finset Θ, S.card ≤ min (Fintype.card Θ) (Fintype.card L) ∧
        system.closure (Stuck system Final) (root (restrict P S)) := by
  constructor
  · rintro ⟨s, hs, hstuck⟩
    obtain ⟨j, hj⟩ := stuck_waitCycle wf bal hs hstuck
    obtain ⟨C, hjC, hC, hhold⟩ := exists_cycle_support hj
    exact ⟨C, le_min (Finset.card_le_univ C) (card_le_of_holds hhold),
      stuck_restrict_of_cycle hs subset_rfl hC hjC hj⟩
  · rintro ⟨S, -, h⟩
    exact stuck_of_restrict wf bal S h

/-! ## Renaming threads -/

/-- Move a state along a bijection of thread names. -/
def State.rename (σ : Θ ≃ Θ') (s : State L Θ) : State L Θ' :=
  ⟨s.program ∘ σ.symm, fun l => (s.holder l).map σ⟩

theorem step_rename [DecidableEq Θ'] (σ : Θ ≃ Θ') {s t : State L Θ} {k : Θ}
    (h : system.step s k t) : system.step (s.rename σ) (σ k) (t.rename σ) := by
  have hhold : ∀ (l : L) (v : Option Θ), (fun m => (Function.update s.holder l v m).map σ) =
      Function.update (fun m => (s.holder m).map σ) l (v.map σ) := by
    intro l v
    funext m
    by_cases hm : m = l
    · subst hm
      simp
    · simp [Function.update_of_ne hm]
  rcases fire_eq_some_iff.mp h with ⟨l, rest, hk, hl, rfl⟩ | ⟨l, rest, hk, hl, rfl⟩
  · refine fire_eq_some_iff.mpr (Or.inl ⟨l, rest, by simp [State.rename, hk],
      by simp [State.rename, hl], ?_⟩)
    simp only [State.rename, Function.update_comp_equiv, Equiv.symm_symm, hhold, Option.map_some]
  · refine fire_eq_some_iff.mpr (Or.inr ⟨l, rest, by simp [State.rename, hk],
      by simp [State.rename, hl], ?_⟩)
    simp only [State.rename, Function.update_comp_equiv, Equiv.symm_symm, hhold, Option.map_none]

omit [DecidableEq L] [DecidableEq Θ] in
theorem waitsFor_rename (σ : Θ ≃ Θ') {s : State L Θ} {x y : Θ} :
    WaitsFor (s.rename σ) (σ x) (σ y) ↔ WaitsFor s x y := by
  simp [WaitsFor, State.rename, Option.map_eq_some_iff]

/-- Renaming maps reachable states of `P` to reachable states of `P ∘ σ.symm`. -/
theorem reach_rename [DecidableEq Θ'] (σ : Θ ≃ Θ') {P : Θ → List (Op L)} {s : State L Θ}
    (h : system.Reach (root P) s) : system.Reach (root (P ∘ σ.symm)) (s.rename σ) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih =>
    obtain ⟨k, hk⟩ := hm
    exact ih.tail (step_rename σ hk)

/-! ## The copy theorem -/

/-- A wait-for cycle through a thread of `C`, the forward closure inside `C`, and each
thread of `C` a holder. -/
def CycleIn (s : State L Θ) (C : Finset Θ) : Prop :=
  ∃ j ∈ C, Relation.TransGen (WaitsFor s) j j ∧ (∀ x ∈ C, ∀ y, WaitsFor s x y → y ∈ C) ∧
    ∀ x ∈ C, ∃ l, s.holder l = some x

omit [DecidableEq L] [DecidableEq Θ] in
theorem CycleIn.rename [DecidableEq Θ'] (σ : Θ ≃ Θ') {s : State L Θ} {C : Finset Θ}
    (h : CycleIn s C) : CycleIn (s.rename σ) (C.image σ) := by
  obtain ⟨j, hjC, hj, hC, hhold⟩ := h
  refine ⟨σ j, Finset.mem_image_of_mem σ hjC,
    hj.lift σ fun a b hab => (waitsFor_rename σ).mpr hab, fun x' hx' y' hxy => ?_,
    fun x' hx' => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    have hxy' : WaitsFor (s.rename σ) (σ x) (σ (σ.symm y')) := by
      rwa [σ.apply_symm_apply]
    exact Finset.mem_image.mpr ⟨_, hC x hx _ ((waitsFor_rename σ).mp hxy'), by simp⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨l, hl⟩ := hhold x hx
    exact ⟨l, by simp [State.rename, hl]⟩

omit [DecidableEq L] in
theorem comp_swap_eq {P : Θ → List (Op L)} {i j : Θ} (h : P i = P j) :
    P ∘ (Equiv.swap i j).symm = P := by
  funext x
  simp only [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

/-- If a thread `i` of `C` lies outside `S`, and `S` has at least `(alph (P i)).card`
threads with the word `P i`, then one of them lies outside `C`. -/
theorem exists_copy_partner {P : Θ → List (Op L)} {s : State L Θ} (hs : Tracks P s)
    {C S : Finset Θ} (hhold : ∀ x ∈ C, ∃ l, s.holder l = some x) {i : Θ} (hiC : i ∈ C)
    (hiS : i ∉ S) (hcop : (alph (P i)).card ≤ (S.filter (P · = P i)).card) :
    ∃ j ∈ S, j ∉ C ∧ P j = P i := by
  by_contra hno
  push Not at hno
  have hsub : S.filter (P · = P i) ⊂ C.filter (P · = P i) := by
    refine (Finset.ssubset_iff_of_subset fun j hj => ?_).mpr ⟨i, ?_, ?_⟩
    · rw [Finset.mem_filter] at hj ⊢
      refine ⟨?_, hj.2⟩
      by_contra hjC
      exact hno j hj.1 hjC hj.2
    · simp [hiC]
    · simp [hiS]
  have hA : (C.filter (P · = P i)).card ≤ (alph (P i)).card :=
    card_le_alph hs (fun x hx => hhold x (Finset.mem_filter.mp hx).1) (P i)
      fun x hx => (Finset.mem_filter.mp hx).2
  have := Finset.card_lt_card hsub
  omega

/-- Swap the outside threads of a cycle support into `S`, one at a time. -/
theorem exists_cycleIn_subset {P : Θ → List (Op L)} {S : Finset Θ}
    (hS : ∀ i ∉ S, (alph (P i)).card ≤ (S.filter (P · = P i)).card) :
    ∀ (n : ℕ) (s : State L Θ) (C : Finset Θ), (C \ S).card = n → system.Reach (root P) s →
      CycleIn s C → ∃ s' C', system.Reach (root P) s' ∧ CycleIn s' C' ∧ C' ⊆ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s C hn hs hcyc
    by_cases hsub : C ⊆ S
    · exact ⟨s, C, hs, hcyc, hsub⟩
    obtain ⟨i, hiC, hiS⟩ := Finset.not_subset.mp hsub
    have hhold : ∀ x ∈ C, ∃ l, s.holder l = some x := by
      obtain ⟨-, -, -, -, hhold⟩ := hcyc
      exact hhold
    obtain ⟨j, hjS, hjC, hji⟩ :=
      exists_copy_partner (tracks_of_reach hs) hhold hiC hiS (hS i hiS)
    have hs' : system.Reach (root P) (s.rename (Equiv.swap i j)) := by
      have := reach_rename (Equiv.swap i j) hs
      rwa [comp_swap_eq hji.symm] at this
    have hle : C.image (Equiv.swap i j) \ S ⊆ (C \ S).erase i := by
      intro y hy
      obtain ⟨hyimg, hyS⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyimg
      have hxi : x ≠ i := by
        rintro rfl
        rw [Equiv.swap_apply_left] at hyS
        exact hyS hjS
      have hxj : x ≠ j := by
        rintro rfl
        exact hjC hx
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj] at hyS ⊢
      exact Finset.mem_erase.mpr ⟨hxi, Finset.mem_sdiff.mpr ⟨hx, hyS⟩⟩
    have hlt : (C.image (Equiv.swap i j) \ S).card < n := by
      rw [← hn]
      exact lt_of_le_of_lt (Finset.card_le_card hle)
        (Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hiC, hiS⟩))
    exact ih _ hlt _ _ rfl hs' (hcyc.rename _)

/-- The copy theorem: if each thread outside `S` has at least `(alph (P i)).card`
copies of its word in `S`, then `P` reaches a stuck state iff `restrict P S` does. -/
theorem stuck_reachable_iff_restrict_of_copies [Fintype Θ] {P : Θ → List (Op L)}
    (wf : WF P) (bal : Balanced P) (S : Finset Θ)
    (hS : ∀ i ∉ S, (alph (P i)).card ≤ (S.filter (P · = P i)).card) :
    system.closure (Stuck system Final) (root P) ↔
      system.closure (Stuck system Final) (root (restrict P S)) := by
  refine ⟨fun h => ?_, stuck_of_restrict wf bal S⟩
  obtain ⟨s, hs, hstuck⟩ := h
  obtain ⟨j, hj⟩ := stuck_waitCycle wf bal hs hstuck
  obtain ⟨C, hjC, hC, hhold⟩ := exists_cycle_support hj
  obtain ⟨s', C', hs', ⟨j', hj'C, hj', hC', -⟩, hsub⟩ :=
    exists_cycleIn_subset hS _ s C rfl hs ⟨j, hjC, hj, hC, hhold⟩
  exact stuck_restrict_of_cycle hs' hsub hC' hj'C hj'

/-- The packet form: `S` keeps at least min (c, card L) of the c threads of each word. -/
theorem stuck_reachable_iff_restrict_of_min_copies [Fintype Θ] [Fintype L]
    {P : Θ → List (Op L)} (wf : WF P) (bal : Balanced P) (S : Finset Θ)
    (hS : ∀ i, min (Finset.univ.filter (P · = P i)).card (Fintype.card L) ≤
      (S.filter (P · = P i)).card) :
    system.closure (Stuck system Final) (root P) ↔
      system.closure (Stuck system Final) (root (restrict P S)) := by
  refine stuck_reachable_iff_restrict_of_copies wf bal S fun i hi => ?_
  have hlt : (S.filter (P · = P i)).card < (Finset.univ.filter (P · = P i)).card :=
    Finset.card_lt_card <| (Finset.ssubset_iff_of_subset
      (Finset.filter_subset_filter _ (Finset.subset_univ S))).mpr ⟨i, by simp, by simp [hi]⟩
  rcases min_le_iff.mp (hS i) with h | h
  · omega
  · exact (Finset.card_le_univ _).trans h

/-! ## The used-locks cutoff -/

omit [DecidableEq Θ] in
/-- Holders hold locks of their words: a set of holders has at most as many threads as
the words acquire locks. -/
theorem card_le_used [Fintype Θ] {P : Θ → List (Op L)} {s : State L Θ} (hs : Tracks P s)
    {C : Finset Θ} (h : ∀ x ∈ C, ∃ l, s.holder l = some x) :
    C.card ≤ (Finset.univ.biUnion fun i => alph (P i)).card := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  haveI : Nonempty L := ⟨(h x₀ hx₀).choose⟩
  choose! g hg using h
  refine Finset.card_le_card_of_injOn g (fun x hx => Finset.mem_coe.mpr ?_)
    fun x hx y hy hxy =>
      Option.some.inj ((hg x hx).symm.trans ((congrArg s.holder hxy).trans (hg y hy)))
  obtain ⟨u, hP, hH⟩ := hs x
  refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, ?_⟩
  rw [hP, alph_append]
  exact Finset.mem_union_left _ (held_subset_alph u ((hH (g x)).mp (hg x hx)))

/-- The cutoff by used locks: no finite lock type is needed. -/
theorem stuck_reachable_iff_exists_projection_used [Fintype Θ] {P : Θ → List (Op L)}
    (wf : WF P) (bal : Balanced P) :
    system.closure (Stuck system Final) (root P) ↔
      ∃ S : Finset Θ, S.card ≤ (Finset.univ.biUnion fun i => alph (P i)).card ∧
        system.closure (Stuck system Final) (root (restrict P S)) := by
  constructor
  · rintro ⟨s, hs, hstuck⟩
    obtain ⟨j, hj⟩ := stuck_waitCycle wf bal hs hstuck
    obtain ⟨C, hjC, hC, hhold⟩ := exists_cycle_support hj
    exact ⟨C, card_le_used (tracks_of_reach hs) hhold,
      stuck_restrict_of_cycle hs subset_rfl hC hjC hj⟩
  · rintro ⟨S, -, h⟩
    exact stuck_of_restrict wf bal S h

/-! ## The renumbered form -/

/-- Pad a state of the threads of `S` with empty idle threads. -/
def State.pad (S : Finset Θ) (t : State L S) : State L Θ :=
  ⟨fun i => if h : i ∈ S then t.program ⟨i, h⟩ else [], fun l => (t.holder l).map Subtype.val⟩

/-- Forget the threads outside `S`, and the locks that they hold. -/
def State.unpad (S : Finset Θ) (s : State L Θ) : State L S :=
  ⟨fun j => s.program j.1, fun l => (s.holder l).bind fun i => if h : i ∈ S then some ⟨i, h⟩ else none⟩

theorem step_pad (S : Finset Θ) {t t' : State L S} {k : S} (h : system.step t k t') :
    system.step (t.pad S) k.1 (t'.pad S) := by
  obtain ⟨k, hk⟩ := k
  have hprog : ∀ rest, (fun i => if h : i ∈ S then Function.update t.program ⟨k, hk⟩ rest ⟨i, h⟩
      else []) = Function.update (t.pad S).program k rest := by
    intro rest
    funext i
    by_cases hi : i ∈ S
    · by_cases hik : i = k
      · subst hik
        simp [hi]
      · simp [State.pad, hi, hik]
    · have hik : i ≠ k := fun h => hi (h ▸ hk)
      simp [State.pad, hi, hik]
  have hhold : ∀ (l : L) (v : Option S), (fun m => (Function.update t.holder l v m).map Subtype.val) =
      Function.update (t.pad S).holder l (v.map Subtype.val) := by
    intro l v
    funext m
    by_cases hm : m = l
    · subst hm
      simp
    · simp [State.pad, Function.update_of_ne hm]
  rcases fire_eq_some_iff.mp h with ⟨l, rest, hk', hl, rfl⟩ | ⟨l, rest, hk', hl, rfl⟩
  · refine fire_eq_some_iff.mpr (Or.inl ⟨l, rest, by simp [State.pad, hk, hk'],
      by simp [State.pad, hl], ?_⟩)
    simp only [State.pad, hprog, hhold, Option.map_some]
  · refine fire_eq_some_iff.mpr (Or.inr ⟨l, rest, by simp [State.pad, hk, hk'],
      by simp [State.pad, hl], ?_⟩)
    simp only [State.pad, hprog, hhold, Option.map_none]

theorem step_unpad (S : Finset Θ) {s s' : State L Θ} {k : Θ} (hk : k ∈ S)
    (h : system.step s k s') : system.step (s.unpad S) ⟨k, hk⟩ (s'.unpad S) := by
  have hprog : ∀ rest, (fun j : S => Function.update s.program k rest j.1) =
      Function.update (s.unpad S).program ⟨k, hk⟩ rest := by
    intro rest
    funext j
    obtain ⟨j, hj⟩ := j
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [State.unpad, hjk]
  have hhold : ∀ (l : L) (v : Option Θ) (v' : Option S),
      (v.bind fun i => if h : i ∈ S then some ⟨i, h⟩ else none) = v' →
      (fun m => (Function.update s.holder l v m).bind
        fun i => if h : i ∈ S then some ⟨i, h⟩ else none) =
      Function.update (s.unpad S).holder l v' := by
    intro l v v' hv
    funext m
    by_cases hm : m = l
    · subst hm
      simpa using hv
    · simp [State.unpad, Function.update_of_ne hm]
  rcases fire_eq_some_iff.mp h with ⟨l, rest, hk', hl, rfl⟩ | ⟨l, rest, hk', hl, rfl⟩
  · refine fire_eq_some_iff.mpr (Or.inl ⟨l, rest, by simp [State.unpad, hk'],
      by simp [State.unpad, hl], ?_⟩)
    simp only [State.unpad, hprog, hhold l (some k) (some ⟨k, hk⟩) (by simp [hk])]
  · refine fire_eq_some_iff.mpr (Or.inr ⟨l, rest, by simp [State.unpad, hk'],
      by simp [State.unpad, hl, hk], ?_⟩)
    simp only [State.unpad, hprog, hhold l none none rfl]

theorem reach_pad {P : Θ → List (Op L)} (S : Finset Θ) {t : State L S}
    (h : system.Reach (root fun j : S => P j) t) :
    system.Reach (root (restrict P S)) (t.pad S) := by
  induction h with
  | refl =>
    have : (root fun j : S => P j).pad S = root (restrict P S) := by
      simp only [State.pad, root, Option.map_none, dite_eq_ite]
      rfl
    rw [this]
    exact Relation.ReflTransGen.refl
  | tail _ hm ih =>
    obtain ⟨k, hk⟩ := hm
    exact ih.tail (step_pad S hk)

/-- In a reachable state of a projection, only threads of `S` move, wait, or hold. -/
theorem mem_of_reach_restrict {P : Θ → List (Op L)} {S : Finset Θ} {s : State L Θ}
    (hs : system.Reach (root (restrict P S)) s) {i : Θ} (hi : s.program i ≠ []) : i ∈ S := by
  by_contra hiS
  obtain ⟨u, hu, -⟩ := tracks_of_reach hs i
  have hnil : restrict P S i = [] := by simp [restrict, hiS]
  rw [hnil, eq_comm, List.append_eq_nil_iff] at hu
  exact hi hu.2

theorem reach_unpad {P : Θ → List (Op L)} (S : Finset Θ) {s : State L Θ}
    (h : system.Reach (root (restrict P S)) s) :
    system.Reach (root fun j : S => P j) (s.unpad S) := by
  induction h with
  | refl =>
    have : (root (restrict P S)).unpad S = root fun j : S => P j := by
      simp only [State.unpad, root, restrict, Option.bind_none]
      congr
      funext j
      simp [j.2]
    rw [this]
    exact Relation.ReflTransGen.refl
  | @tail s s' hs hm ih =>
    obtain ⟨k, hk⟩ := hm
    exact ih.tail (step_unpad S (mem_of_reach_restrict hs (step_program_ne_nil hk)) hk)

/-- The bridge to the renumbered form: the program of the threads of `S` alone reaches
a stuck state iff its padded form `restrict P S` does. -/
theorem stuck_reachable_restrict_iff_subtype [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (bal : Balanced P) (S : Finset Θ) :
    system.closure (Stuck system Final) (root fun j : S => P j) ↔
      system.closure (Stuck system Final) (root (restrict P S)) := by
  have wfS : WF fun j : S => P j := fun j u l v h => wf j.1 u l v h
  have balS : Balanced fun j : S => P j := fun j => bal j.1
  constructor
  · rintro ⟨t, ht, hstuck⟩
    obtain ⟨j, hj⟩ := stuck_waitCycle wfS balS ht hstuck
    have hc : WaitCycle (t.pad S) := ⟨j.1, hj.lift Subtype.val fun x y ⟨l, rest, hx, hl⟩ =>
      ⟨l, rest, by simp [State.pad, hx], by simp [State.pad, hl]⟩⟩
    obtain ⟨z, hz, hstuck⟩ := hc.closure_stuck
    exact ⟨z, (reach_pad S ht).trans hz, hstuck⟩
  · rintro ⟨s, hs, hstuck⟩
    obtain ⟨j, hj⟩ := stuck_waitCycle (wf_restrict wf S) (balanced_restrict bal S) hs hstuck
    have hTs := tracks_of_reach hs
    have hedge : ∀ {x y}, WaitsFor s x y → ∀ hx : x ∈ S, ∃ hy : y ∈ S,
        WaitsFor (s.unpad S) ⟨x, hx⟩ ⟨y, hy⟩ := by
      rintro x y ⟨l, rest, hprog, hl⟩ hx
      have hy : y ∈ S := by
        by_contra hyS
        exact hTs.not_holder_of_nil (by simp [restrict, hyS]) l hl
      exact ⟨hy, l, rest, hprog, by simp [State.unpad, hl, hy]⟩
    have key : ∀ {b}, Relation.TransGen (WaitsFor s) j b → ∀ hj : j ∈ S, ∃ hb : b ∈ S,
        Relation.TransGen (WaitsFor (s.unpad S)) ⟨j, hj⟩ ⟨b, hb⟩ := by
      intro b h hjS
      induction h with
      | single h =>
        obtain ⟨hb, hw⟩ := hedge h hjS
        exact ⟨hb, .single hw⟩
      | tail _ hbc ih =>
        obtain ⟨hb, ih⟩ := ih
        obtain ⟨hc, hw⟩ := hedge hbc hb
        exact ⟨hc, ih.tail hw⟩
    obtain ⟨b, ⟨l, rest, hprog, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hj
    have hjS : j ∈ S := mem_of_reach_restrict hs (by simp [hprog])
    obtain ⟨_, hc⟩ := key hj hjS
    obtain ⟨z, hz, hstuck⟩ := (show WaitCycle (s.unpad S) from ⟨_, hc⟩).closure_stuck
    exact ⟨z, (reach_unpad S hs).trans hz, hstuck⟩

end Projection

end Minerva.Process.Deadlock.Locks

/-- info: 'Minerva.Process.Deadlock.Locks.held_subset_alph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.held_subset_alph

/-- info: 'Minerva.Process.Deadlock.Locks.wf_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.wf_restrict

/-- info: 'Minerva.Process.Deadlock.Locks.balanced_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.balanced_restrict

/-- info: 'Minerva.Process.Deadlock.Locks.Tracks.holder_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.Tracks.holder_iff

/-- info: 'Minerva.Process.Deadlock.Locks.step_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.step_transfer

/-- info: 'Minerva.Process.Deadlock.Locks.reach_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.reach_project

/-- info: 'Minerva.Process.Deadlock.Locks.reach_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.reach_lift

/-- info: 'Minerva.Process.Deadlock.Locks.reach_restrict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.reach_restrict_iff

/-- info: 'Minerva.Process.Deadlock.Locks.waitCycle_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.waitCycle_project

/-- info: 'Minerva.Process.Deadlock.Locks.stuck_of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.stuck_of_restrict

/-- info: 'Minerva.Process.Deadlock.Locks.exists_cycle_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.exists_cycle_support

/-- info: 'Minerva.Process.Deadlock.Locks.card_le_of_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.card_le_of_holds

/-- info: 'Minerva.Process.Deadlock.Locks.card_le_alph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.card_le_alph

/-- info: 'Minerva.Process.Deadlock.Locks.stuck_reachable_iff_exists_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.stuck_reachable_iff_exists_projection

/-- info: 'Minerva.Process.Deadlock.Locks.reach_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.reach_rename

/-- info: 'Minerva.Process.Deadlock.Locks.exists_cycleIn_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.exists_cycleIn_subset

/-- info: 'Minerva.Process.Deadlock.Locks.stuck_reachable_iff_restrict_of_copies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.stuck_reachable_iff_restrict_of_copies

/-- info: 'Minerva.Process.Deadlock.Locks.stuck_reachable_iff_restrict_of_min_copies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.stuck_reachable_iff_restrict_of_min_copies

/-- info: 'Minerva.Process.Deadlock.Locks.card_le_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.card_le_used

/-- info: 'Minerva.Process.Deadlock.Locks.stuck_reachable_iff_exists_projection_used' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.stuck_reachable_iff_exists_projection_used

/-- info: 'Minerva.Process.Deadlock.Locks.step_pad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.step_pad

/-- info: 'Minerva.Process.Deadlock.Locks.step_unpad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.step_unpad

/-- info: 'Minerva.Process.Deadlock.Locks.reach_pad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.reach_pad

/-- info: 'Minerva.Process.Deadlock.Locks.reach_unpad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.reach_unpad

/-- info: 'Minerva.Process.Deadlock.Locks.stuck_reachable_restrict_iff_subtype' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.stuck_reachable_restrict_iff_subtype

/-- info: 'Minerva.Process.Deadlock.Locks.alph_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.alph_append

/-- info: 'Minerva.Process.Deadlock.Locks.foldl_record_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.foldl_record_subset

/-- info: 'Minerva.Process.Deadlock.Locks.Tracks.not_holder_of_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.Tracks.not_holder_of_start

/-- info: 'Minerva.Process.Deadlock.Locks.Tracks.not_holder_of_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.Tracks.not_holder_of_nil

/-- info: 'Minerva.Process.Deadlock.Locks.step_program_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.step_program_ne

/-- info: 'Minerva.Process.Deadlock.Locks.step_program_ne_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.step_program_ne_nil

/-- info: 'Minerva.Process.Deadlock.Locks.waitsFor_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.waitsFor_transfer

/-- info: 'Minerva.Process.Deadlock.Locks.transGen_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.transGen_transfer

/-- info: 'Minerva.Process.Deadlock.Locks.stuck_restrict_of_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.stuck_restrict_of_cycle

/-- info: 'Minerva.Process.Deadlock.Locks.orbit_holds' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.orbit_holds

/-- info: 'Minerva.Process.Deadlock.Locks.step_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.step_rename

/-- info: 'Minerva.Process.Deadlock.Locks.waitsFor_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.waitsFor_rename

/-- info: 'Minerva.Process.Deadlock.Locks.CycleIn.rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.CycleIn.rename

/-- info: 'Minerva.Process.Deadlock.Locks.comp_swap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.comp_swap_eq

/-- info: 'Minerva.Process.Deadlock.Locks.exists_copy_partner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.exists_copy_partner

/-- info: 'Minerva.Process.Deadlock.Locks.mem_of_reach_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.mem_of_reach_restrict

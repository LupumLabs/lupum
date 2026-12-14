import Minerva.Process.Deadlock.History
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Potential cycles: the local pattern of nested deadlocks

THEOREM PATTERN. A `Nested`, `NoReacquire` and `Balanced` program over finitely many
threads has a reachable stuck state exactly when it has a potential cycle
(`stuck_reachable_iff_potentialCycle`).

## Setting

The step rule of `Locks`, the histories of `HistoryWords`, and Theorem AH of `History`.
A potential cycle (`Cycle P`) is r + 2 distinct threads in cyclic order, each at a local
waiting endpoint: its prefix is followed by an acquire of `req k`. The held sets of
the prefixes are pairwise disjoint, and `req k` is held at the endpoint of the next
thread. It is a local object: no schedule is given.

## What the module owns

* `Cycle`, `PotentialCycle`, `Cycle.tuple` (the endpoint tuple; other threads at their
  start). A cycle whose tuple is reachable gives a reachable wait-for cycle
  (`waitCycle_of_reaches`). A reachable wait-for cycle gives a cycle whose prefixes
  are the executed prefixes (`cycle_of_waitCycle`); the proof follows the waited-for
  holder by its minimal period.
* Continuation (`waitCycle_of_continuation`): threads of a family `T` start at a
  reachable state, each with a segment before an acquire of a lock that a thread of
  `T` holds over its whole segment. Any maximal run of the segments ends in a wait-for
  cycle. The proof is strong induction on `rank`.
* THEOREM DESCENT (`descent`): disjoint held sets and a cyclic history union give a
  reachable wait-for cycle, at executed prefixes below the given ones. The measure is
  the total prefix length ∑ i, (u i).length; each round truncates strictly. For each
  owner of a lock on a history cycle, select the cycle lock with the shortest suffix
  after its last acquire, and truncate the owner just after that acquire. If the
  truncated union is cyclic, recurse. Otherwise AH reaches the truncated tuple, and
  the continuation lemma gives the cycle. `descent_cycle`: a potential cycle with an
  unreachable tuple gives a different, earlier potential cycle with a reachable tuple.
* PATTERN and `deadlockFree_iff_no_potentialCycle`. Forward: `stuck_waitCycle` and
  `cycle_of_waitCycle`. Backward: AH if the tuple is reachable, DESCENT if not.
* The checker by enumeration is in `PatternCheck`.

## Non-claims

DESCENT here does not take a shortest history cycle with distinct owners (`R:123-125`).
It selects one lock for each owner, the cycle lock acquired last; the selected owners
form a closed family, not one cycle. The conclusion is that of the report. `Balanced`
is needed forward: `+A` beside `+A` is stuck with no potential cycle
(`PatternExamples.leak_excluded`). Off `Nested` the equivalence fails: the 38-state pair
of `PatternExamples` has a potential cycle and no
deadlock. The colour-coding algorithm in n + d, the separating family (`R:149-171`) and
the matching algorithm in m (`R:189-197`) stay paper. A potential cycle certifies some
deadlock; it is not a schedule to its listed endpoints. `descent` assumes `Nested` and
`NoReacquire` on all of `P`; the proof uses them only up to the prefixes. These are
model theorems over the script semantics of `Locks`; they make no claim about a Rust source program.

## Placement

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it. `PatternCheck` consumes it.

## Citations

The report, Theorem DESCENT (`R:121-135`) and Theorem PATTERN (`R:139-147`), and
the intake, Audit 2 and Audit 3 (O63). The statements are deductions over our
semantics, not quotations.
-/

namespace Minerva.Process.Deadlock.Pattern

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Reduction
open Minerva.Process.Deadlock.History

variable {L Θ : Type*}

section Main

variable [DecidableEq L] [DecidableEq Θ]

/-! ## Potential cycles -/

/-- A potential cycle: `len + 2` distinct threads in cyclic order, each at an acquire of
`req k` after its prefix `pre k`, with pairwise disjoint held sets, and `req k` held at
the endpoint of the next thread. -/
structure Cycle (P : Θ → List (Op L)) where
  len : ℕ
  thread : Fin (len + 2) → Θ
  pre : Fin (len + 2) → List (Op L)
  req : Fin (len + 2) → L
  inj : Function.Injective thread
  wait : ∀ k, ∃ z, P (thread k) = pre k ++ .acquire (req k) :: z
  disjoint : ∀ k k', k ≠ k' → Disjoint (held (pre k)) (held (pre k'))
  next : ∀ k, req k ∈ held (pre (k + 1))

/-- The program has a potential cycle. -/
def PotentialCycle (P : Θ → List (Op L)) : Prop :=
  Nonempty (Cycle P)

namespace Cycle

variable {P : Θ → List (Op L)} (c : Cycle P)

/-- The endpoint tuple: each cycle thread at its prefix, every other thread at its
start. -/
noncomputable def tuple : Θ → List (Op L) :=
  Function.extend c.thread c.pre fun _ => []

omit [DecidableEq Θ] in
theorem tuple_thread (k : Fin (c.len + 2)) : c.tuple (c.thread k) = c.pre k :=
  c.inj.extend_apply _ _ k

omit [DecidableEq Θ] in
theorem tuple_other {i : Θ} (h : ∀ k, c.thread k ≠ i) : c.tuple i = [] := by
  unfold tuple
  rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => h k hk]

theorem tuple_prefix (i : Θ) : ∃ r, P i = c.tuple i ++ r := by
  by_cases h : ∃ k, c.thread k = i
  · obtain ⟨k, rfl⟩ := h
    obtain ⟨z, hz⟩ := c.wait k
    exact ⟨_, by rw [c.tuple_thread, hz]⟩
  · push Not at h
    exact ⟨P i, by rw [c.tuple_other h]; rfl⟩

theorem tuple_heldDisjoint : HeldDisjoint c.tuple := by
  intro i j hij
  by_cases hi : ∃ k, c.thread k = i
  · by_cases hj : ∃ k, c.thread k = j
    · obtain ⟨k, rfl⟩ := hi
      obtain ⟨k', rfl⟩ := hj
      rw [c.tuple_thread, c.tuple_thread]
      exact c.disjoint k k' fun h => hij (h ▸ rfl)
    · push Not at hj
      rw [c.tuple_other hj]
      simp [held]
  · push Not at hi
    rw [c.tuple_other hi]
    simp [held]

end Cycle

/-- The holder of a lock in a reachable state, from the executed prefix of one thread. -/
theorem holder_iff {P : Θ → List (Op L)} {s : State L Θ} (hs : system.Reach (root P) s)
    {i : Θ} {x : List (Op L)} (hx : P i = x ++ s.program i) (l : L) :
    s.holder l = some i ↔ l ∈ held x := by
  obtain ⟨u', hP, hH⟩ := tracks_of_reach hs i
  rw [hH, List.append_cancel_right (hP.symm.trans hx)]

omit [DecidableEq L] [DecidableEq Θ] in
/-- A thread waits for at most one thread. -/
theorem waitsFor_unique {s : State L Θ} {i j j' : Θ} (h : WaitsFor s i j)
    (h' : WaitsFor s i j') : j = j' := by
  obtain ⟨l, r, hp, hl⟩ := h
  obtain ⟨l', r', hp', hl'⟩ := h'
  rw [hp, List.cons.injEq, Op.acquire.injEq] at hp'
  rw [← hp'.1, hl] at hl'
  exact Option.some.inj hl'

/-- In a reachable state, a thread whose next operation does not fire waits for some
thread. -/
theorem waits_of_fire_none {P : Θ → List (Op L)} (wf : WF P) {s : State L Θ}
    (hs : system.Reach (root P) s) {i : Θ} {op : Op L} {rest : List (Op L)}
    (hp : s.program i = op :: rest) (hfire : fire s i = none) : ∃ j, WaitsFor s i j := by
  obtain ⟨u, hP, hH⟩ := tracks_of_reach hs i
  cases op with
  | acquire l =>
    cases hl : s.holder l with
    | none =>
      rw [fire_eq_some_iff.mpr (Or.inl ⟨l, rest, hp, hl, rfl⟩)] at hfire
      cases hfire
    | some j => exact ⟨j, l, rest, hp, hl⟩
  | release l =>
    have hl := (hH l).mpr (wf i u l rest (hp ▸ hP))
    rw [fire_eq_some_iff.mpr (Or.inr ⟨l, rest, hp, hl, rfl⟩)] at hfire
    cases hfire

omit [DecidableEq L] [DecidableEq Θ] in
/-- Each thread of a finite family waits for a thread of the family: a wait-for cycle. -/
theorem waitCycle_of_family [Fintype Θ] {s : State L Θ} (T : Θ → Prop) (hT : ∃ i, T i)
    (h : ∀ i, T i → ∃ j, T j ∧ WaitsFor s i j) : WaitCycle s := by
  classical
  obtain ⟨i₀, hi₀⟩ := hT
  obtain ⟨a, -, ha⟩ := exists_cycle_of_succ (R := WaitsFor s) (Finset.univ.filter T)
    ⟨i₀, by simp [hi₀]⟩ fun i hi => by
      obtain ⟨j, hj, hij⟩ := h i (by simpa using hi)
      exact ⟨j, by simp [hj], hij⟩
  exact ⟨a, ha⟩

/-- A potential cycle with a reachable tuple gives a reachable wait-for cycle. -/
theorem waitCycle_of_reaches [Fintype Θ] {P : Θ → List (Op L)} (c : Cycle P)
    (h : Reaches P c.tuple) : ∃ s, system.Reach (root P) s ∧ WaitCycle s := by
  obtain ⟨s, hs, hu⟩ := h
  refine ⟨s, hs, waitCycle_of_family (fun i => ∃ k, c.thread k = i) ⟨_, 0, rfl⟩ ?_⟩
  rintro i ⟨k, rfl⟩
  refine ⟨c.thread (k + 1), ⟨_, rfl⟩, ?_⟩
  obtain ⟨z, hz⟩ := c.wait k
  have hp : s.program (c.thread k) = .acquire (c.req k) :: z := by
    have := (hu (c.thread k)).symm.trans hz
    rw [c.tuple_thread] at this
    exact List.append_cancel_left this
  refine ⟨c.req k, z, hp, ?_⟩
  rw [holder_of_reach hs hu, c.tuple_thread]
  exact c.next k

/-- A reachable wait-for cycle gives a potential cycle at the executed prefixes. -/
theorem cycle_of_waitCycle [Fintype Θ] {P : Θ → List (Op L)} (hr : NoReacquire P)
    {s : State L Θ} (hs : system.Reach (root P) s) {u : Θ → List (Op L)}
    (hu : ∀ i, P i = u i ++ s.program i) (hc : WaitCycle s) :
    ∃ c : Cycle P, ∀ i, c.tuple i = [] ∨ c.tuple i = u i := by
  classical
  obtain ⟨j₀, hj₀⟩ := hc
  let σ : Θ → Θ := fun i => if h : ∃ j, WaitsFor s i j then h.choose else i
  have hσ : ∀ {i j}, WaitsFor s i j → σ i = j := by
    intro i j h
    have hex : ∃ j, WaitsFor s i j := ⟨j, h⟩
    simp only [σ, dif_pos hex]
    exact waitsFor_unique hex.choose_spec h
  -- Points on a wait-for cycle wait for their image, which is again on a cycle.
  have hstep : ∀ {x}, Relation.TransGen (WaitsFor s) x x →
      WaitsFor s x (σ x) ∧ Relation.TransGen (WaitsFor s) (σ x) (σ x) := by
    intro x hx
    obtain ⟨y, hxy, hyx⟩ := Relation.TransGen.head'_iff.mp hx
    rw [hσ hxy]
    exact ⟨hxy, Relation.TransGen.tail' hyx hxy⟩
  have horbit : ∀ n, WaitsFor s (σ^[n] j₀) (σ^[n + 1] j₀) ∧
      Relation.TransGen (WaitsFor s) (σ^[n] j₀) (σ^[n] j₀) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using (hstep hj₀).1, hj₀⟩
    | succ n ih =>
      have h2 := hstep ih.2
      have e1 : σ^[n + 1] j₀ = σ (σ^[n] j₀) := Function.iterate_succ_apply' σ n j₀
      have e2 : σ^[n + 1 + 1] j₀ = σ (σ (σ^[n] j₀)) := by
        rw [Function.iterate_succ_apply', e1]
      rw [e1, e2]
      exact ⟨(hstep h2.2).1, h2.2⟩
  have hper : ∀ {x y}, Relation.TransGen (WaitsFor s) x y → ∃ n, 0 < n ∧ σ^[n] x = y := by
    intro x y hxy
    induction hxy with
    | single h => exact ⟨1, one_pos, by simpa using hσ h⟩
    | tail _ h ih =>
      obtain ⟨n, hn, hxn⟩ := ih
      exact ⟨n + 1, Nat.succ_pos _, by rw [Function.iterate_succ_apply', hxn, hσ h]⟩
  obtain ⟨n, hn, hjn⟩ := hper hj₀
  set p := Function.minimalPeriod σ j₀ with hp
  have hppos : 0 < p := Function.IsPeriodicPt.minimalPeriod_pos hn hjn
  have hp2 : 2 ≤ p := by
    by_contra hlt
    have hp1 : p = 1 := by omega
    have hfix : σ j₀ = j₀ := by
      have := Function.iterate_minimalPeriod (f := σ) (x := j₀)
      rw [← hp, hp1] at this
      simpa using this
    have h0 := (horbit 0).1
    rw [Function.iterate_zero, id_eq, zero_add, Function.iterate_one, hfix] at h0
    obtain ⟨l, rest, hprog, hl⟩ := h0
    have hmem := (holder_of_reach hs hu j₀ l).mp hl
    exact hr j₀ (u j₀) l rest (by rw [hu j₀, hprog]) hmem
  have hlen : p - 2 + 2 = p := by omega
  let thread : Fin (p - 2 + 2) → Θ := fun k => σ^[k.val] j₀
  have hthread_lt : ∀ k : Fin (p - 2 + 2), k.val < p := fun k => by have := k.isLt; omega
  have hinj : Function.Injective thread := by
    intro k k' h
    exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (hthread_lt k)
      (hthread_lt k')).mp h)
  have hnext : ∀ k : Fin (p - 2 + 2), σ (thread k) = thread (k + 1) := by
    intro k
    have hval : ((k + 1 : Fin (p - 2 + 2)) : ℕ) = (k.val + 1) % p := by
      rw [Fin.val_add, Fin.val_one]
      exact congrArg ((k.val + 1) % ·) hlen
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := σ) (x := j₀) (n := k.val + 1)
    rw [← hp] at hmod
    show σ (σ^[k.val] j₀) = σ^[(k + 1 : Fin (p - 2 + 2)).val] j₀
    rw [hval, hmod, Function.iterate_succ_apply']
  have hwait : ∀ k, ∃ l rest, s.program (thread k) = .acquire l :: rest ∧
      s.holder l = some (thread (k + 1)) := by
    intro k
    obtain ⟨l, rest, hprog, hl⟩ := (horbit k.val).1
    refine ⟨l, rest, hprog, ?_⟩
    rw [← hnext k]
    simpa [thread, Function.iterate_succ_apply'] using hl
  choose req z hreq using hwait
  have hdisj := heldDisjoint_of_reaches ⟨s, hs, hu⟩
  let c : Cycle P :=
    { len := p - 2
      thread := thread
      pre := fun k => u (thread k)
      req := req
      inj := hinj
      wait := fun k => ⟨z k, by rw [hu, (hreq k).1]⟩
      disjoint := fun k k' hkk' => hdisj _ _ fun h => hkk' (hinj h)
      next := fun k => (holder_of_reach hs hu _ _).mp (hreq k).2 }
  refine ⟨c, fun i => ?_⟩
  by_cases hi : ∃ k, c.thread k = i
  · obtain ⟨k, rfl⟩ := hi
    exact Or.inr (c.tuple_thread k)
  · push Not at hi
    exact Or.inl (c.tuple_other hi)

/-! ## Continuation -/

/-- Threads of `T` start at a reachable state `s₀`, each with a segment `seg i` before
an acquire of `tgt i`. The lock `tgt i` is held by `σ i ∈ T` over the whole segment of
`σ i`. Threads off `T` are at their start. Then running the segments as far as they go
gives a reachable wait-for cycle, with each thread inside its segment. -/
theorem waitCycle_of_continuation [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    {s₀ : State L Θ} (hs₀ : system.Reach (root P) s₀) {v : Θ → List (Op L)}
    (hv : ∀ i, P i = v i ++ s₀.program i) (T : Θ → Prop) (hT : ∃ i, T i)
    (hidle : ∀ i, ¬T i → v i = []) (seg z : Θ → List (Op L)) (tgt : Θ → L) (σ : Θ → Θ)
    (hprog : ∀ i, T i → s₀.program i = seg i ++ .acquire (tgt i) :: z i)
    (hσ : ∀ i, T i → T (σ i))
    (hhold : ∀ i, T i → ∀ d e, seg (σ i) = d ++ e → tgt i ∈ held (v (σ i) ++ d)) :
    ∃ s, system.Reach (root P) s ∧ WaitCycle s ∧
      ∀ i, ∃ d, d <+: seg i ∧ (¬T i → d = []) ∧ P i = v i ++ d ++ s.program i := by
  classical
  let Inv : State L Θ → Prop := fun s =>
    (∀ i, ¬T i → s.program i = s₀.program i) ∧
      ∀ i, T i → ∃ d e, seg i = d ++ e ∧ s.program i = e ++ .acquire (tgt i) :: z i
  have hexec : ∀ {s}, Inv s → ∀ i, ∃ d, d <+: seg i ∧ (¬T i → d = []) ∧
      P i = v i ++ d ++ s.program i := by
    intro s hI i
    by_cases hi : T i
    · obtain ⟨d, e, hde, hp⟩ := hI.2 i hi
      exact ⟨d, ⟨e, hde.symm⟩, fun h => absurd hi h, by rw [hv i, hprog i hi, hp, hde]; simp⟩
    · exact ⟨[], List.nil_prefix, fun _ => rfl, by rw [hI.1 i hi, hv i]; simp⟩
  suffices H : ∀ n, ∀ s, rank s = n → system.Reach (root P) s → Inv s →
      ∃ s', system.Reach (root P) s' ∧ WaitCycle s' ∧ Inv s' by
    obtain ⟨s, hs, hc, hI⟩ := H _ s₀ rfl hs₀
      ⟨fun _ _ => rfl, fun i hi => ⟨[], seg i, rfl, hprog i hi⟩⟩
    exact ⟨s, hs, hc, hexec hI⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hn hs hI
  by_cases hmove : ∃ i t, T i ∧ fire s i = some t ∧
      ∃ d op e, seg i = d ++ op :: e ∧ s.program i = op :: e ++ .acquire (tgt i) :: z i
  · obtain ⟨i, t, hi, hfire, d, op, e, hseg, hp⟩ := hmove
    have hstep : system.step s i t := hfire
    have htp : t.program = Function.update s.program i (e ++ .acquire (tgt i) :: z i) := by
      rcases fire_eq_some_iff.mp hfire with ⟨l, rest, hk, -, rfl⟩ | ⟨l, rest, hk, -, rfl⟩
      · rw [hp, List.cons_append, List.cons.injEq] at hk
        rw [← hk.2]
      · rw [hp, List.cons_append, List.cons.injEq] at hk
        rw [← hk.2]
    refine ih _ (hn ▸ rank_lt hstep) t rfl (hs.tail hstep) ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hji : j ≠ i := fun h => hj (h ▸ hi)
      rw [htp, Function.update_of_ne hji]
      exact hI.1 j hj
    · by_cases hji : j = i
      · subst hji
        exact ⟨d ++ [op], e, by rw [hseg]; simp, by rw [htp]; simp⟩
      · rw [htp, Function.update_of_ne hji]
        exact hI.2 j hj
  · refine ⟨s, hs, waitCycle_of_family T hT fun i hi => ?_, hI⟩
    have hT' : ∀ l j, s.holder l = some j → T j := by
      intro l j h
      by_contra hj
      obtain ⟨u', hP, hH⟩ := tracks_of_reach hs j
      have hsj := hI.1 j hj
      have : u' = [] := by
        have h1 := hP.symm.trans (hv j)
        rw [hidle j hj, hsj] at h1
        have := congrArg List.length h1
        simp only [List.length_append, List.length_nil] at this
        exact List.length_eq_zero_iff.mp (by omega)
      have hmem := (hH l).mp h
      rw [this] at hmem
      simp [held] at hmem
    obtain ⟨d, e, hseg, hp⟩ := hI.2 i hi
    cases e with
    | nil =>
      refine ⟨σ i, hσ i hi, tgt i, z i, by simpa using hp, ?_⟩
      obtain ⟨d', e', hseg', hp'⟩ := hI.2 (σ i) (hσ i hi)
      refine (holder_iff hs (x := v (σ i) ++ d') ?_ _).mpr (hhold i hi d' e' hseg')
      rw [hv, hprog _ (hσ i hi), hp', hseg']
      simp
    | cons op e =>
      have hnone : fire s i = none := by
        cases hf : fire s i with
        | none => rfl
        | some t => exact absurd ⟨i, t, hi, hf, d, op, e, hseg, hp⟩ hmove
      obtain ⟨j, hj⟩ := waits_of_fire_none wf hs (by rw [hp]; rfl) hnone
      obtain ⟨l, -, -, hl⟩ := id hj
      exact ⟨j, hT' l j hl, hj⟩

/-! ## DESCENT -/

/-- THEOREM DESCENT. For `Nested` and `NoReacquire` scripts, a tuple of prefixes with
pairwise disjoint held sets and a cyclic history union gives a reachable wait-for
cycle, at executed prefixes of the given prefixes. Strong induction on
∑ i, (u i).length. -/
theorem descent [Fintype Θ] {P : Θ → List (Op L)} (hn : Nested P) (hr : NoReacquire P) :
    ∀ u : Θ → List (Op L), (∀ i, ∃ r, P i = u i ++ r) → HeldDisjoint u → ¬Acyclic u →
      ∃ s, system.Reach (root P) s ∧ WaitCycle s ∧
        ∀ i, ∃ d, d <+: u i ∧ P i = d ++ s.program i := by
  classical
  have wf := wf_of_nested_noReacquire hn hr
  suffices H : ∀ N, ∀ u : Θ → List (Op L), ∑ i, (u i).length = N →
      (∀ i, ∃ r, P i = u i ++ r) → HeldDisjoint u → ¬Acyclic u →
      ∃ s, system.Reach (root P) s ∧ WaitCycle s ∧
        ∀ i, ∃ d, d <+: u i ∧ P i = d ++ s.program i from fun u => H _ u rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro u hN hpre hdisj hcyc
  let Cyc : L → Prop := fun a => Relation.TransGen (HistU u) a a
  obtain ⟨a₀, ha₀⟩ : ∃ a, Cyc a := by
    by_contra h
    push Not at h
    exact hcyc h
  -- An edge leaves a held lock of its owner.
  have howner : ∀ {a b i}, HistU u a b → a ∈ held (u i) → Hist (u i) a b := by
    rintro a b i ⟨m, hm⟩ hai
    by_cases hmi : m = i
    · exact hmi ▸ hm
    · exact absurd hai (Finset.disjoint_left.mp (hdisj m i hmi) hm.src_mem)
  have hsrc : ∀ {a}, Cyc a → ∃ j, a ∈ held (u j) := by
    intro a ha
    obtain ⟨b, ⟨m, hm⟩, -⟩ := Relation.TransGen.head'_iff.mp ha
    exact ⟨m, hm.src_mem⟩
  let T : Θ → Prop := fun i => ∃ a ∈ held (u i), Cyc a
  -- The selected lock of an owner: on a cycle, with the shortest suffix.
  have hsel : ∀ i, ∃ (a : L) (w B : List (Op L)), T i →
      Cyc a ∧ u i = w ++ .acquire a :: B ∧ .acquire a ∉ B ∧ .release a ∉ B ∧
        ∀ a₂ w₂ B₂, Cyc a₂ → u i = w₂ ++ .acquire a₂ :: B₂ → .acquire a₂ ∉ B₂ →
          .release a₂ ∉ B₂ → B.length ≤ B₂.length := by
    intro i
    by_cases hi : T i
    · have hex : ∃ n, ∃ a w B, Cyc a ∧ u i = w ++ .acquire a :: B ∧ .acquire a ∉ B ∧
          .release a ∉ B ∧ B.length = n := by
        obtain ⟨a, ha, hc⟩ := hi
        obtain ⟨w, B, hw, h1, h2⟩ := mem_held_iff.mp ha
        exact ⟨_, a, w, B, hc, hw, h1, h2, rfl⟩
      obtain ⟨a, w, B, hc, hw, h1, h2, hlen⟩ := Nat.find_spec hex
      refine ⟨a, w, B, fun _ => ⟨hc, hw, h1, h2, fun a₂ w₂ B₂ hc₂ hw₂ h₁₂ h₂₂ => ?_⟩⟩
      rw [hlen]
      exact Nat.find_min' hex ⟨a₂, w₂, B₂, hc₂, hw₂, h₁₂, h₂₂, rfl⟩
    · exact ⟨a₀, [], [], fun h => absurd h hi⟩
  choose a w B hsel using hsel
  let u' : Θ → List (Op L) := fun i => if T i then w i ++ [.acquire (a i)] else []
  have hu'T : ∀ {i}, T i → u' i = w i ++ [.acquire (a i)] := fun hi => if_pos hi
  have hu'N : ∀ {i}, ¬T i → u' i = [] := fun hi => if_neg hi
  have hsplit : ∀ {i}, T i → u i = u' i ++ B i := fun hi => by
    rw [hu'T hi, (hsel _ hi).2.1]
    simp
  -- Persistence: the truncated held set stays over the rest of the owner's prefix.
  have hpers : ∀ {j}, T j → ∀ d e, B j = d ++ e → held (u' j) ⊆ held (u' j ++ d) := by
    intro j hj d e hde l hl
    obtain ⟨-, hw, -, h2, -⟩ := hsel j hj
    obtain ⟨r, hr'⟩ := hpre j
    have hP : P j = w j ++ .acquire (a j) :: B j ++ r := by simp [hr', hw]
    have hp := persist (hn j) (hr j) hP h2
    rw [hu'T hj] at hl ⊢
    rw [held_append] at hl
    rw [held, List.foldl_append, ← held, held_append]
    refine mem_foldl_of_not_release hl fun hmem => ?_
    have hmemB : .release l ∈ B j := hde ▸ List.mem_append_left _ hmem
    rcases Finset.mem_insert.mp (show l ∈ insert (a j) (held (w j)) from hl) with rfl | hl'
    · exact h2 hmemB
    · exact hp l hl' hmemB
  have hsub : ∀ i, held (u' i) ⊆ held (u i) := by
    intro i
    by_cases hi : T i
    · rw [hsplit hi]
      exact hpers hi (B i) [] (by simp)
    · rw [hu'N hi]
      simp [held]
  -- The successor of each selected lock: a later acquire of a lock that its owner
  -- holds at the truncated endpoint.
  have hsucc : ∀ i, ∃ (c : List (Op L)) (y : L) (zz : List (Op L)) (j : Θ), T i →
      B i = c ++ .acquire y :: zz ∧ T j ∧ y ∈ held (u' j) := by
    intro i
    by_cases hi : T i
    · obtain ⟨hc, hw, h1, h2, -⟩ := hsel i hi
      obtain ⟨y, hay, hya⟩ := Relation.TransGen.head'_iff.mp hc
      have hcy : Cyc y := Relation.TransGen.tail' hya hay
      have hai : a i ∈ held (u i) := mem_held_iff.mpr ⟨_, _, hw, h1, h2⟩
      have hyB : .acquire y ∈ B i := (hist_iff_of_last hw h1 h2).mp (howner hay hai)
      obtain ⟨c, zz, hcz⟩ := List.append_of_mem hyB
      obtain ⟨j, hyj⟩ := hsrc hcy
      have hj : T j := ⟨y, hyj, hcy⟩
      refine ⟨c, y, zz, j, fun _ => ⟨hcz, hj, ?_⟩⟩
      obtain ⟨hcj, hwj, h1j, h2j, hmin⟩ := hsel j hj
      by_cases hyBj : .acquire y ∈ B j
      · exfalso
        obtain ⟨B₁, B₂, hB, hB₂⟩ := exists_last hyBj
        have hu : u j = (w j ++ .acquire (a j) :: B₁) ++ .acquire y :: B₂ := by
          rw [hwj, hB]; simp
        obtain ⟨x, Y, hx, hY1, hY2⟩ := mem_held_iff.mp hyj
        obtain ⟨-, rfl⟩ := last_unique (hu.symm.trans hx) hB₂ hY1
        have := hmin y _ _ hcy hu hB₂ hY2
        rw [hB] at this
        simp only [List.length_append, List.length_cons] at this
        omega
      · rw [hu'T hj, held_append]
        rw [hwj, held_split] at hyj
        exact mem_of_mem_foldl hyj hyBj
    · exact ⟨[], a₀, [], i, fun h => absurd h hi⟩
  choose c y zz σ hsucc using hsucc
  have hTex : ∃ i, T i := by
    obtain ⟨j, hj⟩ := hsrc ha₀
    exact ⟨j, a₀, hj, ha₀⟩
  have hpre' : ∀ i, ∃ r, P i = u' i ++ r := by
    intro i
    obtain ⟨r, hr'⟩ := hpre i
    by_cases hi : T i
    · exact ⟨B i ++ r, by simp [hr', hsplit hi]⟩
    · exact ⟨P i, by rw [hu'N hi]; rfl⟩
  have hdisj' : HeldDisjoint u' := fun i j hij => Finset.disjoint_of_subset_left (hsub i)
    (Finset.disjoint_of_subset_right (hsub j) (hdisj i j hij))
  have hprefix : ∀ i, u' i <+: u i := by
    intro i
    by_cases hi : T i
    · exact ⟨B i, (hsplit hi).symm⟩
    · rw [hu'N hi]
      exact List.nil_prefix
  by_cases hac : Acyclic u'
  · obtain ⟨s₀, hs₀, hv⟩ := reaches_of_acyclic hn hr u' hpre' hdisj' hac
    have hprog : ∀ i, T i → s₀.program i = c i ++ .acquire (y i) :: (zz i ++
        (P i).drop (u i).length) := by
      intro i hi
      obtain ⟨r, hr'⟩ := hpre i
      have h1 := (hv i).symm.trans hr'
      rw [hsplit hi, (hsucc i hi).1, List.append_assoc] at h1
      rw [List.append_cancel_left h1, hr', List.drop_left]
      simp
    obtain ⟨s, hs, hcyc', hex⟩ := waitCycle_of_continuation wf hs₀ hv T hTex
      (fun i hi => hu'N hi) c (fun i => zz i ++ (P i).drop (u i).length) y σ hprog
      (fun i hi => (hsucc i hi).2.1)
      (fun i hi d e hde => by
        have hj := (hsucc i hi).2.1
        refine hpers hj d (e ++ .acquire (y (σ i)) :: zz (σ i)) ?_ (hsucc i hi).2.2
        rw [(hsucc (σ i) hj).1, hde]
        simp)
    refine ⟨s, hs, hcyc', fun i => ?_⟩
    obtain ⟨d, hd, hdn, hP⟩ := hex i
    refine ⟨u' i ++ d, ?_, hP⟩
    by_cases hi : T i
    · rw [hsplit hi, (hsucc i hi).1]
      obtain ⟨t, ht⟩ := hd
      exact ⟨t ++ .acquire (y i) :: zz i, by rw [← ht]; simp⟩
    · rw [hu'N hi, hdn hi]
      exact List.nil_prefix
  · have hlt : ∑ i, (u' i).length < N := by
      rw [← hN]
      apply Finset.sum_lt_sum
      · exact fun i _ => (hprefix i).length_le
      · obtain ⟨i, hi⟩ := hTex
        refine ⟨i, Finset.mem_univ _, ?_⟩
        rw [hsplit hi, (hsucc i hi).1]
        simp
    obtain ⟨s, hs, hcyc', hex⟩ := ih _ hlt u' rfl hpre' hdisj' hac
    exact ⟨s, hs, hcyc', fun i => by
      obtain ⟨d, hd, hP⟩ := hex i
      exact ⟨d, hd.trans (hprefix i), hP⟩⟩

/-- DESCENT for potential cycles: a potential cycle whose tuple is unreachable gives a
different potential cycle whose tuple is reachable, with each prefix a prefix of the
old one. -/
theorem descent_cycle [Fintype Θ] {P : Θ → List (Op L)} (hn : Nested P) (hr : NoReacquire P)
    (c : Cycle P) (hc : ¬Reaches P c.tuple) :
    ∃ c' : Cycle P, Reaches P c'.tuple ∧ (∀ i, c'.tuple i <+: c.tuple i) ∧
      c'.tuple ≠ c.tuple := by
  have hcyc : ¬Acyclic c.tuple := fun h =>
    hc ((reaches_iff hn hr c.tuple_prefix).mpr ⟨c.tuple_heldDisjoint, h⟩)
  obtain ⟨s, hs, hwc, hex⟩ := descent hn hr c.tuple c.tuple_prefix c.tuple_heldDisjoint hcyc
  choose d hd hP using hex
  obtain ⟨c', hc'⟩ := cycle_of_waitCycle hr hs hP hwc
  have hreach : Reaches P d := ⟨s, hs, hP⟩
  have hsubpre : ∀ i, c'.tuple i <+: d i := fun i => by
    rcases hc' i with h | h <;> rw [h]
    exact List.nil_prefix
  have hreach' : Reaches P c'.tuple := by
    have hdd := heldDisjoint_of_reaches hreach
    have had := acyclic_of_reaches hreach
    have hsub : ∀ i, held (c'.tuple i) ⊆ held (d i) := fun i => by
      rcases hc' i with h | h <;> rw [h]
      simp [held]
    refine (reaches_iff hn hr c'.tuple_prefix).mpr ⟨fun i j hij => ?_, fun x hx => ?_⟩
    · exact Finset.disjoint_of_subset_left (hsub i)
        (Finset.disjoint_of_subset_right (hsub j) (hdd i j hij))
    · refine had x (Relation.TransGen.mono (fun a b ⟨i, hi⟩ => ⟨i, ?_⟩) hx)
      rcases hc' i with h | h
      · rw [h] at hi
        obtain ⟨x, y, hxy, -⟩ := hi
        simp at hxy
      · rwa [h] at hi
  exact ⟨c', hreach', fun i => (hsubpre i).trans (hd i), fun h => hc (h ▸ hreach')⟩

/-! ## PATTERN -/

/-- THEOREM PATTERN. A `Nested`, `NoReacquire` and `Balanced` program over finitely many
threads reaches a stuck state exactly when it has a potential cycle. -/
theorem stuck_reachable_iff_potentialCycle [Fintype Θ] {P : Θ → List (Op L)}
    (hn : Nested P) (hr : NoReacquire P) (bal : Balanced P) :
    system.closure (Stuck system Final) (root P) ↔ PotentialCycle P := by
  constructor
  · rintro ⟨s, hs, hstuck⟩
    have hc := stuck_waitCycle (wf_of_nested_noReacquire hn hr) bal hs hstuck
    choose u hu _ using tracks_of_reach hs
    obtain ⟨c, -⟩ := cycle_of_waitCycle hr hs hu hc
    exact ⟨c⟩
  · rintro ⟨c⟩
    obtain ⟨s, hs, hc⟩ : ∃ s, system.Reach (root P) s ∧ WaitCycle s := by
      by_cases h : Reaches P c.tuple
      · exact waitCycle_of_reaches c h
      · have hcyc : ¬Acyclic c.tuple := fun hac =>
          h ((reaches_iff hn hr c.tuple_prefix).mpr ⟨c.tuple_heldDisjoint, hac⟩)
        obtain ⟨s, hs, hwc, -⟩ := descent hn hr c.tuple c.tuple_prefix
          c.tuple_heldDisjoint hcyc
        exact ⟨s, hs, hwc⟩
    obtain ⟨t, ht, hstuck⟩ := hc.closure_stuck
    exact ⟨t, hs.trans ht, hstuck⟩

/-- Deadlock freedom of admitted programs is the absence of a potential cycle. -/
theorem deadlockFree_iff_no_potentialCycle [Fintype Θ] {P : Θ → List (Op L)}
    (hn : Nested P) (hr : NoReacquire P) (bal : Balanced P) :
    DeadlockFree system Final (root P) ↔ ¬PotentialCycle P := by
  rw [deadlockFree_iff_not_closure_stuck, stuck_reachable_iff_potentialCycle hn hr bal]

end Main

end Minerva.Process.Deadlock.Pattern

/-- info: 'Minerva.Process.Deadlock.Pattern.Cycle.tuple_thread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.Cycle.tuple_thread

/-- info: 'Minerva.Process.Deadlock.Pattern.Cycle.tuple_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.Cycle.tuple_other

/-- info: 'Minerva.Process.Deadlock.Pattern.Cycle.tuple_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.Cycle.tuple_prefix

/-- info: 'Minerva.Process.Deadlock.Pattern.Cycle.tuple_heldDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.Cycle.tuple_heldDisjoint

/-- info: 'Minerva.Process.Deadlock.Pattern.holder_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.holder_iff

/-- info: 'Minerva.Process.Deadlock.Pattern.waitsFor_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.waitsFor_unique

/-- info: 'Minerva.Process.Deadlock.Pattern.waits_of_fire_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.waits_of_fire_none

/-- info: 'Minerva.Process.Deadlock.Pattern.waitCycle_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.waitCycle_of_family

/-- info: 'Minerva.Process.Deadlock.Pattern.waitCycle_of_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.waitCycle_of_reaches

/-- info: 'Minerva.Process.Deadlock.Pattern.cycle_of_waitCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.cycle_of_waitCycle

/-- info: 'Minerva.Process.Deadlock.Pattern.waitCycle_of_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.waitCycle_of_continuation

/-- info: 'Minerva.Process.Deadlock.Pattern.descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.descent

/-- info: 'Minerva.Process.Deadlock.Pattern.descent_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.descent_cycle

/-- info: 'Minerva.Process.Deadlock.Pattern.stuck_reachable_iff_potentialCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.stuck_reachable_iff_potentialCycle

/-- info: 'Minerva.Process.Deadlock.Pattern.deadlockFree_iff_no_potentialCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.deadlockFree_iff_no_potentialCycle

import Minerva.Process.Deadlock.Guarded

/-!
# Programs that release a lock they do not hold

## The question

`Guarded.stuck_copies_iff` assumes `WF` and `Balanced`. Its proof uses `WF` twice, and
the window pull-back of `Splice` is false without it. Does the equivalence itself need
`WF` (register Q415)?

## What the module owns

* `prefix_le_of_reach`: a thread never executes past a release of a lock that it does
  not hold there. The release fires only for the holder, and the holder map is the held
  sets of the executed prefixes.
* `stuck_of_not_wf`: with finitely many threads, a program that is not `WF` reaches a
  stuck state. Every run ends, and it ends with that thread unfinished.
  `wf_of_deadlockFree`: deadlock-free programs are `WF`.
* `not_wf_copies`: the guarded word of a `Balanced` program that is not `WF` is not
  `WF`.
* `stuck_copies_iff`: guarded concatenation for `Balanced` programs, with no `WF`
  premise. `stuck_copies_iff_of_card_le`: the form for at least as many threads as
  roles. `stuck_copies_iff_of_min_le`: the lock-count cutoff.
* `stuck_reachable_iff_exists_projection`: the projection cutoff of `Projection` for
  `Balanced` programs, with no `WF` premise (register O89). The cutoff by used locks
  keeps its `WF` premise (`IllFormedExamples.used_needs_wf`).

## Non-claims

The answer to Q415 is yes for a degenerate reason: when the source is not `WF`, both
sides hold as soon as there is a thread, and both fail without threads. Nothing is
learned about the mechanism of the theorem, and `Splice.reach_window` still needs
`WF`. `Balanced` stays a premise; `GuardedExamples.unbalanced_needed` shows that it is
needed. These are model theorems over the script semantics of `Locks`, where a release
by a thread that does not hold the lock blocks. No claim is made about a Rust source
program.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.
-/

namespace Minerva.Process.Deadlock.IllFormed

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Guarded

variable {L ι Θ : Type*}

section Blocked

variable [DecidableEq L] [DecidableEq Θ]

/-- A thread never executes past a release of a lock that it does not hold there. -/
theorem prefix_le_of_reach {P : Θ → List (Op L)} {i : Θ} {u v : List (Op L)} {l : L}
    (hP : P i = u ++ .release l :: v) (hl : l ∉ held u) {s : State L Θ}
    (h : system.Reach (root P) s) :
    ∀ u', P i = u' ++ s.program i → u'.length ≤ u.length := by
  induction h with
  | refl =>
    intro u' hu'
    have : u' = [] := by
      have := congrArg List.length hu'
      simp only [root, List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | @tail s t hreach hm ih =>
    obtain ⟨k, hk⟩ := hm
    intro u' hu'
    by_cases hki : k = i
    · subst hki
      obtain ⟨w, hw, hH⟩ := tracks_of_reach hreach k
      have hle := ih w hw
      rcases fire_eq_some_iff.mp hk with ⟨a, rest, hprog, -, rfl⟩ | ⟨a, rest, hprog, hheld, rfl⟩
      · have hlen := congrArg List.length (hw.symm.trans hu')
        simp only [hprog, Function.update_self, List.length_append, List.length_cons] at hlen
        rcases Nat.lt_or_ge w.length u.length with hlt | hge
        · omega
        · exfalso
          have hwu : w.length = u.length := Nat.le_antisymm hle hge
          rw [hprog, hP] at hw
          obtain ⟨-, htl⟩ := List.append_inj hw hwu.symm
          simp at htl
      · have hlen := congrArg List.length (hw.symm.trans hu')
        simp only [hprog, Function.update_self, List.length_append, List.length_cons] at hlen
        rcases Nat.lt_or_ge w.length u.length with hlt | hge
        · omega
        · exfalso
          have hwu : w.length = u.length := Nat.le_antisymm hle hge
          rw [hprog, hP] at hw
          obtain ⟨hpre, htl⟩ := List.append_inj hw hwu.symm
          simp only [List.cons.injEq, Op.release.injEq] at htl
          rw [← htl.1] at hheld
          exact hl (hpre ▸ (hH l).mp hheld)
    · have hsame : t.program i = s.program i := by
        rcases fire_eq_some_iff.mp hk with ⟨a, rest, -, -, rfl⟩ | ⟨a, rest, -, -, rfl⟩ <;>
          simp [Function.update_of_ne (Ne.symm hki)]
      rw [hsame] at hu'
      exact ih u' hu'

/-- A program with a release of a lock that the thread does not hold there never
reaches a final state. -/
theorem not_final_of_reach {P : Θ → List (Op L)} (h : ¬WF P) {s : State L Θ}
    (hs : system.Reach (root P) s) : ¬Final s := by
  intro hfin
  have h' : ∃ i u l v, P i = u ++ .release l :: v ∧ l ∉ held u := by
    by_contra hno
    exact h fun i u l v hP => by
      by_contra hl
      exact hno ⟨i, u, l, v, hP, hl⟩
  obtain ⟨i, u, l, v, hP, hl⟩ := h'
  have hle := prefix_le_of_reach hP hl hs (P i) (by simp [hfin i])
  rw [hP] at hle
  simp at hle

/-- A program that is not `WF` reaches a stuck state: every maximal run ends with the
thread of the unheld release unfinished. -/
theorem stuck_of_not_wf [Fintype Θ] {P : Θ → List (Op L)} (h : ¬WF P) :
    system.closure (Stuck system Final) (root P) := by
  obtain ⟨z, hz, hterm⟩ := (mustComplete (root P)).hasCompletion
  exact ⟨z, hz, hterm, not_final_of_reach h hz⟩

/-- Deadlock-free programs are `WF`. -/
theorem wf_of_deadlockFree [Fintype Θ] {P : Θ → List (Op L)}
    (h : DeadlockFree system Final (root P)) : WF P := by
  by_contra hwf
  exact (deadlockFree_iff_not_closure_stuck.mp h) (stuck_of_not_wf hwf)

/-- Without threads no stuck state exists. -/
theorem not_stuck_of_isEmpty [IsEmpty Θ] (P : Θ → List (Op L)) :
    ¬system.closure (Stuck system Final) (root P) := by
  rintro ⟨s, -, -, hfin⟩
  exact hfin fun i => isEmptyElim i

/-- The program of empty words reaches no stuck state. -/
theorem not_stuck_nil :
    ¬system.closure (Stuck system Final) (root fun _ : Θ => ([] : List (Op L))) := by
  rintro ⟨s, hs, -, hfin⟩
  refine hfin fun i => ?_
  obtain ⟨u, hu, -⟩ := tracks_of_reach hs i
  have := congrArg List.length hu
  simp only [List.length_nil, List.length_append] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

end Blocked

/-! ## Guarded copies without well-formedness -/

/-- The guarded word of a `Balanced` program that is not `WF` is not `WF`. -/
theorem not_wf_copies [DecidableEq L] [DecidableEq ι] [Nonempty Θ] {P : ι → List (Op L)}
    (h : ¬WF P) (bal : Balanced P) {order : List ι} (hall : ∀ i, i ∈ order) :
    ¬WF (copies Θ P order) := by
  have h' : ∃ i u l v, P i = u ++ .release l :: v ∧ l ∉ held u := by
    by_contra hno
    exact h fun i u l v hP => by
      by_contra hl
      exact hno ⟨i, u, l, v, hP, hl⟩
  obtain ⟨i, u, l, v, hP, hl⟩ := h'
  obtain ⟨pre, post, hord⟩ := List.append_of_mem (hall i)
  intro wf
  obtain ⟨θ⟩ := ‹Nonempty Θ›
  have hword : copies Θ P order θ =
      (word P pre ++ .acquire (.inr i) :: u.map (Op.map .inl)) ++
        .release (.inl l) :: (v.map (Op.map .inl) ++ .release (.inr i) :: word P post) := by
    simp [copies, hord, word_append, word_cons, block, hP, Op.map]
  have hmem := wf θ _ _ _ hword
  rw [held_inside bal] at hmem
  simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_image, Sum.inl.injEq, exists_eq_right,
    false_or] at hmem
  exact hl hmem

section Main

variable [DecidableEq L] [DecidableEq ι] [Fintype ι] [Fintype Θ] [DecidableEq Θ]

/-- Guarded concatenation without `WF` (register Q415): for `Balanced` programs the
copies of the one word over `Θ` reach a stuck state iff some projection of `P` to at
most `card Θ` roles does. When `P` is not `WF`, both sides hold as soon as there is a
thread. -/
theorem stuck_copies_iff {P : ι → List (Op L)} (bal : Balanced P)
    {order : List ι} (hnd : order.Nodup) (hall : ∀ i, i ∈ order) :
    system.closure (Stuck system Final) (root (copies Θ P order)) ↔
      ∃ I : Finset ι, I.card ≤ Fintype.card Θ ∧
        system.closure (Stuck system Final) (root (restrict P I)) := by
  by_cases wf : WF P
  · exact Guarded.stuck_copies_iff wf bal hnd hall
  · have h' : ∃ i u l v, P i = u ++ .release l :: v ∧ l ∉ held u := by
      by_contra hno
      exact wf fun i u l v hP => by
        by_contra hl
        exact hno ⟨i, u, l, v, hP, hl⟩
    obtain ⟨i, u, l, v, hP, hl⟩ := h'
    rcases isEmpty_or_nonempty Θ with hΘ | hΘ
    · refine iff_of_false (not_stuck_of_isEmpty _) ?_
      rintro ⟨I, hI, hstuck⟩
      have hI0 : I = ∅ := by
        rw [Fintype.card_eq_zero] at hI
        exact Finset.card_eq_zero.mp (Nat.le_zero.mp hI)
      subst hI0
      have hnil : restrict P ∅ = fun _ => ([] : List (Op L)) := by
        funext j
        simp [restrict]
      rw [hnil] at hstuck
      exact not_stuck_nil hstuck
    · refine iff_of_true (stuck_of_not_wf (not_wf_copies wf bal hall)) ⟨{i}, ?_, ?_⟩
      · rw [Finset.card_singleton]
        exact Fintype.card_pos
      · refine stuck_of_not_wf fun wf' => hl (wf' i u l v ?_)
        simp [restrict, hP]

/-- With at least as many threads as roles, the copies of the one word of a `Balanced`
program reach a stuck state iff the program does. -/
theorem stuck_copies_iff_of_card_le {P : ι → List (Op L)} (bal : Balanced P)
    {order : List ι} (hnd : order.Nodup) (hall : ∀ i, i ∈ order)
    (hcard : Fintype.card ι ≤ Fintype.card Θ) :
    system.closure (Stuck system Final) (root (copies Θ P order)) ↔
      system.closure (Stuck system Final) (root P) := by
  by_cases wf : WF P
  · exact Guarded.stuck_copies_iff_of_card_le wf bal hnd hall hcard
  · have hι : Nonempty ι := by
      by_contra hno
      rw [not_nonempty_iff] at hno
      exact wf fun i => isEmptyElim i
    have hΘ : Nonempty Θ := by
      rw [← Fintype.card_pos_iff]
      exact lt_of_lt_of_le Fintype.card_pos hcard
    exact iff_of_true (stuck_of_not_wf (not_wf_copies wf bal hall)) (stuck_of_not_wf wf)

/-- The lock-count cutoff of guarded concatenation without `WF` (register O89): with at
least min (roles, locks) threads, the copies of the one word of a `Balanced` program reach
a stuck state iff the program does. -/
theorem stuck_copies_iff_of_min_le [Fintype L] {P : ι → List (Op L)} (bal : Balanced P)
    {order : List ι} (hnd : order.Nodup) (hall : ∀ i, i ∈ order)
    (hcard : min (Fintype.card ι) (Fintype.card L) ≤ Fintype.card Θ) :
    system.closure (Stuck system Final) (root (copies Θ P order)) ↔
      system.closure (Stuck system Final) (root P) := by
  by_cases wf : WF P
  · exact Guarded.stuck_copies_iff_of_min_le wf bal hnd hall hcard
  · have h' : ∃ i u l v, P i = u ++ .release l :: v ∧ l ∉ held u := by
      by_contra hno
      exact wf fun i u l v hP => by
        by_contra hl
        exact hno ⟨i, u, l, v, hP, hl⟩
    obtain ⟨i, u, l, v, -, -⟩ := h'
    have hΘ : Nonempty Θ := by
      rw [← Fintype.card_pos_iff]
      exact lt_of_lt_of_le
        (lt_min (Fintype.card_pos_iff.mpr ⟨i⟩) (Fintype.card_pos_iff.mpr ⟨l⟩)) hcard
    exact iff_of_true (stuck_of_not_wf (not_wf_copies wf bal hall)) (stuck_of_not_wf wf)

end Main

/-! ## The projection cutoff without well-formedness -/

/-- The cutoff of `Locks.stuck_reachable_iff_exists_projection` without `WF` (register
O89): a `Balanced` program reaches a stuck state iff its projection to some set of at most
min (card Θ) (card L) threads does. When the program is not `WF`, the thread of an unheld
release is such a set. The cutoff by used locks,
`Locks.stuck_reachable_iff_exists_projection_used`, keeps its `WF` premise
(`IllFormedExamples.used_needs_wf`). -/
theorem stuck_reachable_iff_exists_projection [DecidableEq L] [DecidableEq Θ] [Fintype Θ]
    [Fintype L] {P : Θ → List (Op L)} (bal : Balanced P) :
    system.closure (Stuck system Final) (root P) ↔
      ∃ S : Finset Θ, S.card ≤ min (Fintype.card Θ) (Fintype.card L) ∧
        system.closure (Stuck system Final) (root (restrict P S)) := by
  by_cases wf : WF P
  · exact Locks.stuck_reachable_iff_exists_projection wf bal
  · have h' : ∃ i u l v, P i = u ++ .release l :: v ∧ l ∉ held u := by
      by_contra hno
      exact wf fun i u l v hP => by
        by_contra hl
        exact hno ⟨i, u, l, v, hP, hl⟩
    obtain ⟨i, u, l, v, hP, hl⟩ := h'
    refine iff_of_true (stuck_of_not_wf wf)
      ⟨{i}, ?_, stuck_of_not_wf fun wf' => hl (wf' i u l v ?_)⟩
    · rw [Finset.card_singleton]
      exact le_min (Fintype.card_pos_iff.mpr ⟨i⟩) (Fintype.card_pos_iff.mpr ⟨l⟩)
    · simp [restrict, hP]

end Minerva.Process.Deadlock.IllFormed

/-- info: 'Minerva.Process.Deadlock.IllFormed.prefix_le_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormed.prefix_le_of_reach

/-- info: 'Minerva.Process.Deadlock.IllFormed.not_final_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormed.not_final_of_reach

/-- info: 'Minerva.Process.Deadlock.IllFormed.stuck_of_not_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormed.stuck_of_not_wf

/-- info: 'Minerva.Process.Deadlock.IllFormed.wf_of_deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormed.wf_of_deadlockFree

/-- info: 'Minerva.Process.Deadlock.IllFormed.not_stuck_of_isEmpty' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormed.not_stuck_of_isEmpty

/-- info: 'Minerva.Process.Deadlock.IllFormed.not_stuck_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormed.not_stuck_nil

/-- info: 'Minerva.Process.Deadlock.IllFormed.not_wf_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormed.not_wf_copies

/-- info: 'Minerva.Process.Deadlock.IllFormed.stuck_copies_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormed.stuck_copies_iff

/-- info: 'Minerva.Process.Deadlock.IllFormed.stuck_copies_iff_of_card_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormed.stuck_copies_iff_of_card_le

/-- info: 'Minerva.Process.Deadlock.IllFormed.stuck_copies_iff_of_min_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormed.stuck_copies_iff_of_min_le

/-- info: 'Minerva.Process.Deadlock.IllFormed.stuck_reachable_iff_exists_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.IllFormed.stuck_reachable_iff_exists_projection

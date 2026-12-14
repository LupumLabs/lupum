import Minerva.Process.Deadlock.Encoding
import Minerva.Process.Deadlock.Scoped
import Minerva.Process.Scoped.Renaming
import Minerva.Process.Scoped.SubstitutionOffers

/-!
# Lock laws for encoded processes

The bisimulation of `Encoding` carries the results of `Locks` to the scoped
terms of `encode`. For `WF` and `Balanced` programs, the encoded process is
deadlock free under `TokensOnly` exactly when no reachable lock state has a
wait-for cycle, and every reachable stuck encoded state represents such a
cycle. The lock order law gives deadlock freedom with no exploration.

Under finished readiness no encoded system with a lock is deadlock free: its
terminal states keep the tokens. `TokensOnly` and deadlock freedom under it
transport along origin renaming and along the structural substitution relation,
so the results hold up to renaming of the lock channels.

These are theorems about models. They make no claim about a Rust source program.
-/

namespace Minerva.Process.Deadlock.Encoding

open MinervaOrder.Spine
open Minerva.Process.Scoped (Closure Environment Origin expose)

/-! ## Reachability -/

section Reach

variable {L Θ : Type*} [DecidableEq L] [DecidableEq Θ] [Fintype L] [Fintype Θ]
  {ch : L → Origin} {P : Θ → List (Locks.Op L)}

/-- Every lock execution has a related scoped execution. No premise on programs. -/
theorem Represents.reach {s s' : Locks.State L Θ} {σ : Scoped.State}
    (hr : Represents ch P s σ) (h : Locks.system.Reach s s') :
    ∃ σ', Scoped.system.Reach σ σ' ∧ Represents ch P s' σ' := by
  induction h with
  | refl => exact ⟨σ, LTS.Reach.refl _ σ, hr⟩
  | tail _ hm ih =>
    obtain ⟨σ₁, hσ₁, hr₁⟩ := ih
    obtain ⟨i, hi⟩ := hm
    obtain ⟨a, σ₂, hσ₂, hr₂⟩ := hr₁.forward hi
    exact ⟨σ₂, hσ₁.tail hσ₂, hr₂⟩

/-- Under `WF`, every scoped execution has a related lock execution. -/
theorem Represents.reach_back (hch : Function.Injective ch) (wf : Locks.WF P)
    {s : Locks.State L Θ} {σ σ' : Scoped.State} (hr : Represents ch P s σ)
    (h : Scoped.system.Reach σ σ') :
    ∃ s', Locks.system.Reach s s' ∧ Represents ch P s' σ' := by
  have h' := (LTS.relabel_reach_iff Scoped.system (fun _ => ()) σ σ').mpr h
  obtain ⟨s', hs', hr'⟩ := (bisimulation hch wf).2.reach hr h'
  exact ⟨s', (LTS.relabel_reach_iff Locks.system (fun _ => ()) s s').mp hs', hr'⟩

end Reach

/-! ## Lock laws over encoded processes -/

section Laws

variable {k m : ℕ} {P : Fin m → List (Locks.Op (Fin k))}

/-- Lock channels are distinct names. -/
theorem lockOrigin_injective (k : ℕ) : Function.Injective (lockOrigin (k := k)) :=
  fun _ _ h => Fin.ext (congrArg Origin.index h)

/-- The lock order law for encoded processes. -/
theorem encode_deadlockFree_of_ordered (lt : Fin k → Fin k → Prop) [IsStrictOrder (Fin k) lt]
    (wf : Locks.WF P) (bal : Locks.Balanced P) (ord : Locks.Ordered lt P) :
    DeadlockFree Scoped.system TokensOnly (expose (encode P) Fin.elim0) :=
  (deadlockFree_encode_iff wf).mp (Locks.deadlockFree_of_ordered lt wf bal ord)

/-- For `WF` and `Balanced` programs, the encoded process is deadlock free exactly when
no reachable lock state has a wait-for cycle. -/
theorem encode_deadlockFree_iff_no_waitCycle (wf : Locks.WF P) (bal : Locks.Balanced P) :
    DeadlockFree Scoped.system TokensOnly (expose (encode P) Fin.elim0) ↔
      Locks.system.interior (fun t => ¬Locks.WaitCycle t) (Locks.root P) :=
  (deadlockFree_encode_iff wf).symm.trans (Locks.deadlockFree_iff_no_waitCycle wf bal)

/-- Every reachable stuck encoded state represents a reachable lock state with a wait-for
cycle. -/
theorem encode_stuck_waitCycle (wf : Locks.WF P) (bal : Locks.Balanced P) {σ : Scoped.State}
    (hσ : Scoped.system.Reach (expose (encode P) Fin.elim0) σ)
    (hstuck : Stuck Scoped.system TokensOnly σ) :
    ∃ s, Locks.system.Reach (Locks.root P) s ∧ Represents lockOrigin P s σ ∧
      Locks.WaitCycle s := by
  obtain ⟨s, hs, hr⟩ := (represents_encode P).reach_back (lockOrigin_injective k) wf hσ
  refine ⟨s, hs, hr, Locks.stuck_waitCycle wf bal hs ?_⟩
  exact (stuck_iff (lockOrigin_injective k) wf hr).mpr hstuck

end Laws

/-! ## Finished readiness -/

/-- A state with only tokens has no step. -/
theorem TokensOnly.terminal {σ : Scoped.State} (h : TokensOnly σ) : Scoped.system.Terminal σ := by
  intro a σ' hstep
  cases hstep with
  | silent id body env frame =>
    obtain ⟨_, _, _, _, _, heq⟩ := h (.silent id body env) (by
      simp [Scoped.State.merge, Scoped.State.pending])
    cases heq
  | communicate out inp subject payload receiver left right sender recipient frame compatible =>
    obtain ⟨_, _, _, _, _, heq⟩ := h (.input inp receiver right recipient) (by
      simp [Scoped.State.merge, Scoped.State.pending])
    cases heq

section Finished

variable {L Θ : Type*} [DecidableEq L] [Fintype L] [Fintype Θ] {ch : L → Origin}
  {P : Θ → List (Locks.Op L)}

/-- In a final state of a `Balanced` system every lock is free, so its token stays
active. With a lock, the encoded state is blocked, not finished. -/
theorem final_blocked [Nonempty L] (bal : Locks.Balanced P) {s : Locks.State L Θ}
    {σ : Scoped.State} (hr : Represents ch P s σ) (hfinal : Locks.Final s) :
    σ.readiness = .blocked := by
  have honly := (final_iff hr).mp hfinal
  obtain ⟨htr, thr, tok, hσ, -, htok⟩ := hr
  rw [Scoped.State.readiness_blocked]
  refine ⟨fun hzero => ?_, honly.terminal⟩
  obtain ⟨l⟩ := ‹Nonempty L›
  have hfree : s.holder l = none := by
    cases hh : s.holder l with
    | none => rfl
    | some j => exact absurd hh (htr.not_holder_of_finished bal (hfinal j) l)
  have hrep := htok l
  rw [hfree] at hrep
  obtain ⟨c, hc, -⟩ := hrep
  have hmem : c ∈ σ.active := by
    rw [hσ]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_sum.mpr
      ⟨l, Finset.mem_univ l, hc ▸ Multiset.mem_singleton_self c⟩))
  rw [hzero] at hmem
  cases hmem

/-- A final state in which every lock is held has an empty encoding: it reads as
finished. -/
theorem finished_of_final_held {s : Locks.State L Θ} {σ : Scoped.State}
    (hr : Represents ch P s σ) (hfinal : Locks.Final s) (hheld : ∀ l, s.holder l ≠ none) :
    σ.readiness = .finished := by
  obtain ⟨-, thr, tok, hσ, hthr, htok⟩ := hr
  rw [Scoped.State.readiness_finished, hσ]
  have hthreads : ∀ i, thr i = 0 := fun i => by
    obtain ⟨n, chan, env, t, p, -, hm⟩ := hthr i
    rw [← hm, hfinal i]
    rfl
  have htokens : ∀ l, tok l = 0 := fun l => by
    have hrep := htok l
    cases hh : s.holder l with
    | none => exact absurd hh (hheld l)
    | some j =>
      rw [hh] at hrep
      exact hrep
  simp [hthreads, htokens]

end Finished

/-- Under finished readiness, no encoded `WF` and `Balanced` system with a lock is
deadlock free: every terminal state keeps an active closure. Both premises are
needed. A leaked guard keeps its lock and consumes its token, so the final state
can be empty and read as finished (`EncodingExamples.leaked_guard_reads_finished`).
With no lock, a final state has no token and reads as finished
(`EncodingExamples.lockless_reads_finished`). -/
theorem encode_not_deadlockFree_finished {k m : ℕ} {P : Fin m → List (Locks.Op (Fin k))}
    [NeZero k] (wf : Locks.WF P) (bal : Locks.Balanced P) :
    ¬DeadlockFree Scoped.system finished (expose (encode P) Fin.elim0) := by
  intro hdf
  obtain ⟨z, hz, hterm⟩ := (Locks.mustComplete (Locks.root P)).hasCompletion
  obtain ⟨σ, hσ, hr⟩ := (represents_encode P).reach hz
  have hterm' : Scoped.system.Terminal σ := by
    have := ((bisimulation (lockOrigin_injective k) wf).terminal_iff hr).mp
      ((LTS.relabel_terminal_iff Locks.system (fun _ => ()) z).mpr hterm)
    exact (LTS.relabel_terminal_iff Scoped.system (fun _ => ()) σ).mp this
  have hfin : σ.readiness = .finished := hdf hσ hterm'
  by_cases hfinal : Locks.Final z
  · rw [final_blocked bal hr hfinal] at hfin
    cases hfin
  · have hstuck := (stuck_iff (lockOrigin_injective k) wf hr).mp ⟨hterm, hfinal⟩
    rw [(stuck_iff_blocked σ).mp hstuck |>.1] at hfin
    cases hfin

/-! ## Renaming and substitution -/

private theorem process_rename_eq_zero {names : Origin ≃ Origin} {n : ℕ}
    {p : Scoped.Process n} : p.rename names = .zero ↔ p = .zero := by
  cases p <;> simp [Scoped.Process.rename]

/-- Origin renaming preserves and reflects `TokensOnly`. -/
theorem tokensOnly_rename_iff (names : Origin ≃ Origin) (σ : Scoped.State) :
    TokensOnly (σ.rename names) ↔ TokensOnly σ := by
  constructor
  · intro h c hc
    obtain ⟨n, id, a, b, env, heq⟩ := h (c.rename names)
      (Multiset.mem_map.mpr ⟨c, hc, rfl⟩)
    cases c with
    | silent => cases heq
    | input => cases heq
    | output id' a' b' body env' =>
      simp only [Closure.rename, Closure.output.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, hbody, -⟩ := heq
      exact ⟨_, id', a', b', env', by rw [process_rename_eq_zero.mp (eq_of_heq hbody)]⟩
  · intro h c hc
    obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.mp hc
    obtain ⟨n, id, a, b, env, rfl⟩ := h c' hc'
    exact ⟨n, id, a, b, env.rename names, rfl⟩

/-- Origin renaming preserves and reflects deadlock freedom under `TokensOnly`. -/
theorem deadlockFree_rename_iff (names : Origin ≃ Origin) (σ : Scoped.State) :
    DeadlockFree Scoped.system TokensOnly (σ.rename names) ↔
      DeadlockFree Scoped.system TokensOnly σ :=
  (bisimulation_deadlockFree_iff (Scoped.rename_bisimulation names)
    (fun p _ hq _ => hq ▸ (tokensOnly_rename_iff names p).symm) rfl).symm

private theorem corresponds_token {c d : Closure} (h : Scoped.Closure.Corresponds c d)
    (hc : ∃ (n : ℕ) (id : Scoped.OutputId) (a b : Fin n) (env : Environment n),
      c = .output id a b .zero env) :
    ∃ (n : ℕ) (id : Scoped.OutputId) (a b : Fin n) (env : Environment n),
      d = .output id a b .zero env := by
  obtain ⟨n, id, a, b, env, rfl⟩ := hc
  cases h with
  | output id subject payload body =>
    cases body
    exact ⟨_, id, _, _, _, rfl⟩

/-- The structural substitution relation preserves and reflects `TokensOnly`. -/
theorem tokensOnly_corresponds_iff {left right : Scoped.State}
    (related : Scoped.State.Corresponds left right) : TokensOnly left ↔ TokensOnly right := by
  constructor
  · intro h c hc
    have flipped := Multiset.rel_flip.mpr related.1
    obtain ⟨d, hd, hdc⟩ := Multiset.exists_mem_of_rel_of_mem flipped hc
    exact corresponds_token hdc (h d hd)
  · intro h c hc
    obtain ⟨d, hd, hcd⟩ := Multiset.exists_mem_of_rel_of_mem related.1 hc
    have symm : Scoped.Closure.Corresponds d c := by
      cases hcd with
      | silent id body => exact .silent id body.symm
      | output id subject payload body => exact .output id subject.symm payload.symm body.symm
      | input id subject body => exact .input id subject.symm fun value => (body value).symm
    exact corresponds_token symm (h d hd)

/-- The structural substitution relation preserves and reflects deadlock freedom under
`TokensOnly`. -/
theorem deadlockFree_corresponds_iff {left right : Scoped.State}
    (related : Scoped.State.Corresponds left right) :
    DeadlockFree Scoped.system TokensOnly left ↔ DeadlockFree Scoped.system TokensOnly right :=
  bisimulation_deadlockFree_iff Scoped.substitution_bisimulation
    (fun _ _ h _ => tokensOnly_corresponds_iff h) related

/-- The transport holds for every renaming of the lock channels. -/
theorem deadlockFree_encode_rename_iff {k m : ℕ} {P : Fin m → List (Locks.Op (Fin k))}
    (wf : Locks.WF P) (names : Origin ≃ Origin) :
    DeadlockFree Locks.system Locks.Final (Locks.root P) ↔
      DeadlockFree Scoped.system TokensOnly ((expose (encode P) Fin.elim0).rename names) :=
  (deadlockFree_encode_iff wf).trans (deadlockFree_rename_iff names _).symm

end Minerva.Process.Deadlock.Encoding

/-- info: 'Minerva.Process.Deadlock.Encoding.Represents.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.Represents.reach

/-- info: 'Minerva.Process.Deadlock.Encoding.Represents.reach_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.Represents.reach_back

/-- info: 'Minerva.Process.Deadlock.Encoding.lockOrigin_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.lockOrigin_injective

/-- info: 'Minerva.Process.Deadlock.Encoding.encode_deadlockFree_of_ordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.encode_deadlockFree_of_ordered

/-- info: 'Minerva.Process.Deadlock.Encoding.encode_deadlockFree_iff_no_waitCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.encode_deadlockFree_iff_no_waitCycle

/-- info: 'Minerva.Process.Deadlock.Encoding.encode_stuck_waitCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.encode_stuck_waitCycle

/-- info: 'Minerva.Process.Deadlock.Encoding.TokensOnly.terminal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.TokensOnly.terminal

/-- info: 'Minerva.Process.Deadlock.Encoding.final_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.final_blocked

/-- info: 'Minerva.Process.Deadlock.Encoding.finished_of_final_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.finished_of_final_held

/-- info: 'Minerva.Process.Deadlock.Encoding.encode_not_deadlockFree_finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.encode_not_deadlockFree_finished

/-- info: 'Minerva.Process.Deadlock.Encoding.tokensOnly_rename_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.tokensOnly_rename_iff

/-- info: 'Minerva.Process.Deadlock.Encoding.deadlockFree_rename_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.deadlockFree_rename_iff

/-- info: 'Minerva.Process.Deadlock.Encoding.tokensOnly_corresponds_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.tokensOnly_corresponds_iff

/-- info: 'Minerva.Process.Deadlock.Encoding.deadlockFree_corresponds_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.deadlockFree_corresponds_iff

/-- info: 'Minerva.Process.Deadlock.Encoding.deadlockFree_encode_rename_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.deadlockFree_encode_rename_iff

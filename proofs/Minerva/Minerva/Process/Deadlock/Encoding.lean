import Minerva.Process.Deadlock.Locks
import Minerva.Process.Deadlock.Relabel
import Minerva.Process.Scoped.Offers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Abel

/-!
# Lock programs as scoped processes

A lock is a channel. A free lock is a pending output of one token on its channel.
`acquire l` is an input on `l`. `release l` is a silent step that puts the token
back in parallel and continues, so a release never waits for a partner. A system
is the restriction of every lock name over one token per lock and one process per
thread. The fragment has no replication: the releasing thread supplies the token
again.

Exposure allocates restrictions without a step, so the encoded root is related to
`Locks.root` directly. The step labels differ (threads against occurrences), so
the bisimulation compares the systems with erased labels. The encoding does not
record the holder of a lock: a silent release is always enabled. The relation
therefore carries `Locks.Tracks`, and the backward direction needs `WF`.

The final designation is `TokensOnly`: every active closure is a pending output
with no continuation. `finished` readiness cannot be the designation, because the
tokens of a finished system stay active. A stuck state under `TokensOnly` is
exactly a blocked state that is not `TokensOnly`.

These are theorems about two models. They make no claim about a Rust source
program.
-/

namespace Minerva.Process.Deadlock.Encoding

open MinervaOrder.Spine
open Minerva.Process.Scoped (Closure Environment Origin expose)

variable {L Θ : Type*}

/-! ## The encoding -/

/-- The process of a remaining thread program. Lock `l` is the free name `chan l`.
Prefix identities come from the thread `t` and the position `p`. -/
def thread : {n : ℕ} → (L → Fin n) → ℕ → ℕ → List (Locks.Op L) → Scoped.Process n
  | _, _, _, _, [] => .zero
  | _, chan, t, p, .acquire l :: rest =>
      .input ⟨Nat.pair t p⟩ (chan l) (thread (Fin.succ ∘ chan) t (p + 1) rest)
  | _, chan, t, p, .release l :: rest =>
      .silent ⟨Nat.pair t p⟩
        (.parallel (.output ⟨2 * Nat.pair t p + 1⟩ (chan l) (chan l) .zero)
          (thread chan t (p + 1) rest))

/-- The parallel composition of a list of processes. -/
def parallelAll {n : ℕ} : List (Scoped.Process n) → Scoped.Process n
  | [] => .zero
  | p :: ps => .parallel p (parallelAll ps)

/-- The restriction of the lock names `0, ..., k - 1`. The innermost binder is the last
lock. -/
def restrictLocks : (k : ℕ) → Scoped.Process k → Scoped.Process 0
  | 0, p => p
  | k + 1, p => restrictLocks k (.restrict ⟨k⟩ p)

/-- The origin of lock `l`. -/
def lockOrigin {k : ℕ} (l : Fin k) : Origin :=
  ⟨l.val⟩

/-- A lock system as one closed process: every lock name restricted over one token per
lock and one process per thread. -/
def encode {k m : ℕ} (P : Fin m → List (Locks.Op (Fin k))) : Scoped.Process 0 :=
  restrictLocks k (.parallel
    (parallelAll ((List.finRange k).map fun l => .output ⟨2 * l.val⟩ l.rev l.rev .zero))
    (parallelAll ((List.finRange m).map fun i => thread Fin.rev i.val 0 (P i))))

/-! ## The state relation -/

/-- `m` is the active part of an exposed thread with remaining program `w`. -/
def ThreadRep (ch : L → Origin) (w : List (Locks.Op L)) (m : Multiset Closure) : Prop :=
  ∃ (n : ℕ) (chan : L → Fin n) (env : Environment n) (t p : ℕ),
    (∀ l, env (chan l) = ch l) ∧ (expose (thread chan t p w) env).active = m

/-- A pending output on the channel of `l`, with no continuation. -/
def Token (ch : L → Origin) (l : L) (c : Closure) : Prop :=
  ∃ (n : ℕ) (id : Scoped.OutputId) (a b : Fin n) (env : Environment n),
    c = .output id a b .zero env ∧ env a = ch l

/-- A free lock has exactly one token; a held lock has none. -/
def TokenRep (ch : L → Origin) (l : L) : Option Θ → Multiset Closure → Prop
  | none, m => ∃ c, m = {c} ∧ Token ch l c
  | some _, m => m = 0

/-- The designation of encoded systems: only pending outputs with no continuation remain. -/
def TokensOnly (σ : Scoped.State) : Prop :=
  ∀ c ∈ σ.active, ∃ (n : ℕ) (id : Scoped.OutputId) (a b : Fin n) (env : Environment n),
    c = .output id a b .zero env

section Relation

variable [DecidableEq L] [Fintype L] [Fintype Θ]

/-- A scoped state represents a lock state reached from the programs `P`: the active
closures are one exposed thread per program and one token per free lock. -/
def Represents (ch : L → Origin) (P : Θ → List (Locks.Op L)) (s : Locks.State L Θ)
    (σ : Scoped.State) : Prop :=
  Locks.Tracks P s ∧ ∃ (thr : Θ → Multiset Closure) (tok : L → Multiset Closure),
    σ.active = ∑ i, thr i + ∑ l, tok l ∧ (∀ i, ThreadRep ch (s.program i) (thr i)) ∧
      ∀ l, TokenRep ch l (s.holder l) (tok l)

end Relation

/-! ## Local facts -/

private theorem expose_thread_nil {n : ℕ} (chan : L → Fin n) (t p : ℕ) (env : Environment n) :
    (expose (thread chan t p []) env).active = 0 :=
  rfl

private theorem expose_thread_acquire {n : ℕ} (chan : L → Fin n) (t p : ℕ) (l : L)
    (rest : List (Locks.Op L)) (env : Environment n) :
    (expose (thread chan t p (.acquire l :: rest)) env).active =
      {.input ⟨Nat.pair t p⟩ (chan l) (thread (Fin.succ ∘ chan) t (p + 1) rest) env} :=
  rfl

private theorem expose_thread_release {n : ℕ} (chan : L → Fin n) (t p : ℕ) (l : L)
    (rest : List (Locks.Op L)) (env : Environment n) :
    (expose (thread chan t p (.release l :: rest)) env).active =
      {.silent ⟨Nat.pair t p⟩
        (.parallel (.output ⟨2 * Nat.pair t p + 1⟩ (chan l) (chan l) .zero)
          (thread chan t (p + 1) rest)) env} :=
  rfl

private theorem sum_update {ι α : Type*} [DecidableEq ι] [Fintype ι] (f : ι → Multiset α)
    (i : ι) (b : Multiset α) :
    ∑ j, Function.update f i b j = b + ∑ j, Function.update f i 0 j := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sum_update_of_mem (Finset.mem_univ i),
    zero_add]

private theorem sum_split {ι α : Type*} [DecidableEq ι] [Fintype ι] (f : ι → Multiset α)
    (i : ι) : ∑ j, f j = f i + ∑ j, Function.update f i 0 j := by
  conv_lhs => rw [← Function.update_eq_self i f]
  exact sum_update f i (f i)

private theorem token_output {ch : L → Origin} {l : L} {c : Closure} (h : Token ch l c) :
    ∃ (n : ℕ) (id : Scoped.OutputId) (a b : Fin n) (env : Environment n),
      c = .output id a b .zero env := by
  obtain ⟨n, id, a, b, env, rfl, -⟩ := h
  exact ⟨n, id, a, b, env, rfl⟩

private theorem mem_tokens {ch : L → Origin} {holder : L → Option Θ} [Fintype L]
    {tok : L → Multiset Closure} (htok : ∀ l, TokenRep ch l (holder l) (tok l)) {c : Closure}
    (hc : c ∈ ∑ l, tok l) : ∃ l, holder l = none ∧ tok l = {c} ∧ Token ch l c := by
  obtain ⟨l, -, hl⟩ := Multiset.mem_sum.mp hc
  have hrep := htok l
  cases hh : holder l with
  | none =>
    rw [hh] at hrep
    obtain ⟨c', hm, hc'⟩ := hrep
    rw [hm, Multiset.mem_singleton] at hl
    subst hl
    exact ⟨l, hh, hm, hc'⟩
  | some j =>
    rw [hh] at hrep
    change tok l = 0 at hrep
    rw [hrep] at hl
    cases hl

private theorem not_mem_tokens_silent {ch : L → Origin} {holder : L → Option Θ} [Fintype L]
    {tok : L → Multiset Closure} (htok : ∀ l, TokenRep ch l (holder l) (tok l)) {n : ℕ}
    {id : Scoped.SilentId} {body : Scoped.Process n} {env : Environment n} :
    Closure.silent id body env ∉ ∑ l, tok l := by
  intro hc
  obtain ⟨l, -, -, htoken⟩ := mem_tokens htok hc
  obtain ⟨_, _, _, _, _, h⟩ := token_output htoken
  cases h

private theorem not_mem_tokens_input {ch : L → Origin} {holder : L → Option Θ} [Fintype L]
    {tok : L → Multiset Closure} (htok : ∀ l, TokenRep ch l (holder l) (tok l)) {n : ℕ}
    {id : Scoped.InputId} {a : Fin n} {body : Scoped.Process (n + 1)} {env : Environment n} :
    Closure.input id a body env ∉ ∑ l, tok l := by
  intro hc
  obtain ⟨l, -, -, htoken⟩ := mem_tokens htok hc
  obtain ⟨_, _, _, _, _, h⟩ := token_output htoken
  cases h

private theorem not_mem_threads_output {ch : L → Origin} {program : Θ → List (Locks.Op L)}
    [Fintype Θ] {thr : Θ → Multiset Closure} (hthr : ∀ i, ThreadRep ch (program i) (thr i))
    {n : ℕ} {id : Scoped.OutputId} {a b : Fin n} {body : Scoped.Process n}
    {env : Environment n} : Closure.output id a b body env ∉ ∑ i, thr i := by
  intro hc
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hc
  obtain ⟨n', chan, env', t, p, -, hm⟩ := hthr i
  rw [← hm] at hi
  cases hprog : program i with
  | nil => rw [hprog] at hi; cases hi
  | cons op rest =>
    rw [hprog] at hi
    cases op with
    | acquire l => rw [expose_thread_acquire, Multiset.mem_singleton] at hi; cases hi
    | release l => rw [expose_thread_release, Multiset.mem_singleton] at hi; cases hi

private theorem threads_update [DecidableEq Θ] {ch : L → Origin}
    {program : Θ → List (Locks.Op L)} {thr : Θ → Multiset Closure}
    (hthr : ∀ j, ThreadRep ch (program j) (thr j)) (i : Θ) {w : List (Locks.Op L)}
    {m : Multiset Closure} (hm : ThreadRep ch w m) :
    ∀ j, ThreadRep ch (Function.update program i w j) (Function.update thr i m j) := by
  intro j
  by_cases hj : j = i
  · subst hj
    simpa using hm
  · simpa [Function.update_of_ne hj] using hthr j

private theorem tokens_update [DecidableEq L] {ch : L → Origin} {holder : L → Option Θ}
    {tok : L → Multiset Closure} (htok : ∀ l, TokenRep ch l (holder l) (tok l)) (l : L)
    {h : Option Θ} {m : Multiset Closure} (hm : TokenRep ch l h m) :
    ∀ l', TokenRep ch l' (Function.update holder l h l') (Function.update tok l m l') := by
  intro l'
  by_cases hl : l' = l
  · subst hl
    simpa using hm
  · simpa [Function.update_of_ne hl] using htok l'

/-- A thread after one more operation, received name `value` in scope. -/
private theorem threadRep_succ {ch : L → Origin} {n : ℕ} {chan : L → Fin n} {env : Environment n}
    (hchan : ∀ l, env (chan l) = ch l) (t p : ℕ) (rest : List (Locks.Op L)) (value : Origin) :
    ThreadRep ch rest
      (expose (thread (Fin.succ ∘ chan) t (p + 1) rest) (env.extend value)).active :=
  ⟨n + 1, Fin.succ ∘ chan, env.extend value, t, p + 1, fun l => hchan l, rfl⟩

/-! ## Designation -/

section Designation

variable [DecidableEq L] [Fintype L] [Fintype Θ] {ch : L → Origin} {P : Θ → List (Locks.Op L)}
  {s : Locks.State L Θ} {σ : Scoped.State}

/-- Related states agree on the designations: a lock state is final exactly when only
tokens remain. -/
theorem final_iff (hr : Represents ch P s σ) : Locks.Final s ↔ TokensOnly σ := by
  obtain ⟨-, thr, tok, hσ, hthr, htok⟩ := hr
  constructor
  · intro hfinal c hc
    rw [hσ] at hc
    rcases Multiset.mem_add.mp hc with hc | hc
    · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hc
      obtain ⟨n, chan, env, t, p, -, hm⟩ := hthr i
      rw [← hm, hfinal i, expose_thread_nil] at hi
      cases hi
    · obtain ⟨l, -, -, htoken⟩ := mem_tokens htok hc
      exact token_output htoken
  · intro honly i
    obtain ⟨n, chan, env, t, p, -, hm⟩ := hthr i
    have hsub : ∀ c ∈ thr i, c ∈ σ.active := fun c hc => by
      rw [hσ]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hc⟩))
    cases hprog : s.program i with
    | nil => rfl
    | cons op rest =>
      exfalso
      rw [hprog] at hm
      cases op with
      | acquire l =>
        rw [expose_thread_acquire] at hm
        obtain ⟨_, _, _, _, _, h⟩ := honly _ (hsub _ (hm ▸ Multiset.mem_singleton_self _))
        cases h
      | release l =>
        rw [expose_thread_release] at hm
        obtain ⟨_, _, _, _, _, h⟩ := honly _ (hsub _ (hm ▸ Multiset.mem_singleton_self _))
        cases h

end Designation

/-- A state is stuck under `TokensOnly` exactly when it is blocked and not `TokensOnly`.
So a stuck state is blocked, and a blocked state is stuck or holds only tokens. -/
theorem stuck_iff_blocked (σ : Scoped.State) :
    Stuck Scoped.system TokensOnly σ ↔ σ.readiness = .blocked ∧ ¬TokensOnly σ := by
  rw [Scoped.State.readiness_blocked, Stuck]
  constructor
  · rintro ⟨hterm, hnot⟩
    refine ⟨⟨fun hzero => hnot fun c hc => ?_, hterm⟩, hnot⟩
    rw [hzero] at hc
    cases hc
  · rintro ⟨⟨-, hterm⟩, hnot⟩
    exact ⟨hterm, hnot⟩

/-! ## Step correspondence -/

private theorem sum_one {ι α : Type*} [DecidableEq ι] [Fintype ι] {f : ι → Multiset α} {i : ι}
    {x : α} (hf : f i = {x}) (W : Multiset α) :
    ∑ j, f j + W = x ::ₘ (∑ j, Function.update f i 0 j + W) := by
  rw [sum_split f i, hf, Multiset.singleton_add, Multiset.cons_add]

private theorem sum_two {ι κ α : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {f : ι → Multiset α} {g : κ → Multiset α} {i : ι} {l : κ} {x y : α} (hf : f i = {y})
    (hg : g l = {x}) :
    ∑ j, f j + ∑ j, g j =
      x ::ₘ y ::ₘ (∑ j, Function.update f i 0 j + ∑ j, Function.update g l 0 j) := by
  rw [sum_split f i, sum_split g l, hf, hg, Multiset.singleton_add, Multiset.singleton_add,
    Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]

section Steps

variable [DecidableEq L] [DecidableEq Θ] [Fintype L] [Fintype Θ] {ch : L → Origin}
  {P : Θ → List (Locks.Op L)}

/-- Every lock step has a scoped step between related states. No premise on programs. -/
theorem Represents.forward {s s' : Locks.State L Θ} {σ : Scoped.State} {i : Θ}
    (hr : Represents ch P s σ) (h : Locks.system.step s i s') :
    ∃ a σ', Scoped.system.step σ a σ' ∧ Represents ch P s' σ' := by
  obtain ⟨htr, thr, tok, hσ, hthr, htok⟩ := hr
  have htr' := htr.step h
  obtain ⟨n, chan, env, t, p, hchan, hm⟩ := hthr i
  rcases Locks.fire_eq_some_iff.mp h with
    ⟨l, rest, hprog, hfree, rfl⟩ | ⟨l, rest, hprog, hheld, rfl⟩
  · rw [hprog, expose_thread_acquire] at hm
    have hrep := htok l
    rw [hfree] at hrep
    obtain ⟨c, hc, n', id, a, b, envT, rfl, ha⟩ := hrep
    let next := thread (Fin.succ ∘ chan) t (p + 1) rest
    let frame : Scoped.State :=
      ⟨∑ j, Function.update thr i 0 j + ∑ j, Function.update tok l 0 j, σ.allocated⟩
    have hσeq : σ = ((Scoped.State.pending (.output id a b .zero envT)).merge
        (Scoped.State.pending (.input ⟨Nat.pair t p⟩ (chan l) next env))).merge frame := by
      cases σ with
      | mk active allocated =>
        simp only [Scoped.State.merge, Scoped.State.pending, frame] at hσ ⊢
        rw [hσ, sum_two hm.symm hc]
        simp [Multiset.singleton_add, next]
    refine ⟨.communicate id ⟨Nat.pair t p⟩,
      ((expose .zero envT).merge (expose next (env.extend (envT b)))).merge frame, ?_, ?_⟩
    · rw [hσeq]
      exact Scoped.Step.communicate id ⟨Nat.pair t p⟩ a b (chan l) .zero next envT env frame
        (ha.trans (hchan l).symm)
    · refine ⟨htr', Function.update thr i (expose next (env.extend (envT b))).active,
        Function.update tok l 0, ?_, threads_update hthr i (threadRep_succ hchan t p rest _),
        tokens_update htok l rfl⟩
      rw [sum_update thr i]
      simp only [Scoped.State.merge, frame, expose, zero_add, add_assoc]
  · rw [hprog, expose_thread_release] at hm
    have hrep := htok l
    rw [hheld] at hrep
    change tok l = 0 at hrep
    have htok' : Function.update tok l 0 = tok := by
      rw [← hrep]
      exact Function.update_eq_self l tok
    let body : Scoped.Process n :=
      .parallel (.output ⟨2 * Nat.pair t p + 1⟩ (chan l) (chan l) .zero)
        (thread chan t (p + 1) rest)
    let frame : Scoped.State := ⟨∑ j, Function.update thr i 0 j + ∑ j, tok j, σ.allocated⟩
    have hσeq : σ = (Scoped.State.pending (.silent ⟨Nat.pair t p⟩ body env)).merge frame := by
      cases σ with
      | mk active allocated =>
        simp only [Scoped.State.merge, Scoped.State.pending, frame] at hσ ⊢
        rw [hσ, sum_one hm.symm]
        simp [Multiset.singleton_add, body]
    refine ⟨.silent ⟨Nat.pair t p⟩, (expose body env).merge frame, ?_, ?_⟩
    · rw [hσeq]
      exact Scoped.Step.silent ⟨Nat.pair t p⟩ body env frame
    · refine ⟨htr', Function.update thr i (expose (thread chan t (p + 1) rest) env).active,
        Function.update tok l {.output ⟨2 * Nat.pair t p + 1⟩ (chan l) (chan l) .zero env}, ?_,
        threads_update hthr i ⟨n, chan, env, t, p + 1, hchan, rfl⟩,
        tokens_update htok l ⟨_, rfl, n, _, chan l, chan l, env, rfl, hchan l⟩⟩
      rw [sum_update thr i, sum_update tok l, htok']
      simp only [Scoped.State.merge, frame, body, expose, Scoped.State.pending]
      abel

/-- Under `WF`, every scoped step between related states is one lock step. -/
theorem Represents.backward (hch : Function.Injective ch) (wf : Locks.WF P)
    {s : Locks.State L Θ} {σ σ' : Scoped.State} {a : Scoped.Action}
    (hr : Represents ch P s σ) (h : Scoped.system.step σ a σ') :
    ∃ i s', Locks.system.step s i s' ∧ Represents ch P s' σ' := by
  obtain ⟨htr, thr, tok, hσ, hthr, htok⟩ := hr
  cases h with
  | silent id body env frame =>
    have hσ' : Closure.silent id body env ::ₘ frame.active = ∑ j, thr j + ∑ l, tok l := by
      rw [← hσ]
      simp [Scoped.State.merge, Scoped.State.pending, Multiset.singleton_add]
    have hmem : Closure.silent id body env ∈ ∑ j, thr j := by
      have : Closure.silent id body env ∈ ∑ j, thr j + ∑ l, tok l := by
        rw [← hσ']
        exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_add.mp this with h | h
      · exact h
      · exact absurd h (not_mem_tokens_silent htok)
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hmem
    obtain ⟨n', chan, env', t, p, hchan, hm⟩ := hthr i
    cases hprog : s.program i with
    | nil =>
      rw [hprog, expose_thread_nil] at hm
      rw [← hm] at hi
      cases hi
    | cons op rest =>
      rw [hprog] at hm
      cases op with
      | acquire l =>
        rw [expose_thread_acquire] at hm
        rw [← hm, Multiset.mem_singleton] at hi
        cases hi
      | release l =>
        rw [expose_thread_release] at hm
        rw [← hm, Multiset.mem_singleton] at hi
        have hframe := hσ'
        rw [sum_one hm.symm, hi] at hframe
        replace hframe := (Multiset.cons_inj_right _).mp hframe
        cases hi
        obtain ⟨u, hP, hH⟩ := htr i
        rw [hprog] at hP
        have hheld : s.holder l = some i := (hH l).mpr (wf i u l rest hP)
        have hrep := htok l
        rw [hheld] at hrep
        change tok l = 0 at hrep
        have htok' : Function.update tok l 0 = tok := by
          rw [← hrep]
          exact Function.update_eq_self l tok
        have hfire : Locks.fire s i =
            some ⟨Function.update s.program i rest, Function.update s.holder l none⟩ :=
          Locks.fire_eq_some_iff.mpr (Or.inr ⟨l, rest, hprog, hheld, rfl⟩)
        refine ⟨i, _, hfire, htr.step hfire,
          Function.update thr i (expose (thread chan t (p + 1) rest) env).active,
          Function.update tok l {.output ⟨2 * Nat.pair t p + 1⟩ (chan l) (chan l) .zero env}, ?_,
          threads_update hthr i ⟨_, chan, env, t, p + 1, hchan, rfl⟩,
          tokens_update htok l ⟨_, rfl, _, _, chan l, chan l, env, rfl, hchan l⟩⟩
        rw [sum_update thr i, sum_update tok l, htok']
        simp only [Scoped.State.merge, hframe, expose, Scoped.State.pending]
        abel
  | communicate out inp subject payload receiver left right sender recipient frame compatible =>
    have hσ' : Closure.output out subject payload left sender ::ₘ
        Closure.input inp receiver right recipient ::ₘ frame.active =
          ∑ j, thr j + ∑ l, tok l := by
      rw [← hσ]
      simp [Scoped.State.merge, Scoped.State.pending, Multiset.singleton_add]
    have hout : Closure.output out subject payload left sender ∈ ∑ l, tok l := by
      have : Closure.output out subject payload left sender ∈ ∑ j, thr j + ∑ l, tok l := by
        rw [← hσ']
        exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_add.mp this with h | h
      · exact absurd h (not_mem_threads_output hthr)
      · exact h
    have hin : Closure.input inp receiver right recipient ∈ ∑ j, thr j := by
      have : Closure.input inp receiver right recipient ∈ ∑ j, thr j + ∑ l, tok l := by
        rw [← hσ']
        exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      rcases Multiset.mem_add.mp this with h | h
      · exact h
      · exact absurd h (not_mem_tokens_input htok)
    obtain ⟨l, hfree, htokl, htoken⟩ := mem_tokens htok hout
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hin
    obtain ⟨n', chan, env', t, p, hchan, hm⟩ := hthr i
    cases hprog : s.program i with
    | nil =>
      rw [hprog, expose_thread_nil] at hm
      rw [← hm] at hi
      cases hi
    | cons op rest =>
      rw [hprog] at hm
      cases op with
      | release l' =>
        rw [expose_thread_release] at hm
        rw [← hm, Multiset.mem_singleton] at hi
        cases hi
      | acquire l' =>
        rw [expose_thread_acquire] at hm
        rw [← hm, Multiset.mem_singleton] at hi
        have hframe := hσ'
        rw [sum_two hm.symm htokl, hi] at hframe
        replace hframe := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hframe)
        obtain ⟨_, _, _, _, _, htokeq, hsub⟩ := htoken
        cases htokeq
        cases hi
        have hll : l' = l := hch ((hchan l').symm.trans (compatible.symm.trans hsub))
        subst hll
        have hfire : Locks.fire s i =
            some ⟨Function.update s.program i rest, Function.update s.holder l' (some i)⟩ :=
          Locks.fire_eq_some_iff.mpr (Or.inl ⟨l', rest, hprog, hfree, rfl⟩)
        refine ⟨i, _, hfire, htr.step hfire,
          Function.update thr i
            (expose (thread (Fin.succ ∘ chan) t (p + 1) rest)
              (recipient.extend (sender payload))).active,
          Function.update tok l' 0, ?_, threads_update hthr i (threadRep_succ hchan t p rest _),
          tokens_update htok l' rfl⟩
        rw [sum_update thr i]
        simp only [Scoped.State.merge, hframe, expose, zero_add, add_assoc]

end Steps


/-! ## Transport -/

section Transport

variable [DecidableEq L] [DecidableEq Θ] [Fintype L] [Fintype Θ] {ch : L → Origin}
  {P : Θ → List (Locks.Op L)}

/-- With labels erased, `Represents` is a bisimulation for `WF` programs and injective
channels. -/
theorem bisimulation (hch : Function.Injective ch) (wf : Locks.WF P) :
    Bisimulation (Locks.system.relabel fun _ : Θ => ())
      (Scoped.system.relabel fun _ : Scoped.Action => ()) (Represents ch P) := by
  constructor
  · rintro s σ hr _ s' ⟨i, h, -⟩
    obtain ⟨a, σ', hσ, hr'⟩ := hr.forward h
    exact ⟨σ', ⟨a, hσ, rfl⟩, hr'⟩
  · rintro σ s hr _ σ' ⟨a, h, -⟩
    obtain ⟨i, s', hs, hr'⟩ := Represents.backward hch wf hr h
    exact ⟨s', ⟨i, hs, rfl⟩, hr'⟩

/-- Related states are stuck together. -/
theorem stuck_iff (hch : Function.Injective ch) (wf : Locks.WF P) {s : Locks.State L Θ}
    {σ : Scoped.State} (hr : Represents ch P s σ) :
    Stuck Locks.system Locks.Final s ↔ Stuck Scoped.system TokensOnly σ := by
  rw [← relabel_stuck_iff Locks.system (fun _ => ()),
    ← relabel_stuck_iff Scoped.system (fun _ => ())]
  exact bisimulation_stuck_iff (bisimulation hch wf) (fun _ _ h _ => final_iff h) hr

/-- Related states are deadlock free together. -/
theorem deadlockFree_iff (hch : Function.Injective ch) (wf : Locks.WF P)
    {s : Locks.State L Θ} {σ : Scoped.State} (hr : Represents ch P s σ) :
    DeadlockFree Locks.system Locks.Final s ↔ DeadlockFree Scoped.system TokensOnly σ := by
  rw [← relabel_deadlockFree_iff Locks.system (fun _ => ()),
    ← relabel_deadlockFree_iff Scoped.system (fun _ => ())]
  exact bisimulation_deadlockFree_iff (bisimulation hch wf) (fun _ _ h _ => final_iff h) hr

end Transport

/-! ## The encoded root -/

/-- The environment after the lock restrictions: index `j` names lock `rev j`. -/
def lockEnv (k : ℕ) : Environment k :=
  fun j => ⟨j.rev.val⟩

theorem lockEnv_extend (k : ℕ) : (lockEnv k).extend ⟨k⟩ = lockEnv (k + 1) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [lockEnv, Scoped.Environment.extend]
  · simp only [lockEnv, Scoped.Environment.extend, Fin.cases_succ, Fin.val_rev, Fin.val_succ]
    congr 1
    omega

private theorem expose_restrictLocks (k : ℕ) (p : Scoped.Process k) :
    (expose (restrictLocks k p) Fin.elim0).active = (expose p (lockEnv k)).active := by
  induction k with
  | zero =>
    have : (Fin.elim0 : Environment 0) = lockEnv 0 := funext fun j => j.elim0
    rw [this]
    rfl
  | succ k ih =>
    rw [restrictLocks, ih, ← lockEnv_extend]
    rfl

private theorem expose_parallelAll {n : ℕ} (ps : List (Scoped.Process n)) (env : Environment n) :
    (expose (parallelAll ps) env).active = (ps.map fun p => (expose p env).active).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [parallelAll, expose, Scoped.State.merge, List.map_cons, List.sum_cons, ih]

/-- The encoded root represents the lock root. -/
theorem represents_encode {k m : ℕ} (P : Fin m → List (Locks.Op (Fin k))) :
    Represents lockOrigin P (Locks.root P) (expose (encode P) Fin.elim0) := by
  refine ⟨Locks.tracks_root P, fun i => (expose (thread Fin.rev i.val 0 (P i)) (lockEnv k)).active,
    fun l => {.output ⟨2 * l.val⟩ l.rev l.rev .zero (lockEnv k)}, ?_, fun i => ?_, fun l => ?_⟩
  · rw [encode, expose_restrictLocks]
    simp only [expose, Scoped.State.merge, expose_parallelAll, List.map_map, Function.comp_def,
      Scoped.State.pending, ← Fin.sum_univ_def]
    exact add_comm _ _
  · exact ⟨k, Fin.rev, lockEnv k, i.val, 0, fun l => by simp [lockEnv, lockOrigin], rfl⟩
  · exact ⟨_, rfl, k, _, l.rev, l.rev, lockEnv k, rfl, by simp [lockEnv, lockOrigin]⟩

/-- Deadlock freedom of a `WF` lock system is deadlock freedom of its encoding. -/
theorem deadlockFree_encode_iff {k m : ℕ} {P : Fin m → List (Locks.Op (Fin k))}
    (wf : Locks.WF P) :
    DeadlockFree Locks.system Locks.Final (Locks.root P) ↔
      DeadlockFree Scoped.system TokensOnly (expose (encode P) Fin.elim0) :=
  deadlockFree_iff (fun _ _ h => Fin.ext (congrArg Origin.index h)) wf (represents_encode P)

/-- A reachable stuck lock state gives a reachable stuck encoded state, and conversely. -/
theorem stuck_encode_iff {k m : ℕ} {P : Fin m → List (Locks.Op (Fin k))} (wf : Locks.WF P) :
    Locks.system.closure (Stuck Locks.system Locks.Final) (Locks.root P) ↔
      Scoped.system.closure (Stuck Scoped.system TokensOnly) (expose (encode P) Fin.elim0) := by
  rw [← not_iff_not, ← deadlockFree_iff_not_closure_stuck, ← deadlockFree_iff_not_closure_stuck]
  exact deadlockFree_encode_iff wf

end Minerva.Process.Deadlock.Encoding

/-- info: 'Minerva.Process.Deadlock.Encoding.final_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.final_iff

/-- info: 'Minerva.Process.Deadlock.Encoding.stuck_iff_blocked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.stuck_iff_blocked

/-- info: 'Minerva.Process.Deadlock.Encoding.Represents.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.Represents.forward

/-- info: 'Minerva.Process.Deadlock.Encoding.Represents.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.Represents.backward

/-- info: 'Minerva.Process.Deadlock.Encoding.bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.bisimulation

/-- info: 'Minerva.Process.Deadlock.Encoding.stuck_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.stuck_iff

/-- info: 'Minerva.Process.Deadlock.Encoding.deadlockFree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.deadlockFree_iff

/-- info: 'Minerva.Process.Deadlock.Encoding.represents_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.represents_encode

/-- info: 'Minerva.Process.Deadlock.Encoding.deadlockFree_encode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.deadlockFree_encode_iff

/-- info: 'Minerva.Process.Deadlock.Encoding.stuck_encode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.stuck_encode_iff

/-- info: 'Minerva.Process.Deadlock.Encoding.lockEnv_extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.lockEnv_extend

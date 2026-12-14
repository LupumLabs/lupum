import Minerva.Process.Deadlock.TryLocks
import Minerva.Process.Scoped.InputChoice

/-!
# Tree lock scripts with a try as input-choice processes

 N3, the T3 half of O53. `TryLocks` scripts translate into the sibling calculus
`Scoped.InputChoice`. The translation is a one-step strong bisimulation, so deadlock
freedom transports.

## Translation

Each lock `l` has two private channels, free and held, and exactly one token at each
time: an output on the free channel when no thread holds `l`, an output on the held
channel when a thread holds it. A token does not name the holder.

* `acquire l k`: an input on the free channel; its continuation exposes a held token
  and the translation of `k`.
* `release l k`: an input on the held channel; its continuation exposes a free token
  and the translation of `k`.
* `tryLock l y n`: a `choice`. The left guard takes the free token, exposes a held
  token and continues in `y`. The right guard takes the held token, exposes it again
  and continues in `n`.

Exposure is not a reduction, so each lock operation is one reduction. Prefix
identities carry the thread index and the tree position; `mover` reads the thread
back from the input identity. `encode` restricts the `2 * k` channels over one free
token per lock and one process per thread.

## Claims

* `Represents`: `Tracks`, one exposed script per thread, one token per lock on the
  channel of its holder entry, no other closure.
* Forward (`Represents.forward`): each source step (acquire, release, try success, try
  failure, also on a lock the caller holds) is one sibling step by the same thread to
  a related state. No premise on programs.
* Backward (`Represents.backward`): under `WF` and `Channels`, each sibling step from a
  related state is one source step by its mover to a related state. The proof
  exhausts the reductions. A free token meets only an acquire input or a left guard on
  its lock; a held token meets only a release input, which `Tracks` and `WF` give to
  the holder, or a right guard of any thread.
* Race audit (`race_audit`, `race_free`, `race_held`): with injective thread indices,
  thread `i` wins on one side exactly when it wins on the other, to related states. A
  winner of a free token holds the lock on both sides. A try on a held lock fails on
  both sides with the holder map kept, also when the caller holds the lock.
* Bisimulation: `bisimulation_mover` with labels projected to thread indices,
  `bisimulation` with labels erased (as `Encoding.bisimulation`).
* Finality (`final_iff`): `Final` iff `TokensOnly` at every related pair, not only at
  terminal pairs. Terminal, stuck and deadlock free agree at related pairs
  (`terminal_iff`, `stuck_iff`, `deadlockFree_iff`).
* Transport (`deadlockFree_encode_iff`, `stuck_encode_iff`): a `WF` tree lock system is
  deadlock free exactly when its encoding is, through `bisimulation_deadlockFree_iff`.
* Necessity (`SumFreeNoGo`): the sum is necessary for an erased strong bisimulation
  with `TokensOnly`, and it suffices here; for designations that accept residue, a
  uniform lower bound stays a conjecture.

## Excluded shapes

| Shape | Status |
| --- | --- |
| Weak or coupled transport | not claimed; the result is strong only |
| n-ary try, try on a set of locks | not modelled; `choice` is binary |
| Sum-free encoding | impossible under `TokensOnly` (`SumFreeNoGo.w2_no_tokensOnly_encoding`); the uniform bound for residue-tolerant designations stays a conjecture |
| Priority or absence tests | not used; failure needs a present held token |
| Reentrant acquire | not modelled; a re-acquire by the holder blocks on both sides |
| Malformed release (`¬WF`) | backward not claimed; a held token does not name its holder |
| Rust adapter, `std::sync::Mutex::try_lock` | nothing claimed |
| Q321 sum-free no-go over a uniform class | untouched; N5 per-program tables not built |

## Non-claims

These are theorems about two models. The bisimulation does not compare the raw target
labels with source labels; `mover` is a projection to the thread only, and no
projection to the try outcome (success or failure) is claimed. No uniqueness of the target
successor for a given winner is claimed, and nothing about duplicate-free prefix
identities. The theorem transports deadlock freedom; it does not prove any program
with a try deadlock free.
-/

namespace Minerva.Process.Deadlock.TryEncoding

open MinervaOrder.Spine
open Minerva.Process.Scoped (Environment Origin)
open Minerva.Process.Scoped.InputChoice

variable {L Θ : Type*}

/-! ## The translation -/

/-- A token: an output on channel `c` with no continuation. The payload is `c`. -/
def token {n : ℕ} (id : ℕ) (c : Fin n) : Process n :=
  .output ⟨id⟩ c c .zero

/-- The process of a remaining script. Lock `l` has the free channel `free l` and the
held channel `held l`. Thread `t` is at node `p`; the children of node `p` are
`2 * p + 1` and `2 * p + 2`. An acquire takes the free token and exposes a held
token. A release takes the held token and exposes a free token. A try is a sum: the
left guard takes the free token and exposes a held token, the right guard takes the
held token and exposes it again. -/
def thread : {n : ℕ} → (L → Fin n) → (L → Fin n) → ℕ → ℕ → TryLocks.Script L → Process n
  | _, _, _, _, _, .done => .zero
  | _, free, held, t, p, .acquire l k =>
      .input ⟨2 * Nat.pair t p⟩ (free l)
        (.parallel (token (2 * Nat.pair t (2 * p + 1) + 1) (held l).succ)
          (thread (Fin.succ ∘ free) (Fin.succ ∘ held) t (2 * p + 1) k))
  | _, free, held, t, p, .release l k =>
      .input ⟨2 * Nat.pair t p⟩ (held l)
        (.parallel (token (2 * Nat.pair t (2 * p + 1) + 1) (free l).succ)
          (thread (Fin.succ ∘ free) (Fin.succ ∘ held) t (2 * p + 1) k))
  | _, free, held, t, p, .tryLock l y no =>
      .choice ⟨2 * Nat.pair t p⟩ (free l)
          (.parallel (token (2 * Nat.pair t (2 * p + 1) + 1) (held l).succ)
            (thread (Fin.succ ∘ free) (Fin.succ ∘ held) t (2 * p + 1) y))
        ⟨2 * Nat.pair t p + 1⟩ (held l)
          (.parallel (token (2 * Nat.pair t (2 * p + 2) + 1) (held l).succ)
            (thread (Fin.succ ∘ free) (Fin.succ ∘ held) t (2 * p + 2) no))

/-- The thread that moves in a step: the first component of the input identity. A
silent step has no mover; no related state has one. -/
def mover : Scoped.Action → ℕ
  | .silent _ => 0
  | .communicate _ input => (Nat.unpair (input.index / 2)).1

@[simp] theorem mover_left (o : Scoped.OutputId) (t p : ℕ) :
    mover (.communicate o ⟨2 * Nat.pair t p⟩) = t := by
  simp [mover]

@[simp] theorem mover_right (o : Scoped.OutputId) (t p : ℕ) :
    mover (.communicate o ⟨2 * Nat.pair t p + 1⟩) = t := by
  simp only [mover]
  rw [show (2 * Nat.pair t p + 1) / 2 = Nat.pair t p by omega, Nat.unpair_pair]

/-! ## The representation relation -/

/-- `m` is the active part of the exposed script `w` of thread `t`. -/
def ThreadRep (fo ho : L → Origin) (t : ℕ) (w : TryLocks.Script L) (m : Multiset Closure) :
    Prop :=
  ∃ (n : ℕ) (free held : L → Fin n) (env : Environment n) (p : ℕ),
    (∀ l, env (free l) = fo l) ∧ (∀ l, env (held l) = ho l) ∧
      (expose (thread free held t p w) env).active = m

/-- A pending output on origin `c`, with no continuation. -/
def Token (c : Origin) (cl : Closure) : Prop :=
  ∃ (n : ℕ) (id : Scoped.OutputId) (a b : Fin n) (env : Environment n),
    cl = .output id a b .zero env ∧ env a = c

/-- The channel of the token of lock `l`: free when no thread holds it, held else. -/
def tokenOrigin (fo ho : L → Origin) (l : L) : Option Θ → Origin
  | none => fo l
  | some _ => ho l

/-- Each lock has exactly one token, on the channel that its holder entry names. -/
def TokenRep (fo ho : L → Origin) (l : L) (o : Option Θ) (m : Multiset Closure) : Prop :=
  ∃ c, m = {c} ∧ Token (tokenOrigin fo ho l o) c

/-- The channels of distinct locks and of distinct kinds are distinct origins. -/
def Channels (fo ho : L → Origin) : Prop :=
  Function.Injective fo ∧ Function.Injective ho ∧ ∀ l l', fo l ≠ ho l'

/-- A sibling state represents a tree lock state reached from `P`: one exposed script
per thread, one token per lock on the channel of its holder entry, nothing else. -/
def Represents [DecidableEq L] [Fintype L] [Fintype Θ] (idx : Θ → ℕ) (fo ho : L → Origin)
    (P : Θ → TryLocks.Script L) (s : TryLocks.State L Θ) (σ : State) : Prop :=
  TryLocks.Tracks P s ∧ ∃ (thr : Θ → Multiset Closure) (tok : L → Multiset Closure),
    σ.active = ∑ i, thr i + ∑ l, tok l ∧ (∀ i, ThreadRep fo ho (idx i) (s.program i) (thr i)) ∧
      ∀ l, TokenRep fo ho l (s.holder l) (tok l)

/-! ## Local facts -/

section Local

variable {n : ℕ} (free held : L → Fin n) (t p : ℕ) (env : Environment n)

private theorem expose_done : (expose (thread free held t p .done) env).active = 0 := rfl

private theorem expose_acquire (l : L) (k : TryLocks.Script L) :
    (expose (thread free held t p (.acquire l k)) env).active =
      {.input ⟨2 * Nat.pair t p⟩ (free l)
        (.parallel (token (2 * Nat.pair t (2 * p + 1) + 1) (held l).succ)
          (thread (Fin.succ ∘ free) (Fin.succ ∘ held) t (2 * p + 1) k)) env} := rfl

private theorem expose_release (l : L) (k : TryLocks.Script L) :
    (expose (thread free held t p (.release l k)) env).active =
      {.input ⟨2 * Nat.pair t p⟩ (held l)
        (.parallel (token (2 * Nat.pair t (2 * p + 1) + 1) (free l).succ)
          (thread (Fin.succ ∘ free) (Fin.succ ∘ held) t (2 * p + 1) k)) env} := rfl

private theorem expose_tryLock (l : L) (y no : TryLocks.Script L) :
    (expose (thread free held t p (.tryLock l y no)) env).active =
      {.choice ⟨2 * Nat.pair t p⟩ (free l)
          (.parallel (token (2 * Nat.pair t (2 * p + 1) + 1) (held l).succ)
            (thread (Fin.succ ∘ free) (Fin.succ ∘ held) t (2 * p + 1) y))
        ⟨2 * Nat.pair t p + 1⟩ (held l)
          (.parallel (token (2 * Nat.pair t (2 * p + 2) + 1) (held l).succ)
            (thread (Fin.succ ∘ free) (Fin.succ ∘ held) t (2 * p + 2) no)) env} := rfl

/-- The exposed continuation after one guard, the received name in scope. -/
private theorem expose_after (q : ℕ) (c : Fin n) (k : TryLocks.Script L) (v : Origin) :
    (expose (.parallel (token (2 * Nat.pair t q + 1) c.succ)
      (thread (Fin.succ ∘ free) (Fin.succ ∘ held) t q k)) (env.extend v)).active =
      {.output ⟨2 * Nat.pair t q + 1⟩ c.succ c.succ .zero (env.extend v)} +
        (expose (thread (Fin.succ ∘ free) (Fin.succ ∘ held) t q k) (env.extend v)).active := rfl

end Local

private theorem threadRep_succ {fo ho : L → Origin} {n : ℕ} {free held : L → Fin n}
    {env : Environment n} (hf : ∀ l, env (free l) = fo l) (hh : ∀ l, env (held l) = ho l)
    (t q : ℕ) (k : TryLocks.Script L) (v : Origin) :
    ThreadRep fo ho t k
      (expose (thread (Fin.succ ∘ free) (Fin.succ ∘ held) t q k) (env.extend v)).active :=
  ⟨n + 1, Fin.succ ∘ free, Fin.succ ∘ held, env.extend v, q, fun l => hf l, fun l => hh l, rfl⟩

private theorem token_succ {n : ℕ} {env : Environment n} {c : Fin n} {o : Origin}
    (h : env c = o) (id : Scoped.OutputId) (v : Origin) :
    Token o (.output id c.succ c.succ .zero (env.extend v)) :=
  ⟨n + 1, id, c.succ, c.succ, env.extend v, rfl, h⟩

private theorem sum_update {ι α : Type*} [DecidableEq ι] [Fintype ι] (f : ι → Multiset α)
    (i : ι) (b : Multiset α) :
    ∑ j, Function.update f i b j = b + ∑ j, Function.update f i 0 j := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sum_update_of_mem (Finset.mem_univ i),
    zero_add]

private theorem sum_split {ι α : Type*} [DecidableEq ι] [Fintype ι] (f : ι → Multiset α)
    (i : ι) : ∑ j, f j = f i + ∑ j, Function.update f i 0 j := by
  conv_lhs => rw [← Function.update_eq_self i f]
  exact sum_update f i (f i)

private theorem sum_two {ι κ α : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {f : ι → Multiset α} {g : κ → Multiset α} {i : ι} {l : κ} {x y : α} (hf : f i = {y})
    (hg : g l = {x}) :
    ∑ j, f j + ∑ j, g j =
      x ::ₘ y ::ₘ (∑ j, Function.update f i 0 j + ∑ j, Function.update g l 0 j) := by
  rw [sum_split f i, sum_split g l, hf, hg, Multiset.singleton_add, Multiset.singleton_add,
    Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]

private theorem token_output {c : Origin} {cl : Closure} (h : Token c cl) :
    ∃ (n : ℕ) (id : Scoped.OutputId) (a b : Fin n) (env : Environment n),
      cl = .output id a b .zero env := by
  obtain ⟨n, id, a, b, env, rfl, -⟩ := h
  exact ⟨n, id, a, b, env, rfl⟩

section Members

variable {fo ho : L → Origin} {idx : Θ → ℕ}

private theorem mem_tokens [Fintype L] {holder : L → Option Θ} {tok : L → Multiset Closure}
    (htok : ∀ l, TokenRep fo ho l (holder l) (tok l)) {c : Closure} (hc : c ∈ ∑ l, tok l) :
    ∃ l, tok l = {c} ∧ Token (tokenOrigin fo ho l (holder l)) c := by
  obtain ⟨l, -, hl⟩ := Multiset.mem_sum.mp hc
  obtain ⟨c', hm, hc'⟩ := htok l
  rw [hm, Multiset.mem_singleton] at hl
  subst hl
  exact ⟨l, hm, hc'⟩

/-- A token is an output; no thread closure is one. -/
private theorem not_mem_tokens [Fintype L] {holder : L → Option Θ} {tok : L → Multiset Closure}
    (htok : ∀ l, TokenRep fo ho l (holder l) (tok l)) {c : Closure}
    (hc : ∀ (n : ℕ) (id : Scoped.OutputId) (a b : Fin n) (env : Environment n),
      c ≠ .output id a b .zero env) : c ∉ ∑ l, tok l := by
  intro hmem
  obtain ⟨l, -, htoken⟩ := mem_tokens htok hmem
  obtain ⟨n, id, a, b, env, h⟩ := token_output htoken
  exact hc n id a b env h

/-- Every thread closure is an input or a sum. -/
private theorem not_mem_threads [Fintype Θ] {program : Θ → TryLocks.Script L}
    {thr : Θ → Multiset Closure}
    (hthr : ∀ i, ThreadRep fo ho (idx i) (program i) (thr i)) {c : Closure}
    (hin : ∀ (n : ℕ) (id : Scoped.InputId) (a : Fin n) (body : Process (n + 1))
      (env : Environment n), c ≠ .input id a body env)
    (hch : ∀ (n : ℕ) (left : Scoped.InputId) (a : Fin n) (lb : Process (n + 1))
      (right : Scoped.InputId) (b : Fin n) (rb : Process (n + 1)) (env : Environment n),
      c ≠ .choice left a lb right b rb env) : c ∉ ∑ i, thr i := by
  intro hc
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hc
  obtain ⟨n, free, held, env, p, -, -, hm⟩ := hthr i
  rw [← hm] at hi
  cases hprog : program i with
  | done => rw [hprog, expose_done] at hi; cases hi
  | acquire l k =>
    rw [hprog, expose_acquire, Multiset.mem_singleton] at hi
    exact hin _ _ _ _ _ hi
  | release l k =>
    rw [hprog, expose_release, Multiset.mem_singleton] at hi
    exact hin _ _ _ _ _ hi
  | tryLock l y no =>
    rw [hprog, expose_tryLock, Multiset.mem_singleton] at hi
    exact hch _ _ _ _ _ _ _ _ hi

end Members

private theorem tokenOrigin_free {fo ho : L → Origin} (hch : Channels fo ho) {l l' : L}
    {o : Option Θ} (h : tokenOrigin fo ho l o = fo l') : o = none ∧ l = l' := by
  cases o with
  | none => exact ⟨rfl, hch.1 h⟩
  | some j => exact absurd h.symm (hch.2.2 l' l)

private theorem tokenOrigin_held {fo ho : L → Origin} (hch : Channels fo ho) {l l' : L}
    {o : Option Θ} (h : tokenOrigin fo ho l o = ho l') : (∃ j, o = some j) ∧ l = l' := by
  cases o with
  | none => exact absurd h (hch.2.2 l l')
  | some j => exact ⟨⟨j, rfl⟩, hch.2.1 h⟩

section After

variable [DecidableEq L] [DecidableEq Θ] [Fintype L] [Fintype Θ] {fo ho : L → Origin}
  {idx : Θ → ℕ} {P : Θ → TryLocks.Script L}

/-- One thread and one token replaced, the rest kept: the successor is related. -/
private theorem represents_after {s s' : TryLocks.State L Θ} {σ' : State}
    (htr : TryLocks.Tracks P s') {thr : Θ → Multiset Closure} {tok : L → Multiset Closure}
    (hthr : ∀ j, ThreadRep fo ho (idx j) (s.program j) (thr j))
    (htok : ∀ l, TokenRep fo ho l (s.holder l) (tok l)) {i : Θ} {l : L}
    {w : TryLocks.Script L} {o : Option Θ}
    (hprog : s'.program = Function.update s.program i w)
    (hhold : s'.holder = Function.update s.holder l o)
    {m : Multiset Closure} (hm : ThreadRep fo ho (idx i) w m) {c : Closure}
    (hc : Token (tokenOrigin fo ho l o) c)
    (hσ' : σ'.active = {c} + m +
      (∑ j, Function.update thr i 0 j + ∑ j, Function.update tok l 0 j)) :
    Represents idx fo ho P s' σ' := by
  refine ⟨htr, Function.update thr i m, Function.update tok l {c}, ?_, fun j => ?_, fun l' => ?_⟩
  · rw [hσ', sum_update thr i m, sum_update tok l {c}]
    abel
  · rw [hprog]
    by_cases hj : j = i
    · subst hj
      simpa using hm
    · simpa [Function.update_of_ne hj] using hthr j
  · rw [hhold]
    by_cases hl : l' = l
    · subst hl
      exact ⟨c, by simp, by simpa using hc⟩
    · simpa [Function.update_of_ne hl] using htok l'

/-- A thread closure and a token closure of a related state, split off its frame. -/
private theorem decompose {σ : State} {thr : Θ → Multiset Closure} {tok : L → Multiset Closure}
    (hσ : σ.active = ∑ j, thr j + ∑ j, tok j) {i : Θ} {l : L} {x y : Closure}
    (hx : thr i = {x}) (hy : tok l = {y}) :
    σ = ((State.pending y).merge (State.pending x)).merge
      ⟨∑ j, Function.update thr i 0 j + ∑ j, Function.update tok l 0 j, σ.allocated⟩ := by
  cases σ with
  | mk active allocated =>
    simp only [State.merge, State.pending, add_zero, zero_add] at hσ ⊢
    rw [hσ, sum_two hx hy]
    simp [Multiset.singleton_add]

/-- A step of a related state consumes one token and one thread closure. -/
private theorem split_pair {s : TryLocks.State L Θ} {thr : Θ → Multiset Closure}
    {tok : L → Multiset Closure} (hthr : ∀ j, ThreadRep fo ho (idx j) (s.program j) (thr j))
    (htok : ∀ l, TokenRep fo ho l (s.holder l) (tok l)) {o x : Closure} {F : Multiset Closure}
    (h : o ::ₘ x ::ₘ F = ∑ j, thr j + ∑ l, tok l)
    (hout : ∃ (n : ℕ) (id : Scoped.OutputId) (a b : Fin n) (body : Process n)
      (env : Environment n), o = .output id a b body env)
    (hx : ∀ (n : ℕ) (id : Scoped.OutputId) (a b : Fin n) (env : Environment n),
      x ≠ .output id a b .zero env) :
    ∃ i l, x ∈ thr i ∧ tok l = {o} ∧ Token (tokenOrigin fo ho l (s.holder l)) o ∧
      (thr i = {x} → F = ∑ j, Function.update thr i 0 j + ∑ j, Function.update tok l 0 j) := by
  obtain ⟨n, id, a, b, body, env, rfl⟩ := hout
  have ho : Closure.output id a b body env ∈ ∑ l, tok l := by
    have hmem : Closure.output id a b body env ∈ ∑ j, thr j + ∑ l, tok l :=
      h ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.mp hmem with hm | hm
    · exact absurd hm (not_mem_threads hthr (fun _ _ _ _ _ => nofun)
        (fun _ _ _ _ _ _ _ _ => nofun))
    · exact hm
  have hxm : x ∈ ∑ j, thr j := by
    have hmem : x ∈ ∑ j, thr j + ∑ l, tok l :=
      h ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_add.mp hmem with hm | hm
    · exact hm
    · exact absurd hm (not_mem_tokens htok hx)
  obtain ⟨l, hl, htoken⟩ := mem_tokens htok ho
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hxm
  refine ⟨i, l, hi, hl, htoken, fun hxi => ?_⟩
  rw [sum_two hxi hl] at h
  exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h)

end After

/-! ## Step correspondence -/

section Steps

variable [DecidableEq L] [DecidableEq Θ] [Fintype L] [Fintype Θ] {fo ho : L → Origin}
  {idx : Θ → ℕ} {P : Θ → TryLocks.Script L}

/-- Forward simulation. Every tree lock step is one sibling step between related
states, moved by the same thread. The four cases are acquire, release, a successful
try (left guard), and a failed try (right guard), also on a lock the caller holds. No
premise on programs. -/
theorem Represents.forward {s s' : TryLocks.State L Θ} {σ : State} {i : Θ}
    (hr : Represents idx fo ho P s σ) (h : TryLocks.system.step s i s') :
    ∃ a σ', system.step σ a σ' ∧ mover a = idx i ∧ Represents idx fo ho P s' σ' := by
  obtain ⟨htr, thr, tok, hσ, hthr, htok⟩ := hr
  have htr' := htr.step h
  obtain ⟨n, free, held, env, p, hf, hh, hm⟩ := hthr i
  rcases TryLocks.fire_eq_some_iff.mp h with
    ⟨l, k, hprog, hfree, rfl⟩ | ⟨l, k, hprog, hheld, rfl⟩ |
      ⟨l, y, no, hprog, hfree, rfl⟩ | ⟨l, y, no, hprog, hheld, rfl⟩
  · -- acquire: the free token meets the acquire input
    rw [hprog, expose_acquire] at hm
    have hrep := htok l
    rw [hfree] at hrep
    obtain ⟨c, hc, n', idT, a, b, envT, rfl, ha⟩ := hrep
    rw [decompose hσ hm.symm hc]
    refine ⟨_, _, Step.communicate idT ⟨2 * Nat.pair (idx i) p⟩ a b (free l) .zero _ envT env _
      (ha.trans (hf l).symm),
      mover_left _ _ _,
      represents_after htr' hthr htok (i := i) (l := l) (o := some i) rfl rfl
        (threadRep_succ hf hh (idx i) (2 * p + 1) k (envT b))
        (token_succ (hh l) ⟨2 * Nat.pair (idx i) (2 * p + 1) + 1⟩ (envT b)) ?_⟩
    simp only [State.merge, expose_after]
    simp [expose]
  · -- release: the held token meets the release input
    rw [hprog, expose_release] at hm
    have hrep := htok l
    rw [hheld] at hrep
    obtain ⟨c, hc, n', idT, a, b, envT, rfl, ha⟩ := hrep
    rw [decompose hσ hm.symm hc]
    refine ⟨_, _, Step.communicate idT ⟨2 * Nat.pair (idx i) p⟩ a b (held l) .zero _ envT env _
      (ha.trans (hh l).symm),
      mover_left _ _ _,
      represents_after htr' hthr htok (i := i) (l := l) (o := none) rfl rfl
        (threadRep_succ hf hh (idx i) (2 * p + 1) k (envT b))
        (token_succ (hf l) ⟨2 * Nat.pair (idx i) (2 * p + 1) + 1⟩ (envT b)) ?_⟩
    simp only [State.merge, expose_after]
    simp [expose]
  · -- successful try: the free token selects the left guard
    rw [hprog, expose_tryLock] at hm
    have hrep := htok l
    rw [hfree] at hrep
    obtain ⟨c, hc, n', idT, a, b, envT, rfl, ha⟩ := hrep
    rw [decompose hσ hm.symm hc]
    refine ⟨_, _, Step.selectLeft idT ⟨2 * Nat.pair (idx i) p⟩ ⟨2 * Nat.pair (idx i) p + 1⟩
      a b (free l) (held l) .zero _ _ envT env _ (ha.trans (hf l).symm),
      mover_left _ _ _,
      represents_after htr' hthr htok (i := i) (l := l) (o := some i) rfl rfl
        (threadRep_succ hf hh (idx i) (2 * p + 1) y (envT b))
        (token_succ (hh l) ⟨2 * Nat.pair (idx i) (2 * p + 1) + 1⟩ (envT b)) ?_⟩
    simp only [State.merge, expose_after]
    simp [expose]
  · -- failed try: the held token selects the right guard and is exposed again
    rw [hprog, expose_tryLock] at hm
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hheld
    have hrep := htok l
    rw [hj] at hrep
    obtain ⟨c, hc, n', idT, a, b, envT, rfl, ha⟩ := hrep
    rw [decompose hσ hm.symm hc]
    refine ⟨_, _, Step.selectRight idT ⟨2 * Nat.pair (idx i) p⟩ ⟨2 * Nat.pair (idx i) p + 1⟩
      a b (free l) (held l) .zero _ _ envT env _ (ha.trans (hh l).symm),
      mover_right _ _ _,
      represents_after htr' hthr htok (i := i) (l := l) (o := some j) rfl
        (by rw [← hj, Function.update_eq_self])
        (threadRep_succ hf hh (idx i) (2 * p + 2) no (envT b))
        (token_succ (hh l) ⟨2 * Nat.pair (idx i) (2 * p + 2) + 1⟩ (envT b)) ?_⟩
    simp only [State.merge, expose_after]
    simp [expose]

/-- Backward simulation. Under `WF`, every sibling step between related states is one
tree lock step of the thread that `mover` names. The proof exhausts the target
reductions: no closure is silent, every output is a token, and every input or sum
belongs to a thread. A free token meets an acquire input or a left guard on its lock;
a held token meets a release input, which `Tracks` and `WF` give to the holder, or a
right guard of any thread. `Channels` excludes every other pair. -/
theorem Represents.backward (hch : Channels fo ho) (wf : TryLocks.WF P)
    {s : TryLocks.State L Θ} {σ σ' : State} {a : Scoped.Action}
    (hr : Represents idx fo ho P s σ) (h : system.step σ a σ') :
    ∃ i s', TryLocks.system.step s i s' ∧ mover a = idx i ∧ Represents idx fo ho P s' σ' := by
  obtain ⟨htr, thr, tok, hσ, hthr, htok⟩ := hr
  cases h with
  | silent id body env frame =>
    exfalso
    have hmem : Closure.silent id body env ∈ ∑ j, thr j + ∑ l, tok l := by
      rw [← hσ]
      simp [State.merge, State.pending]
    rcases Multiset.mem_add.mp hmem with hm | hm
    · exact not_mem_threads hthr (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ _ _ h => by cases h) hm
    · exact not_mem_tokens htok (fun _ _ _ _ _ h => by cases h) hm
  | communicate out inp subject payload receiver left right sender recipient frame compatible =>
    have hσ' : Closure.output out subject payload left sender ::ₘ
        Closure.input inp receiver right recipient ::ₘ frame.active =
          ∑ j, thr j + ∑ l, tok l := by
      rw [← hσ]
      simp [State.merge, State.pending, Multiset.singleton_add]
    obtain ⟨i, l, hxi, hl, htoken, hframe⟩ :=
      split_pair hthr htok hσ' ⟨_, _, _, _, _, _, rfl⟩ fun _ _ _ _ _ => nofun
    obtain ⟨n', free, held, env', p, hf, hh, hm⟩ := hthr i
    obtain ⟨_, _, _, _, _, htokeq, hsub⟩ := htoken
    cases htokeq
    cases hprog : s.program i with
    | done =>
      rw [hprog, expose_done] at hm
      rw [← hm] at hxi
      cases hxi
    | tryLock l' y no =>
      rw [hprog, expose_tryLock] at hm
      rw [← hm, Multiset.mem_singleton] at hxi
      cases hxi
    | acquire l' k =>
      rw [hprog, expose_acquire] at hm
      rw [← hm, Multiset.mem_singleton] at hxi
      cases hxi
      replace hframe := hframe hm.symm
      obtain ⟨hfree, rfl⟩ := tokenOrigin_free hch (hsub.symm.trans (compatible.trans (hf l')))
      have hfire : TryLocks.fire s i =
          some ⟨Function.update s.program i k, Function.update s.holder l (some i)⟩ :=
        TryLocks.fire_eq_some_iff.mpr (Or.inl ⟨l, k, hprog, hfree, rfl⟩)
      refine ⟨i, _, hfire, mover_left _ _ _,
        represents_after (htr.step hfire) hthr htok (i := i) (l := l) (o := some i) rfl rfl
          (threadRep_succ hf hh (idx i) (2 * p + 1) k (sender payload))
          (token_succ (hh l) ⟨2 * Nat.pair (idx i) (2 * p + 1) + 1⟩ (sender payload)) ?_⟩
      simp only [State.merge, expose_after]
      simp [expose, hframe]
    | release l' k =>
      rw [hprog, expose_release] at hm
      rw [← hm, Multiset.mem_singleton] at hxi
      cases hxi
      replace hframe := hframe hm.symm
      obtain ⟨-, rfl⟩ := tokenOrigin_held hch (hsub.symm.trans (compatible.trans (hh l')))
      obtain ⟨u, hP, hH⟩ := htr i
      rw [hprog] at hP
      have hheld : s.holder l = some i := (hH l).mpr (wf i u l k hP)
      have hfire : TryLocks.fire s i =
          some ⟨Function.update s.program i k, Function.update s.holder l none⟩ :=
        TryLocks.fire_eq_some_iff.mpr (Or.inr (Or.inl ⟨l, k, hprog, hheld, rfl⟩))
      refine ⟨i, _, hfire, mover_left _ _ _,
        represents_after (htr.step hfire) hthr htok (i := i) (l := l) (o := none) rfl rfl
          (threadRep_succ hf hh (idx i) (2 * p + 1) k (sender payload))
          (token_succ (hf l) ⟨2 * Nat.pair (idx i) (2 * p + 1) + 1⟩ (sender payload)) ?_⟩
      simp only [State.merge, expose_after]
      simp [expose, hframe]
  | selectLeft out left right subject payload leftSubject rightSubject body leftBody rightBody
      sender recipient frame compatible =>
    have hσ' : Closure.output out subject payload body sender ::ₘ
        Closure.choice left leftSubject leftBody right rightSubject rightBody recipient ::ₘ
          frame.active = ∑ j, thr j + ∑ l, tok l := by
      rw [← hσ]
      simp [State.merge, State.pending, Multiset.singleton_add]
    obtain ⟨i, l, hxi, hl, htoken, hframe⟩ :=
      split_pair hthr htok hσ' ⟨_, _, _, _, _, _, rfl⟩ fun _ _ _ _ _ => nofun
    obtain ⟨n', free, held, env', p, hf, hh, hm⟩ := hthr i
    obtain ⟨_, _, _, _, _, htokeq, hsub⟩ := htoken
    cases htokeq
    cases hprog : s.program i with
    | done =>
      rw [hprog, expose_done] at hm
      rw [← hm] at hxi
      cases hxi
    | acquire l' k =>
      rw [hprog, expose_acquire] at hm
      rw [← hm, Multiset.mem_singleton] at hxi
      cases hxi
    | release l' k =>
      rw [hprog, expose_release] at hm
      rw [← hm, Multiset.mem_singleton] at hxi
      cases hxi
    | tryLock l' y no =>
      rw [hprog, expose_tryLock] at hm
      rw [← hm, Multiset.mem_singleton] at hxi
      cases hxi
      replace hframe := hframe hm.symm
      obtain ⟨hfree, rfl⟩ := tokenOrigin_free hch (hsub.symm.trans (compatible.trans (hf l')))
      have hfire : TryLocks.fire s i =
          some ⟨Function.update s.program i y, Function.update s.holder l (some i)⟩ :=
        TryLocks.fire_eq_some_iff.mpr (Or.inr (Or.inr (Or.inl ⟨l, y, no, hprog, hfree, rfl⟩)))
      refine ⟨i, _, hfire, mover_left _ _ _,
        represents_after (htr.step hfire) hthr htok (i := i) (l := l) (o := some i) rfl rfl
          (threadRep_succ hf hh (idx i) (2 * p + 1) y (sender payload))
          (token_succ (hh l) ⟨2 * Nat.pair (idx i) (2 * p + 1) + 1⟩ (sender payload)) ?_⟩
      simp only [State.merge, expose_after]
      simp [expose, hframe]
  | selectRight out left right subject payload leftSubject rightSubject body leftBody rightBody
      sender recipient frame compatible =>
    have hσ' : Closure.output out subject payload body sender ::ₘ
        Closure.choice left leftSubject leftBody right rightSubject rightBody recipient ::ₘ
          frame.active = ∑ j, thr j + ∑ l, tok l := by
      rw [← hσ]
      simp [State.merge, State.pending, Multiset.singleton_add]
    obtain ⟨i, l, hxi, hl, htoken, hframe⟩ :=
      split_pair hthr htok hσ' ⟨_, _, _, _, _, _, rfl⟩ fun _ _ _ _ _ => nofun
    obtain ⟨n', free, held, env', p, hf, hh, hm⟩ := hthr i
    obtain ⟨_, _, _, _, _, htokeq, hsub⟩ := htoken
    cases htokeq
    cases hprog : s.program i with
    | done =>
      rw [hprog, expose_done] at hm
      rw [← hm] at hxi
      cases hxi
    | acquire l' k =>
      rw [hprog, expose_acquire] at hm
      rw [← hm, Multiset.mem_singleton] at hxi
      cases hxi
    | release l' k =>
      rw [hprog, expose_release] at hm
      rw [← hm, Multiset.mem_singleton] at hxi
      cases hxi
    | tryLock l' y no =>
      rw [hprog, expose_tryLock] at hm
      rw [← hm, Multiset.mem_singleton] at hxi
      cases hxi
      replace hframe := hframe hm.symm
      obtain ⟨⟨j, hj⟩, rfl⟩ :=
        tokenOrigin_held hch (hsub.symm.trans (compatible.trans (hh l')))
      have hfire : TryLocks.fire s i = some ⟨Function.update s.program i no, s.holder⟩ :=
        TryLocks.fire_eq_some_iff.mpr
          (Or.inr (Or.inr (Or.inr ⟨l, y, no, hprog, by simp [hj], rfl⟩)))
      refine ⟨i, _, hfire, mover_right _ _ _,
        represents_after (htr.step hfire) hthr htok (i := i) (l := l) (o := some j) rfl
          (by rw [← hj, Function.update_eq_self])
          (threadRep_succ hf hh (idx i) (2 * p + 2) no (sender payload))
          (token_succ (hh l) ⟨2 * Nat.pair (idx i) (2 * p + 2) + 1⟩ (sender payload)) ?_⟩
      simp only [State.merge, expose_after]
      simp [expose, hframe]

end Steps

/-! ## Races -/

section Races

variable [DecidableEq L] [DecidableEq Θ] [Fintype L] [Fintype Θ] {fo ho : L → Origin}
  {idx : Θ → ℕ} {P : Θ → TryLocks.Script L}

/-- The race audit. At a related pair, with injective thread indices, the winners agree:
thread `i` has a step on one side exactly when it has one on the other, and each step
of `i` on one side is matched by a step of `i` on the other to a related pair. This
covers every race on one token: free with several acquires and left guards, held with
a release and several right guards. -/
theorem race_audit (hidx : Function.Injective idx) (hch : Channels fo ho)
    (wf : TryLocks.WF P) {s : TryLocks.State L Θ} {σ : State}
    (hr : Represents idx fo ho P s σ) (i : Θ) :
    (∀ s', TryLocks.system.step s i s' →
      ∃ a σ', system.step σ a σ' ∧ mover a = idx i ∧ Represents idx fo ho P s' σ') ∧
    (∀ a σ', system.step σ a σ' → mover a = idx i →
      ∃ s', TryLocks.system.step s i s' ∧ Represents idx fo ho P s' σ') := by
  refine ⟨fun s' h => hr.forward h, fun a σ' h hmover => ?_⟩
  obtain ⟨j, s', hs, hj, hr'⟩ := hr.backward hch wf h
  obtain rfl : j = i := hidx (hj.symm.trans hmover)
  exact ⟨s', hs, hr'⟩

/-- A race for a free token. Every sibling step of a thread at an acquire or a try of a
free lock `l` makes that thread the holder of `l` in the related source state. -/
theorem race_free (hidx : Function.Injective idx) (hch : Channels fo ho)
    (wf : TryLocks.WF P) {s : TryLocks.State L Θ} {σ : State}
    (hr : Represents idx fo ho P s σ) {i : Θ} {l : L} (hfree : s.holder l = none)
    (hhead : (∃ k, s.program i = .acquire l k) ∨ ∃ y no, s.program i = .tryLock l y no)
    {a : Scoped.Action} {σ' : State} (h : system.step σ a σ') (hmover : mover a = idx i) :
    ∃ s', TryLocks.system.step s i s' ∧ s'.holder l = some i ∧ Represents idx fo ho P s' σ' := by
  obtain ⟨s', hs, hr'⟩ := (race_audit hidx hch wf hr i).2 a σ' h hmover
  refine ⟨s', hs, ?_, hr'⟩
  rcases TryLocks.fire_eq_some_iff.mp hs with
    ⟨l', k, hp, -, rfl⟩ | ⟨l', k, hp, -, rfl⟩ | ⟨l', y, no, hp, -, rfl⟩ |
      ⟨l', y, no, hp, hh, rfl⟩ <;>
    rcases hhead with ⟨k', hk⟩ | ⟨y', no', hk⟩ <;> rw [hk] at hp <;> cases hp
  · simp
  · simp
  · exact absurd hfree hh

/-- A race for a held token. Every sibling step of a thread at a try of a held lock
`l` is a failure in the related source state: the holder map is unchanged, also when
the caller is the holder. -/
theorem race_held (hidx : Function.Injective idx) (hch : Channels fo ho)
    (wf : TryLocks.WF P) {s : TryLocks.State L Θ} {σ : State}
    (hr : Represents idx fo ho P s σ) {i : Θ} {l : L} {y no : TryLocks.Script L}
    (hheld : s.holder l ≠ none) (hhead : s.program i = .tryLock l y no)
    {a : Scoped.Action} {σ' : State} (h : system.step σ a σ') (hmover : mover a = idx i) :
    Represents idx fo ho P ⟨Function.update s.program i no, s.holder⟩ σ' := by
  obtain ⟨s', hs, hr'⟩ := (race_audit hidx hch wf hr i).2 a σ' h hmover
  have hfire : TryLocks.fire s i = some ⟨Function.update s.program i no, s.holder⟩ :=
    TryLocks.fire_eq_some_iff.mpr (Or.inr (Or.inr (Or.inr ⟨l, y, no, hhead, hheld, rfl⟩)))
  obtain rfl := Option.some.inj ((show TryLocks.fire s i = some s' from hs).symm.trans hfire)
  exact hr'

end Races

/-! ## Finality and transport -/

section Transport

variable [DecidableEq L] [DecidableEq Θ] [Fintype L] [Fintype Θ] {fo ho : L → Origin}
  {idx : Θ → ℕ} {P : Θ → TryLocks.Script L}

omit [DecidableEq Θ] in
/-- Finality agrees at every related pair, not only at terminal ones: every script has
ended exactly when only tokens remain. -/
theorem final_iff {s : TryLocks.State L Θ} {σ : State} (hr : Represents idx fo ho P s σ) :
    TryLocks.Final s ↔ TokensOnly σ := by
  obtain ⟨-, thr, tok, hσ, hthr, htok⟩ := hr
  constructor
  · intro hfinal c hc
    rw [hσ] at hc
    rcases Multiset.mem_add.mp hc with hc | hc
    · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hc
      obtain ⟨n, free, held, env, p, -, -, hm⟩ := hthr i
      rw [← hm, hfinal i, expose_done] at hi
      cases hi
    · obtain ⟨l, -, htoken⟩ := mem_tokens htok hc
      exact token_output htoken
  · intro honly i
    obtain ⟨n, free, held, env, p, -, -, hm⟩ := hthr i
    have hsub : ∀ c ∈ thr i, c ∈ σ.active := fun c hc => by
      rw [hσ]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hc⟩))
    cases hprog : s.program i with
    | done => rfl
    | acquire l k =>
      rw [hprog, expose_acquire] at hm
      obtain ⟨_, _, _, _, _, h⟩ := honly _ (hsub _ (hm ▸ Multiset.mem_singleton_self _))
      cases h
    | release l k =>
      rw [hprog, expose_release] at hm
      obtain ⟨_, _, _, _, _, h⟩ := honly _ (hsub _ (hm ▸ Multiset.mem_singleton_self _))
      cases h
    | tryLock l y no =>
      rw [hprog, expose_tryLock] at hm
      obtain ⟨_, _, _, _, _, h⟩ := honly _ (hsub _ (hm ▸ Multiset.mem_singleton_self _))
      cases h

/-- A strong bisimulation with labels projected: a source step is labelled by the index
of its thread, a target step by its mover. -/
theorem bisimulation_mover (hch : Channels fo ho) (wf : TryLocks.WF P) :
    Bisimulation (TryLocks.system.relabel idx) (system.relabel mover)
      (Represents idx fo ho P) := by
  constructor
  · rintro s σ hr _ s' ⟨i, h, rfl⟩
    obtain ⟨a, σ', hσ, hmover, hr'⟩ := hr.forward h
    exact ⟨σ', ⟨a, hσ, hmover⟩, hr'⟩
  · rintro σ s hr _ σ' ⟨a, h, rfl⟩
    obtain ⟨i, s', hs, hmover, hr'⟩ := Represents.backward hch wf hr h
    exact ⟨s', ⟨i, hs, hmover.symm⟩, hr'⟩

/-- With labels erased, `Represents` is a strong bisimulation for `WF` programs and
separated channels. -/
theorem bisimulation (hch : Channels fo ho) (wf : TryLocks.WF P) :
    Bisimulation (TryLocks.system.relabel fun _ : Θ => ())
      (system.relabel fun _ : Scoped.Action => ()) (Represents idx fo ho P) := by
  constructor
  · rintro s σ hr _ s' ⟨i, h, -⟩
    obtain ⟨a, σ', hσ, -, hr'⟩ := hr.forward h
    exact ⟨σ', ⟨a, hσ, rfl⟩, hr'⟩
  · rintro σ s hr _ σ' ⟨a, h, -⟩
    obtain ⟨i, s', hs, -, hr'⟩ := Represents.backward hch wf hr h
    exact ⟨s', ⟨i, hs, rfl⟩, hr'⟩

/-- Related states are terminal together. -/
theorem terminal_iff (hch : Channels fo ho) (wf : TryLocks.WF P) {s : TryLocks.State L Θ}
    {σ : State} (hr : Represents idx fo ho P s σ) :
    TryLocks.system.Terminal s ↔ system.Terminal σ := by
  rw [← LTS.relabel_terminal_iff TryLocks.system (fun _ => ()),
    ← LTS.relabel_terminal_iff system (fun _ => ())]
  exact (bisimulation hch wf).terminal_iff hr

/-- Related states are stuck together. -/
theorem stuck_iff (hch : Channels fo ho) (wf : TryLocks.WF P) {s : TryLocks.State L Θ}
    {σ : State} (hr : Represents idx fo ho P s σ) :
    Stuck TryLocks.system TryLocks.Final s ↔ Stuck system TokensOnly σ := by
  rw [← relabel_stuck_iff TryLocks.system (fun _ => ()),
    ← relabel_stuck_iff system (fun _ => ())]
  exact bisimulation_stuck_iff (bisimulation hch wf) (fun _ _ h _ => final_iff h) hr

/-- Related states are deadlock free together. -/
theorem deadlockFree_iff (hch : Channels fo ho) (wf : TryLocks.WF P)
    {s : TryLocks.State L Θ} {σ : State} (hr : Represents idx fo ho P s σ) :
    DeadlockFree TryLocks.system TryLocks.Final s ↔ DeadlockFree system TokensOnly σ := by
  rw [← relabel_deadlockFree_iff TryLocks.system (fun _ => ()),
    ← relabel_deadlockFree_iff system (fun _ => ())]
  exact bisimulation_deadlockFree_iff (bisimulation hch wf) (fun _ _ h _ => final_iff h) hr

end Transport

/-! ## The encoded root -/

/-- The restriction of the names `0, ..., k - 1`. -/
def restrictAll : (k : ℕ) → Process k → Process 0
  | 0, p => p
  | k + 1, p => restrictAll k (.restrict ⟨k⟩ p)

/-- The parallel composition of a list of processes. -/
def parallelAll {n : ℕ} : List (Process n) → Process n
  | [] => .zero
  | p :: ps => .parallel p (parallelAll ps)

/-- The free channel of lock `l`: origin `2 * l`. -/
def freeIx {k : ℕ} (l : Fin k) : Fin (2 * k) :=
  (⟨2 * l.val, by omega⟩ : Fin (2 * k)).rev

/-- The held channel of lock `l`: origin `2 * l + 1`. -/
def heldIx {k : ℕ} (l : Fin k) : Fin (2 * k) :=
  (⟨2 * l.val + 1, by omega⟩ : Fin (2 * k)).rev

def freeOrigin {k : ℕ} (l : Fin k) : Origin := ⟨2 * l.val⟩

def heldOrigin {k : ℕ} (l : Fin k) : Origin := ⟨2 * l.val + 1⟩

/-- A tree lock system as one closed sibling process: the `2 * k` channels restricted
over one free token per lock and one process per thread. -/
def encode {k m : ℕ} (P : Fin m → TryLocks.Script (Fin k)) : Process 0 :=
  restrictAll (2 * k) (.parallel
    (parallelAll ((List.finRange k).map fun l => token (2 * l.val) (freeIx l)))
    (parallelAll ((List.finRange m).map fun i => thread freeIx heldIx i.val 0 (P i))))

theorem channels_origin (k : ℕ) : Channels (freeOrigin (k := k)) heldOrigin := by
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩
  · have := congrArg Origin.index h
    simp only [freeOrigin] at this
    exact Fin.ext (by omega)
  · have := congrArg Origin.index h
    simp only [heldOrigin] at this
    exact Fin.ext (by omega)
  · have := congrArg Origin.index h
    simp only [freeOrigin, heldOrigin] at this
    omega

private theorem expose_restrictAll (k : ℕ) (p : Process k) :
    (expose (restrictAll k p) Fin.elim0).active = (expose p (Encoding.lockEnv k)).active := by
  induction k with
  | zero =>
    have : (Fin.elim0 : Environment 0) = Encoding.lockEnv 0 := funext fun j => j.elim0
    rw [this]
    rfl
  | succ k ih =>
    rw [restrictAll, ih, ← Encoding.lockEnv_extend]
    rfl

private theorem expose_parallelAll {n : ℕ} (ps : List (Process n)) (env : Environment n) :
    (expose (parallelAll ps) env).active = (ps.map fun p => (expose p env).active).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [parallelAll, expose, State.merge, List.map_cons, List.sum_cons, ih]

/-- The encoded root represents the tree lock root. -/
theorem represents_encode {k m : ℕ} (P : Fin m → TryLocks.Script (Fin k)) :
    Represents Fin.val freeOrigin heldOrigin P (TryLocks.root P)
      (expose (encode P) Fin.elim0) := by
  refine ⟨TryLocks.tracks_root P,
    fun i => (expose (thread freeIx heldIx i.val 0 (P i)) (Encoding.lockEnv (2 * k))).active,
    fun l => {.output ⟨2 * l.val⟩ (freeIx l) (freeIx l) .zero (Encoding.lockEnv (2 * k))},
    ?_, fun i => ?_, fun l => ?_⟩
  · rw [encode, expose_restrictAll]
    simp only [expose, State.merge, expose_parallelAll, List.map_map, Function.comp_def,
      State.pending, token, ← Fin.sum_univ_def]
    exact add_comm _ _
  · exact ⟨2 * k, freeIx, heldIx, Encoding.lockEnv (2 * k), 0,
      fun l => by simp [Encoding.lockEnv, freeIx, freeOrigin],
      fun l => by simp [Encoding.lockEnv, heldIx, heldOrigin], rfl⟩
  · exact ⟨_, rfl, 2 * k, _, freeIx l, freeIx l, Encoding.lockEnv (2 * k), rfl,
      by simp [Encoding.lockEnv, freeIx, freeOrigin, tokenOrigin, TryLocks.root]⟩

/-- Transport. A `WF` tree lock system is deadlock free exactly when its encoding is. -/
theorem deadlockFree_encode_iff {k m : ℕ} {P : Fin m → TryLocks.Script (Fin k)}
    (wf : TryLocks.WF P) :
    DeadlockFree TryLocks.system TryLocks.Final (TryLocks.root P) ↔
      DeadlockFree system TokensOnly (expose (encode P) Fin.elim0) :=
  deadlockFree_iff (channels_origin k) wf (represents_encode P)

/-- A reachable stuck source state gives a reachable stuck encoded state, and
conversely. -/
theorem stuck_encode_iff {k m : ℕ} {P : Fin m → TryLocks.Script (Fin k)}
    (wf : TryLocks.WF P) :
    TryLocks.system.closure (Stuck TryLocks.system TryLocks.Final) (TryLocks.root P) ↔
      system.closure (Stuck system TokensOnly) (expose (encode P) Fin.elim0) := by
  rw [← not_iff_not, ← deadlockFree_iff_not_closure_stuck, ← deadlockFree_iff_not_closure_stuck]
  exact deadlockFree_encode_iff wf

end Minerva.Process.Deadlock.TryEncoding

/-- info: 'Minerva.Process.Deadlock.TryEncoding.Represents.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.Represents.forward

/-- info: 'Minerva.Process.Deadlock.TryEncoding.Represents.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.Represents.backward

/-- info: 'Minerva.Process.Deadlock.TryEncoding.race_audit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.race_audit

/-- info: 'Minerva.Process.Deadlock.TryEncoding.race_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.race_free

/-- info: 'Minerva.Process.Deadlock.TryEncoding.race_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.race_held

/-- info: 'Minerva.Process.Deadlock.TryEncoding.final_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.final_iff

/-- info: 'Minerva.Process.Deadlock.TryEncoding.bisimulation_mover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.bisimulation_mover

/-- info: 'Minerva.Process.Deadlock.TryEncoding.bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.bisimulation

/-- info: 'Minerva.Process.Deadlock.TryEncoding.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.terminal_iff

/-- info: 'Minerva.Process.Deadlock.TryEncoding.stuck_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.stuck_iff

/-- info: 'Minerva.Process.Deadlock.TryEncoding.deadlockFree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.deadlockFree_iff

/-- info: 'Minerva.Process.Deadlock.TryEncoding.represents_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.represents_encode

/-- info: 'Minerva.Process.Deadlock.TryEncoding.deadlockFree_encode_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.deadlockFree_encode_iff

/-- info: 'Minerva.Process.Deadlock.TryEncoding.stuck_encode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.stuck_encode_iff

/-- info: 'Minerva.Process.Deadlock.TryEncoding.channels_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.channels_origin

/-- info: 'Minerva.Process.Deadlock.TryEncoding.mover_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.mover_left

/-- info: 'Minerva.Process.Deadlock.TryEncoding.mover_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryEncoding.mover_right

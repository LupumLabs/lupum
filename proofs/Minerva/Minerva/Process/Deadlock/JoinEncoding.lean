import Minerva.Process.Deadlock.Join
import Minerva.Process.Deadlock.Encoding

/-!
# Mixed mutex and join scripts as scoped processes

Mutex and completion channels occupy separate parts of one resource namespace.
Each thread exposes its completion in the continuation of its last operation;
an initially empty thread exposes it at the root. Completion needs no separate
administrative step. Repeated joins consume the same one-use output and then block.

The relation carries executed prefixes and the lifetime of spent completions.
Silent release requires well-formed ownership in the reverse correspondence.
These theorems relate models, not native Rust waits or `JoinHandle` panic behavior.
-/

namespace Minerva.Process.Deadlock.JoinEncoding

open MinervaOrder.Spine
open Minerva.Process.Scoped (Closure Environment Origin expose)
open Minerva.Process.Deadlock.Encoding (Token TokensOnly parallelAll restrictLocks)

variable {L Θ : Type*}

/-- Inputs consume a mutex token or completion; releases return a mutex token silently. -/
def thread : {n : ℕ} → (L ⊕ Θ → Fin n) → Θ → ℕ → ℕ →
    List (Join.Op L Θ) → Scoped.Process n
  | _, chan, own, t, p, [] =>
      .output ⟨3 * Nat.pair t p + 2⟩ (chan (.inr own)) (chan (.inr own)) .zero
  | _, chan, own, t, p, .acquire l :: rest =>
      .input ⟨Nat.pair t p⟩ (chan (.inl l))
        (thread (Fin.succ ∘ chan) own t (p + 1) rest)
  | _, chan, own, t, p, .release l :: rest =>
      .silent ⟨Nat.pair t p⟩
        (.parallel (.output ⟨3 * Nat.pair t p + 1⟩ (chan (.inl l)) (chan (.inl l)) .zero)
          (thread chan own t (p + 1) rest))
  | _, chan, own, t, p, .join j :: rest =>
      .input ⟨Nat.pair t p⟩ (chan (.inr j))
        (thread (Fin.succ ∘ chan) own t (p + 1) rest)

/-- Mutexes precede thread completions in the finite resource namespace. -/
def resourceSlot {k m : ℕ} : Fin k ⊕ Fin m → Fin (k + m)
  | .inl l => Fin.castAdd m l
  | .inr i => Fin.natAdd k i

def resourceOrigin {k m : ℕ} (resource : Fin k ⊕ Fin m) : Origin :=
  ⟨(resourceSlot resource).val⟩

/-- Restriction exposure reverses the environment indices. -/
def channel {k m : ℕ} (resource : Fin k ⊕ Fin m) : Fin (k + m) :=
  (resourceSlot resource).rev

/-- One initial free token per mutex and one completion-producing process per thread. -/
def encode {k m : ℕ} (P : Fin m → List (Join.Op (Fin k) (Fin m))) : Scoped.Process 0 :=
  restrictLocks (k + m) (.parallel
    (parallelAll ((List.finRange k).map fun l =>
      .output ⟨3 * l.val⟩ (channel (.inl l)) (channel (.inl l)) .zero))
    (parallelAll ((List.finRange m).map fun i => thread channel i i.val 0 (P i))))

/-! ## The state relation

Running heads and completed-thread outputs are separate inventories. A completion
is exposed once and disappears when joined; unjoined outputs count as final.
-/

/-- Empty scripts have no running closure; their completion belongs to its own inventory. -/
def ThreadRep (ch : L ⊕ Θ → Origin) (own : Θ) :
    List (Join.Op L Θ) → Multiset Closure → Prop
  | [], m => m = 0
  | w@(_ :: _), m =>
      ∃ (n : ℕ) (chan : L ⊕ Θ → Fin n) (env : Environment n) (t p : ℕ),
        (∀ r, env (chan r) = ch r) ∧ (expose (thread chan own t p w) env).active = m

/-- A finished, unjoined thread has exactly one completion output. -/
def CompletionRep (ch : L ⊕ Θ → Origin) (i : Θ) :
    List (Join.Op L Θ) → Bool → Multiset Closure → Prop
  | [], false, m => ∃ c, m = {c} ∧ Token ch (.inr i) c
  | _, _, m => m = 0

section Relation

variable [DecidableEq L] [Fintype L] [Fintype Θ]

/-- The lifetime invariant excludes spending a still-running thread's future completion. -/
def Represents (ch : L ⊕ Θ → Origin) (P : Θ → List (Join.Op L Θ)) (s : Join.State L Θ)
    (σ : Scoped.State) : Prop :=
  Join.Tracks P s ∧ Join.JoinedFinished s ∧
    ∃ (thr : Θ → Multiset Closure) (tok : L → Multiset Closure) (done : Θ → Multiset Closure),
      σ.active = (∑ i, thr i + ∑ l, tok l) + ∑ i, done i ∧
        (∀ i, ThreadRep ch i (s.program i) (thr i)) ∧
        (∀ l, Encoding.TokenRep (ch ∘ Sum.inl) l (s.holder l) (tok l)) ∧
        ∀ i, CompletionRep ch i (s.program i) (s.joined i) (done i)

end Relation

/-! ## Local facts -/

private theorem sum_update {ι α : Type*} [DecidableEq ι] [Fintype ι] (f : ι → Multiset α)
    (i : ι) (b : Multiset α) :
    ∑ j, Function.update f i b j = b + ∑ j, Function.update f i 0 j := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sum_update_of_mem (Finset.mem_univ i),
    zero_add]

private theorem sum_split {ι α : Type*} [DecidableEq ι] [Fintype ι] (f : ι → Multiset α)
    (i : ι) : ∑ j, f j = f i + ∑ j, Function.update f i 0 j := by
  conv_lhs => rw [← Function.update_eq_self i f]
  exact sum_update f i (f i)

private theorem sum_update_zero {ι α : Type*} [DecidableEq ι] [Fintype ι]
    (f : ι → Multiset α) (i : ι) (b : Multiset α) (hi : f i = 0) :
    ∑ j, Function.update f i b j = b + ∑ j, f j := by
  rw [sum_update, ← hi, Function.update_eq_self]

private theorem sum_one {ι α : Type*} [DecidableEq ι] [Fintype ι] {f : ι → Multiset α} {i : ι}
    {x : α} (hf : f i = {x}) (W : Multiset α) :
    ∑ j, f j + W = x ::ₘ (∑ j, Function.update f i 0 j + W) := by
  rw [sum_split f i, hf, Multiset.singleton_add, Multiset.cons_add]

private theorem token_output {R : Type*} {ch : R → Origin} {r : R} {c : Closure}
    (h : Token ch r c) :
    ∃ (n : ℕ) (id : Scoped.OutputId) (a b : Fin n) (env : Environment n),
      c = .output id a b .zero env := by
  obtain ⟨n, id, a, b, env, rfl, -⟩ := h
  exact ⟨n, id, a, b, env, rfl⟩

private theorem mem_tokens {ch : L ⊕ Θ → Origin} {holder : L → Option Θ} [Fintype L]
    {tok : L → Multiset Closure}
    (htok : ∀ l, Encoding.TokenRep (ch ∘ Sum.inl) l (holder l) (tok l)) {c : Closure}
    (hc : c ∈ ∑ l, tok l) : ∃ l, holder l = none ∧ tok l = {c} ∧ Token ch (.inl l) c := by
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

private theorem mem_completions {ch : L ⊕ Θ → Origin}
    {program : Θ → List (Join.Op L Θ)} {joined : Θ → Bool} [Fintype Θ]
    {done : Θ → Multiset Closure}
    (hdone : ∀ i, CompletionRep ch i (program i) (joined i) (done i)) {c : Closure}
    (hc : c ∈ ∑ i, done i) :
    ∃ i, program i = [] ∧ joined i = false ∧ done i = {c} ∧ Token ch (.inr i) c := by
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hc
  have hrep := hdone i
  cases hp : program i with
  | nil =>
    cases hj : joined i with
    | false =>
      rw [hp, hj] at hrep
      obtain ⟨c', hm, hc'⟩ := hrep
      rw [hm, Multiset.mem_singleton] at hi
      subst hi
      exact ⟨i, hp, hj, hm, hc'⟩
    | true =>
      simp only [hp, hj, CompletionRep] at hrep
      rw [hrep] at hi
      cases hi
  | cons op rest =>
    cases hj : joined i <;> simp only [hp, hj, CompletionRep] at hrep <;>
      rw [hrep] at hi <;> cases hi

private theorem completions_zero {ch : L ⊕ Θ → Origin} {i : Θ} {op : Join.Op L Θ}
    {rest : List (Join.Op L Θ)} {joined : Bool} {m : Multiset Closure}
    (h : CompletionRep ch i (op :: rest) joined m) : m = 0 := by
  cases joined <;> exact h

private theorem not_mem_threads_output {ch : L ⊕ Θ → Origin}
    {program : Θ → List (Join.Op L Θ)} [Fintype Θ] {thr : Θ → Multiset Closure}
    (hthr : ∀ i, ThreadRep ch i (program i) (thr i)) {n : ℕ} {id : Scoped.OutputId}
    {a b : Fin n} {body : Scoped.Process n} {env : Environment n} :
    Closure.output id a b body env ∉ ∑ i, thr i := by
  intro hc
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hc
  have hrep := hthr i
  cases hp : program i with
  | nil =>
    rw [hp] at hrep
    change thr i = 0 at hrep
    rw [hrep] at hi
    cases hi
  | cons op rest =>
    rw [hp] at hrep
    obtain ⟨n', chan, env', t, p, -, hm⟩ := hrep
    rw [← hm] at hi
    cases op <;> simp only [thread, expose, Scoped.State.pending, Multiset.mem_singleton] at hi <;>
      cases hi

private theorem threads_update [DecidableEq Θ] {ch : L ⊕ Θ → Origin}
    {program : Θ → List (Join.Op L Θ)} {thr : Θ → Multiset Closure}
    (hthr : ∀ j, ThreadRep ch j (program j) (thr j)) (i : Θ) {w : List (Join.Op L Θ)}
    {m : Multiset Closure} (hm : ThreadRep ch i w m) :
    ∀ j, ThreadRep ch j (Function.update program i w j) (Function.update thr i m j) := by
  intro j
  by_cases hj : j = i
  · subst j; simpa using hm
  · simpa [Function.update_of_ne hj] using hthr j

private theorem tokens_update [DecidableEq L] {ch : L ⊕ Θ → Origin}
    {holder : L → Option Θ} {tok : L → Multiset Closure}
    (htok : ∀ l, Encoding.TokenRep (ch ∘ Sum.inl) l (holder l) (tok l)) (l : L)
    {h : Option Θ} {m : Multiset Closure} (hm : Encoding.TokenRep (ch ∘ Sum.inl) l h m) :
    ∀ l', Encoding.TokenRep (ch ∘ Sum.inl) l' (Function.update holder l h l')
      (Function.update tok l m l') := by
  intro l'
  by_cases hl : l' = l
  · subst l'; simpa using hm
  · simpa [Function.update_of_ne hl] using htok l'

private theorem completions_update_program [DecidableEq Θ] {ch : L ⊕ Θ → Origin}
    {program : Θ → List (Join.Op L Θ)} {joined : Θ → Bool} {done : Θ → Multiset Closure}
    (hdone : ∀ j, CompletionRep ch j (program j) (joined j) (done j)) (i : Θ)
    {w : List (Join.Op L Θ)} {m : Multiset Closure}
    (hm : CompletionRep ch i w (joined i) m) :
    ∀ j, CompletionRep ch j (Function.update program i w j) (joined j)
      (Function.update done i m j) := by
  intro j
  by_cases hj : j = i
  · subst j; simpa using hm
  · simpa [Function.update_of_ne hj] using hdone j

private theorem completions_spend [DecidableEq Θ] {ch : L ⊕ Θ → Origin}
    {program : Θ → List (Join.Op L Θ)} {joined : Θ → Bool} {done : Θ → Multiset Closure}
    (hdone : ∀ j, CompletionRep ch j (program j) (joined j) (done j)) (i : Θ) :
    ∀ j, CompletionRep ch j (program j) (Function.update joined i true j)
      (Function.update done i 0 j) := by
  intro j
  by_cases hj : j = i
  · subst j; cases program i <;> simp [CompletionRep]
  · simpa [Function.update_of_ne hj] using hdone j

/-- A continuation exposes its running head or its completion in the same step. -/
private theorem tail_parts {ch : L ⊕ Θ → Origin} {n : ℕ} {chan : L ⊕ Θ → Fin n}
    {env : Environment n} (hchan : ∀ r, env (chan r) = ch r) (i : Θ) (t p : ℕ)
    (w : List (Join.Op L Θ)) :
    ∃ (work done : Multiset Closure),
      (expose (thread chan i t p w) env).active = work + done ∧
        ThreadRep ch i w work ∧ CompletionRep ch i w false done := by
  cases w with
  | nil =>
    refine ⟨0, {.output ⟨3 * Nat.pair t p + 2⟩ (chan (.inr i)) (chan (.inr i)) .zero env},
      by simp [thread, expose, Scoped.State.pending], rfl, ?_⟩
    exact ⟨_, rfl, n, _, _, _, env, rfl, hchan (.inr i)⟩
  | cons op rest =>
    exact ⟨(expose (thread chan i t p (op :: rest)) env).active, 0, by simp,
      ⟨n, chan, env, t, p, hchan, rfl⟩, rfl⟩

private theorem lift_resolves {ch : L ⊕ Θ → Origin} {n : ℕ} {chan : L ⊕ Θ → Fin n}
    {env : Environment n} (hchan : ∀ r, env (chan r) = ch r) (value : Origin) :
    ∀ r, (env.extend value) ((Fin.succ ∘ chan) r) = ch r :=
  fun r => hchan r

private theorem running_unspent {s : Join.State L Θ} (hs : Join.JoinedFinished s) {i : Θ}
    {op : Join.Op L Θ} {rest : List (Join.Op L Θ)} (hi : s.program i = op :: rest) :
    s.joined i = false := by
  cases hj : s.joined i with
  | false => rfl
  | true => have := hs i hj; simp [hi] at this

/-! ## Designation -/

section Designation

variable [DecidableEq L] [Fintype L] [Fintype Θ] {ch : L ⊕ Θ → Origin}
  {P : Θ → List (Join.Op L Θ)} {s : Join.State L Θ} {σ : Scoped.State}

/-- Unspent completion outputs and free mutex tokens are final observations. -/
theorem final_iff (hr : Represents ch P s σ) : Join.Final s ↔ TokensOnly σ := by
  obtain ⟨-, -, thr, tok, done, hσ, hthr, htok, hdone⟩ := hr
  constructor
  · intro hfinal c hc
    rw [hσ] at hc
    rcases Multiset.mem_add.mp hc with hc | hc
    · rcases Multiset.mem_add.mp hc with hc | hc
      · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hc
        have hrep := hthr i
        rw [hfinal i] at hrep
        change thr i = 0 at hrep
        rw [hrep] at hi
        cases hi
      · obtain ⟨l, -, -, ht⟩ := mem_tokens htok hc
        exact token_output ht
    · obtain ⟨i, -, -, -, ht⟩ := mem_completions hdone hc
      exact token_output ht
  · intro honly i
    have hsub : ∀ c ∈ thr i, c ∈ σ.active := fun c hc => by
      rw [hσ]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
        (Or.inl (Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hc⟩))))
    cases hp : s.program i with
    | nil => rfl
    | cons op rest =>
      exfalso
      have hrep := hthr i
      rw [hp] at hrep
      obtain ⟨n, chan, env, t, p, -, hm⟩ := hrep
      cases op <;> simp only [thread, expose, Scoped.State.pending] at hm <;>
        obtain ⟨_, _, _, _, _, h⟩ := honly _ (hsub _ (hm ▸ Multiset.mem_singleton_self _)) <;>
        cases h

end Designation

/-! ## Step correspondence -/

private theorem sum_pair {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ]
    [Fintype ι] [Fintype κ] {f : ι → Multiset α} {g : κ → Multiset α} {i : ι} {j : κ}
    {x y : α} (hf : f i = {y}) (hg : g j = {x}) (W : Multiset α) :
    (∑ a, f a + ∑ b, g b) + W =
      x ::ₘ y ::ₘ ((∑ a, Function.update f i 0 a + ∑ b, Function.update g j 0 b) + W) := by
  rw [sum_split f i, sum_split g j, hf, hg, Multiset.singleton_add, Multiset.singleton_add]
  simp only [Multiset.cons_add, Multiset.add_cons]

private def Available (s : Join.State L Θ) : L ⊕ Θ → Prop
  | .inl l => s.holder l = none
  | .inr i => s.program i = [] ∧ s.joined i = false

private theorem mem_inventory {ch : L ⊕ Θ → Origin} {s : Join.State L Θ}
    [Fintype L] [Fintype Θ] {tok : L → Multiset Closure} {done : Θ → Multiset Closure}
    (htok : ∀ l, Encoding.TokenRep (ch ∘ Sum.inl) l (s.holder l) (tok l))
    (hdone : ∀ i, CompletionRep ch i (s.program i) (s.joined i) (done i)) {c : Closure}
    (hc : c ∈ ∑ l, tok l + ∑ i, done i) :
    ∃ r, Available s r ∧ Sum.elim tok done r = {c} ∧ Token ch r c := by
  rcases Multiset.mem_add.mp hc with hc | hc
  · obtain ⟨l, hfree, hm, ht⟩ := mem_tokens htok hc
    exact ⟨.inl l, hfree, hm, ht⟩
  · obtain ⟨i, hprog, hfree, hm, ht⟩ := mem_completions hdone hc
    exact ⟨.inr i, ⟨hprog, hfree⟩, hm, ht⟩

private theorem not_mem_inventory_silent {ch : L ⊕ Θ → Origin} {s : Join.State L Θ}
    [Fintype L] [Fintype Θ] {tok : L → Multiset Closure} {done : Θ → Multiset Closure}
    (htok : ∀ l, Encoding.TokenRep (ch ∘ Sum.inl) l (s.holder l) (tok l))
    (hdone : ∀ i, CompletionRep ch i (s.program i) (s.joined i) (done i))
    {n : ℕ} {id : Scoped.SilentId} {body : Scoped.Process n} {env : Environment n} :
    Closure.silent id body env ∉ ∑ l, tok l + ∑ i, done i := by
  intro hc
  obtain ⟨r, -, -, ht⟩ := mem_inventory htok hdone hc
  obtain ⟨_, _, _, _, _, heq⟩ := token_output ht
  cases heq

private theorem not_mem_inventory_input {ch : L ⊕ Θ → Origin} {s : Join.State L Θ}
    [Fintype L] [Fintype Θ] {tok : L → Multiset Closure} {done : Θ → Multiset Closure}
    (htok : ∀ l, Encoding.TokenRep (ch ∘ Sum.inl) l (s.holder l) (tok l))
    (hdone : ∀ i, CompletionRep ch i (s.program i) (s.joined i) (done i))
    {n : ℕ} {id : Scoped.InputId} {a : Fin n} {body : Scoped.Process (n + 1)}
    {env : Environment n} : Closure.input id a body env ∉ ∑ l, tok l + ∑ i, done i := by
  intro hc
  obtain ⟨r, -, -, ht⟩ := mem_inventory htok hdone hc
  obtain ⟨_, _, _, _, _, heq⟩ := token_output ht
  cases heq

section Steps

variable [DecidableEq L] [DecidableEq Θ] [Fintype L] [Fintype Θ] {ch : L ⊕ Θ → Origin}
  {P : Θ → List (Join.Op L Θ)}

/-- Each script operation is one scoped step, including exposure of its final completion. -/
theorem Represents.forward {s s' : Join.State L Θ} {σ : Scoped.State} {i : Θ}
    (hr : Represents ch P s σ) (h : Join.system.step s i s') :
    ∃ a σ', Scoped.system.step σ a σ' ∧ Represents ch P s' σ' := by
  obtain ⟨htr, hfin, thr, tok, done, hσ, hthr, htok, hdone⟩ := hr
  have htr' := htr.step h
  have hfin' := hfin.step h
  rcases Join.fire_eq_some_iff.mp h with
    ⟨l, rest, hprog, hfree, rfl⟩ | ⟨l, rest, hprog, hheld, rfl⟩ |
      ⟨j, rest, hprog, hjdone, hjfree, rfl⟩
  · have hrep := hthr i
    rw [hprog] at hrep
    obtain ⟨n, chan, env, t, p, hchan, hm⟩ := hrep
    change {.input ⟨Nat.pair t p⟩ (chan (.inl l))
      (thread (Fin.succ ∘ chan) i t (p + 1) rest) env} = thr i at hm
    have hown := running_unspent hfin hprog
    have hi0 : done i = 0 := by
      have := hdone i
      rw [hprog] at this
      exact completions_zero this
    have htokl := htok l
    rw [hfree] at htokl
    obtain ⟨c, hc, n', id, a, b, envT, rfl, ha⟩ := htokl
    let next := thread (Fin.succ ∘ chan) i t (p + 1) rest
    obtain ⟨work, completed, htail, hwork, hcompleted⟩ :=
      tail_parts (lift_resolves hchan (envT b)) i t (p + 1) rest
    let frame : Scoped.State :=
      ⟨(∑ u, Function.update thr i 0 u + ∑ v, Function.update tok l 0 v) + ∑ u, done u,
        σ.allocated⟩
    have hσeq : σ = ((Scoped.State.pending (.output id a b .zero envT)).merge
        (Scoped.State.pending (.input ⟨Nat.pair t p⟩ (chan (.inl l)) next env))).merge frame := by
      cases σ with
      | mk active allocated =>
        simp only [Scoped.State.merge, Scoped.State.pending, frame] at hσ ⊢
        rw [hσ, sum_pair hm.symm hc]
        simp [Multiset.singleton_add, next]
    refine ⟨.communicate id ⟨Nat.pair t p⟩,
      ((expose .zero envT).merge (expose next (env.extend (envT b)))).merge frame, ?_, ?_⟩
    · rw [hσeq]
      exact Scoped.Step.communicate id ⟨Nat.pair t p⟩ a b (chan (.inl l)) .zero next
        envT env frame (ha.trans (hchan (.inl l)).symm)
    · refine ⟨htr', hfin', Function.update thr i work, Function.update tok l 0,
        Function.update done i completed, ?_, threads_update hthr i hwork,
        tokens_update htok l rfl, completions_update_program hdone i ?_⟩
      · rw [sum_update thr i, sum_update_zero done i completed hi0]
        simp only [Scoped.State.merge, frame, expose, zero_add, next]
        rw [htail]
        abel
      · simpa [hown] using hcompleted
  · have hrep := hthr i
    rw [hprog] at hrep
    obtain ⟨n, chan, env, t, p, hchan, hm⟩ := hrep
    let token : Closure :=
      .output ⟨3 * Nat.pair t p + 1⟩ (chan (.inl l)) (chan (.inl l)) .zero env
    let body : Scoped.Process n :=
      .parallel (.output ⟨3 * Nat.pair t p + 1⟩ (chan (.inl l)) (chan (.inl l)) .zero)
        (thread chan i t (p + 1) rest)
    change {.silent ⟨Nat.pair t p⟩ body env} = thr i at hm
    have hown := running_unspent hfin hprog
    have hi0 : done i = 0 := by
      have := hdone i
      rw [hprog] at this
      exact completions_zero this
    have hl0 : tok l = 0 := by
      have := htok l
      rw [hheld] at this
      exact this
    obtain ⟨work, completed, htail, hwork, hcompleted⟩ := tail_parts hchan i t (p + 1) rest
    let frame : Scoped.State :=
      ⟨(∑ u, Function.update thr i 0 u + ∑ v, tok v) + ∑ u, done u, σ.allocated⟩
    have hσeq : σ = (Scoped.State.pending (.silent ⟨Nat.pair t p⟩ body env)).merge frame := by
      cases σ with
      | mk active allocated =>
        simp only [Scoped.State.merge, Scoped.State.pending, frame] at hσ ⊢
        rw [hσ, add_assoc, sum_one hm.symm]
        simp [Multiset.singleton_add, add_assoc]
    refine ⟨.silent ⟨Nat.pair t p⟩, (expose body env).merge frame, ?_, ?_⟩
    · rw [hσeq]
      exact Scoped.Step.silent ⟨Nat.pair t p⟩ body env frame
    · refine ⟨htr', hfin', Function.update thr i work, Function.update tok l {token},
        Function.update done i completed, ?_, threads_update hthr i hwork,
        tokens_update htok l ⟨token, rfl, n, _, _, _, env, rfl, hchan (.inl l)⟩,
        completions_update_program hdone i ?_⟩
      · rw [sum_update thr i, sum_update_zero tok l {token} hl0,
          sum_update_zero done i completed hi0]
        simp only [Scoped.State.merge, body, frame, expose, Scoped.State.pending]
        rw [htail]
        dsimp [token]
        simp only [← Multiset.singleton_add]
        abel
      · simpa [hown] using hcompleted
  · have hrep := hthr i
    rw [hprog] at hrep
    obtain ⟨n, chan, env, t, p, hchan, hm⟩ := hrep
    change {.input ⟨Nat.pair t p⟩ (chan (.inr j))
      (thread (Fin.succ ∘ chan) i t (p + 1) rest) env} = thr i at hm
    have hji : j ≠ i := by
      intro heq
      subst j
      simp [hprog] at hjdone
    have hown := running_unspent hfin hprog
    have hi0 : done i = 0 := by
      have := hdone i
      rw [hprog] at this
      exact completions_zero this
    have hdonej := hdone j
    rw [hjdone, hjfree] at hdonej
    obtain ⟨c, hc, n', id, a, b, envT, rfl, ha⟩ := hdonej
    let next := thread (Fin.succ ∘ chan) i t (p + 1) rest
    obtain ⟨work, completed, htail, hwork, hcompleted⟩ :=
      tail_parts (lift_resolves hchan (envT b)) i t (p + 1) rest
    let frame : Scoped.State :=
      ⟨(∑ u, Function.update thr i 0 u + ∑ v, tok v) +
        ∑ u, Function.update done j 0 u, σ.allocated⟩
    have hsum : (∑ u, thr u + ∑ v, tok v) + ∑ u, done u =
        .output id a b .zero envT ::ₘ
          .input ⟨Nat.pair t p⟩ (chan (.inr j)) next env ::ₘ frame.active := by
      have := sum_pair hm.symm hc (∑ v, tok v)
      dsimp [frame, next] at this ⊢
      convert this using 1 <;> ac_rfl
    have hσeq : σ = ((Scoped.State.pending (.output id a b .zero envT)).merge
        (Scoped.State.pending (.input ⟨Nat.pair t p⟩ (chan (.inr j)) next env))).merge frame := by
      cases σ with
      | mk active allocated =>
        simp only [Scoped.State.merge, Scoped.State.pending, frame] at hσ ⊢
        rw [hσ, hsum]
        simp [Multiset.singleton_add, frame]
    refine ⟨.communicate id ⟨Nat.pair t p⟩,
      ((expose .zero envT).merge (expose next (env.extend (envT b)))).merge frame, ?_, ?_⟩
    · rw [hσeq]
      exact Scoped.Step.communicate id ⟨Nat.pair t p⟩ a b (chan (.inr j)) .zero next
        envT env frame (ha.trans (hchan (.inr j)).symm)
    · refine ⟨htr', hfin', Function.update thr i work, tok,
        Function.update (Function.update done j 0) i completed, ?_, threads_update hthr i hwork,
        htok, completions_update_program (completions_spend hdone j) i ?_⟩
      · have hi0' : Function.update done j 0 i = 0 := by
          simpa [Ne.symm hji] using hi0
        rw [sum_update thr i, sum_update_zero (Function.update done j 0) i completed hi0']
        simp only [Scoped.State.merge, frame, expose, zero_add, next]
        rw [htail]
        abel
      · simpa [Ne.symm hji, hown] using hcompleted

/-- Every scoped step is one script operation. `WF` supplies release ownership. -/
theorem Represents.backward (hch : Function.Injective ch) (wf : Join.WF P)
    {s : Join.State L Θ} {σ σ' : Scoped.State} {a : Scoped.Action}
    (hr : Represents ch P s σ) (h : Scoped.system.step σ a σ') :
    ∃ i s', Join.system.step s i s' ∧ Represents ch P s' σ' := by
  obtain ⟨htr, hfin, thr, tok, done, hσ, hthr, htok, hdone⟩ := hr
  cases h with
  | silent id body env frame =>
    have hσ' : Closure.silent id body env ::ₘ frame.active =
        ∑ i, thr i + (∑ l, tok l + ∑ i, done i) := by
      rw [← add_assoc, ← hσ]
      simp [Scoped.State.merge, Scoped.State.pending, Multiset.singleton_add]
    have hmem : Closure.silent id body env ∈ ∑ i, thr i := by
      have hc : Closure.silent id body env ∈ ∑ i, thr i + (∑ l, tok l + ∑ i, done i) := by
        rw [← hσ']
        exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_add.mp hc with hc | hc
      · exact hc
      · exact absurd hc (not_mem_inventory_silent htok hdone)
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hmem
    have hrep := hthr i
    cases hp : s.program i with
    | nil =>
      rw [hp] at hrep
      change thr i = 0 at hrep
      rw [hrep] at hi
      cases hi
    | cons op rest =>
      rw [hp] at hrep
      obtain ⟨n, chan, env', t, p, hchan, hm⟩ := hrep
      cases op with
      | acquire l =>
        simp only [thread, expose, Scoped.State.pending] at hm
        rw [← hm, Multiset.mem_singleton] at hi
        cases hi
      | join j =>
        simp only [thread, expose, Scoped.State.pending] at hm
        rw [← hm, Multiset.mem_singleton] at hi
        cases hi
      | release l =>
        simp only [thread, expose, Scoped.State.pending] at hm
        rw [← hm, Multiset.mem_singleton] at hi
        have hframe := hσ'
        rw [sum_one hm.symm _, hi] at hframe
        replace hframe := (Multiset.cons_inj_right _).mp hframe
        cases hi
        obtain ⟨u, hP, hH⟩ := htr.program i
        rw [hp] at hP
        have hheld : s.holder l = some i := (hH l).mpr (wf i u l rest hP)
        have hfire : Join.fire s i = some
            ⟨Function.update s.program i rest, Function.update s.holder l none, s.joined⟩ :=
          Join.fire_eq_some_iff.mpr (Or.inr (Or.inl ⟨l, rest, hp, hheld, rfl⟩))
        have hown := running_unspent hfin hp
        have hi0 : done i = 0 := by
          have := hdone i
          rw [hp] at this
          exact completions_zero this
        have hl0 : tok l = 0 := by
          have := htok l
          rw [hheld] at this
          exact this
        obtain ⟨work, completed, htail, hwork, hcompleted⟩ :=
          tail_parts hchan i t (p + 1) rest
        let token : Closure :=
          .output ⟨3 * Nat.pair t p + 1⟩ (chan (.inl l)) (chan (.inl l)) .zero env
        refine ⟨i, _, hfire, htr.step hfire, hfin.step hfire,
          Function.update thr i work, Function.update tok l {token},
          Function.update done i completed, ?_, threads_update hthr i hwork,
          tokens_update htok l ⟨token, rfl, _, _, _, _, env, rfl, hchan (.inl l)⟩,
          completions_update_program hdone i ?_⟩
        · rw [sum_update thr i, sum_update_zero tok l {token} hl0,
            sum_update_zero done i completed hi0]
          simp only [Scoped.State.merge, hframe, expose, Scoped.State.pending]
          rw [htail]
          dsimp [token]
          simp only [← Multiset.singleton_add]
          abel
        · simpa [hown] using hcompleted
  | communicate out inp subject payload receiver left right sender recipient frame compatible =>
    have hσ' : Closure.output out subject payload left sender ::ₘ
        Closure.input inp receiver right recipient ::ₘ frame.active =
          ∑ i, thr i + (∑ l, tok l + ∑ i, done i) := by
      rw [← add_assoc, ← hσ]
      simp [Scoped.State.merge, Scoped.State.pending, Multiset.singleton_add]
    have hout : Closure.output out subject payload left sender ∈
        ∑ l, tok l + ∑ i, done i := by
      have hc : Closure.output out subject payload left sender ∈
          ∑ i, thr i + (∑ l, tok l + ∑ i, done i) := by
        rw [← hσ']
        exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_add.mp hc with hc | hc
      · exact absurd hc (not_mem_threads_output hthr)
      · exact hc
    have hin : Closure.input inp receiver right recipient ∈ ∑ i, thr i := by
      have hc : Closure.input inp receiver right recipient ∈
          ∑ i, thr i + (∑ l, tok l + ∑ i, done i) := by
        rw [← hσ']
        exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      rcases Multiset.mem_add.mp hc with hc | hc
      · exact hc
      · exact absurd hc (not_mem_inventory_input htok hdone)
    obtain ⟨r, hready, hinventory, htoken⟩ := mem_inventory htok hdone hout
    obtain ⟨_, _, _, _, _, htokeq, hsub⟩ := htoken
    cases htokeq
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hin
    have hrep := hthr i
    cases hp : s.program i with
    | nil =>
      rw [hp] at hrep
      change thr i = 0 at hrep
      rw [hrep] at hi
      cases hi
    | cons op rest =>
      rw [hp] at hrep
      obtain ⟨n, chan, env, t, p, hchan, hm⟩ := hrep
      have hown := running_unspent hfin hp
      have hi0 : done i = 0 := by
        have := hdone i
        rw [hp] at this
        exact completions_zero this
      cases op with
      | release l =>
        simp only [thread, expose, Scoped.State.pending] at hm
        rw [← hm, Multiset.mem_singleton] at hi
        cases hi
      | acquire l =>
        simp only [thread, expose, Scoped.State.pending] at hm
        rw [← hm, Multiset.mem_singleton] at hi
        cases hi
        have hrkey : .inl l = r :=
          hch ((hchan (.inl l)).symm.trans (compatible.symm.trans hsub))
        subst r
        change s.holder l = none at hready
        change tok l = {.output out subject payload .zero sender} at hinventory
        have hframe := hσ'
        rw [← add_assoc, sum_pair hm.symm hinventory] at hframe
        replace hframe := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hframe)
        have hfire : Join.fire s i = some
            ⟨Function.update s.program i rest, Function.update s.holder l (some i), s.joined⟩ :=
          Join.fire_eq_some_iff.mpr (Or.inl ⟨l, rest, hp, hready, rfl⟩)
        obtain ⟨work, completed, htail, hwork, hcompleted⟩ :=
          tail_parts (lift_resolves hchan (sender payload)) i t (p + 1) rest
        refine ⟨i, _, hfire, htr.step hfire, hfin.step hfire,
          Function.update thr i work, Function.update tok l 0,
          Function.update done i completed, ?_, threads_update hthr i hwork,
          tokens_update htok l rfl, completions_update_program hdone i ?_⟩
        · rw [sum_update thr i, sum_update_zero done i completed hi0]
          simp only [Scoped.State.merge, hframe, expose, zero_add]
          rw [htail]
          abel
        · simpa [hown] using hcompleted
      | join j =>
        simp only [thread, expose, Scoped.State.pending] at hm
        rw [← hm, Multiset.mem_singleton] at hi
        cases hi
        have hrkey : .inr j = r :=
          hch ((hchan (.inr j)).symm.trans (compatible.symm.trans hsub))
        subst r
        change s.program j = [] ∧ s.joined j = false at hready
        change done j = {.output out subject payload .zero sender} at hinventory
        have hji : j ≠ i := by
          intro heq
          subst j
          simp [hp] at hready
        have hsum : ∑ u, thr u + (∑ v, tok v + ∑ u, done u) =
            .output out subject payload .zero sender ::ₘ
              .input ⟨Nat.pair t p⟩ (chan (.inr j))
                (thread (Fin.succ ∘ chan) i t (p + 1) rest) recipient ::ₘ
                  ((∑ u, Function.update thr i 0 u + ∑ v, tok v) +
                    ∑ u, Function.update done j 0 u) := by
          have := sum_pair hm.symm hinventory (∑ v, tok v)
          convert this using 1 <;> ac_rfl
        have hframe := hσ'
        rw [hsum] at hframe
        replace hframe := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hframe)
        have hfire : Join.fire s i = some
            ⟨Function.update s.program i rest, s.holder, Function.update s.joined j true⟩ :=
          Join.fire_eq_some_iff.mpr (Or.inr (Or.inr ⟨j, rest, hp, hready.1, hready.2, rfl⟩))
        obtain ⟨work, completed, htail, hwork, hcompleted⟩ :=
          tail_parts (lift_resolves hchan (sender payload)) i t (p + 1) rest
        refine ⟨i, _, hfire, htr.step hfire, hfin.step hfire,
          Function.update thr i work, tok,
          Function.update (Function.update done j 0) i completed, ?_, threads_update hthr i hwork,
          htok, completions_update_program (completions_spend hdone j) i ?_⟩
        · have hi0' : Function.update done j 0 i = 0 := by
            simpa [Ne.symm hji] using hi0
          rw [sum_update thr i, sum_update_zero (Function.update done j 0) i completed hi0']
          simp only [Scoped.State.merge, hframe, expose, zero_add]
          rw [htail]
          abel
        · simpa [Ne.symm hji, hown] using hcompleted

end Steps

/-! ## Transport -/

section Transport

variable [DecidableEq L] [DecidableEq Θ] [Fintype L] [Fintype Θ] {ch : L ⊕ Θ → Origin}
  {P : Θ → List (Join.Op L Θ)}

/-- Erasing occurrence labels gives a strong bisimulation for `WF` scripts. -/
theorem bisimulation (hch : Function.Injective ch) (wf : Join.WF P) :
    Bisimulation (Join.system.relabel fun _ : Θ => ())
      (Scoped.system.relabel fun _ : Scoped.Action => ()) (Represents ch P) := by
  constructor
  · rintro s σ hr _ s' ⟨i, h, -⟩
    obtain ⟨a, σ', hσ, hr'⟩ := hr.forward h
    exact ⟨σ', ⟨a, hσ, rfl⟩, hr'⟩
  · rintro σ s hr _ σ' ⟨a, h, -⟩
    obtain ⟨i, s', hs, hr'⟩ := Represents.backward hch wf hr h
    exact ⟨s', ⟨i, hs, rfl⟩, hr'⟩

/-- Related states are stuck together, with residual token outputs designated final. -/
theorem stuck_iff (hch : Function.Injective ch) (wf : Join.WF P) {s : Join.State L Θ}
    {σ : Scoped.State} (hr : Represents ch P s σ) :
    Stuck Join.system Join.Final s ↔ Stuck Scoped.system TokensOnly σ := by
  rw [← relabel_stuck_iff Join.system (fun _ => ()),
    ← relabel_stuck_iff Scoped.system (fun _ => ())]
  exact bisimulation_stuck_iff (bisimulation hch wf) (fun _ _ h _ => final_iff h) hr

/-- Deadlock freedom agrees for related states; repeated joins need no linearity premise. -/
theorem deadlockFree_iff (hch : Function.Injective ch) (wf : Join.WF P)
    {s : Join.State L Θ} {σ : Scoped.State} (hr : Represents ch P s σ) :
    DeadlockFree Join.system Join.Final s ↔ DeadlockFree Scoped.system TokensOnly σ := by
  rw [← relabel_deadlockFree_iff Join.system (fun _ => ()),
    ← relabel_deadlockFree_iff Scoped.system (fun _ => ())]
  exact bisimulation_deadlockFree_iff (bisimulation hch wf) (fun _ _ h _ => final_iff h) hr

end Transport

/-! ## The encoded root -/

/-- Distinct mutex and completion resources have distinct origins. -/
theorem resourceOrigin_injective {k m : ℕ} :
    Function.Injective (@resourceOrigin k m) := by
  intro a b h
  have heq : (resourceSlot a).val = (resourceSlot b).val := congrArg Origin.index h
  cases a with
  | inl l =>
    cases b with
    | inl l' =>
      congr 1
      exact Fin.ext heq
    | inr i =>
      simp only [resourceSlot, Fin.val_castAdd, Fin.val_natAdd] at heq
      have := l.isLt
      omega
  | inr i =>
    cases b with
    | inl l =>
      simp only [resourceSlot, Fin.val_castAdd, Fin.val_natAdd] at heq
      have := l.isLt
      omega
    | inr i' =>
      congr 1
      apply Fin.ext
      simp only [resourceSlot, Fin.val_natAdd] at heq
      omega

private theorem lockEnv_extend (k : ℕ) :
    (Encoding.lockEnv k).extend ⟨k⟩ = Encoding.lockEnv (k + 1) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Encoding.lockEnv, Scoped.Environment.extend]
  · simp only [Encoding.lockEnv, Scoped.Environment.extend, Fin.cases_succ, Fin.val_rev,
      Fin.val_succ]
    congr 1
    omega

private theorem expose_restrictLocks (k : ℕ) (p : Scoped.Process k) :
    (expose (restrictLocks k p) Fin.elim0).active =
      (expose p (Encoding.lockEnv k)).active := by
  induction k with
  | zero =>
    have : (Fin.elim0 : Environment 0) = Encoding.lockEnv 0 := funext fun j => j.elim0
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

/-- Exposure relates the roots directly, including completions of initially empty threads. -/
theorem represents_encode {k m : ℕ} (P : Fin m → List (Join.Op (Fin k) (Fin m))) :
    Represents resourceOrigin P (Join.root P) (expose (encode P) Fin.elim0) := by
  have hchan : ∀ r : Fin k ⊕ Fin m,
      Encoding.lockEnv (k + m) (channel r) = resourceOrigin r := by
    intro r
    simp [Encoding.lockEnv, channel, resourceOrigin]
  choose thr done hparts hthr hdone using fun i => tail_parts hchan i i.val 0 (P i)
  refine ⟨Join.tracks_root P, Join.joinedFinished_root P, thr,
    fun l => {.output ⟨3 * l.val⟩ (channel (.inl l)) (channel (.inl l)) .zero
      (Encoding.lockEnv (k + m))}, done, ?_, ?_, ?_, ?_⟩
  · rw [encode, expose_restrictLocks]
    simp only [expose, Scoped.State.merge, expose_parallelAll, List.map_map, Function.comp_def,
      Scoped.State.pending, ← Fin.sum_univ_def]
    simp_rw [hparts]
    rw [Finset.sum_add_distrib]
    abel
  · intro i
    exact hthr i
  · intro l
    exact ⟨_, rfl, k + m, _, _, _, Encoding.lockEnv (k + m), rfl, hchan (.inl l)⟩
  · intro i
    exact hdone i

/-- A finite `WF` mixed-script root and its encoding have the same deadlock freedom. -/
theorem deadlockFree_encode_iff {k m : ℕ} {P : Fin m → List (Join.Op (Fin k) (Fin m))}
    (wf : Join.WF P) :
    DeadlockFree Join.system Join.Final (Join.root P) ↔
      DeadlockFree Scoped.system TokensOnly (expose (encode P) Fin.elim0) :=
  deadlockFree_iff resourceOrigin_injective wf (represents_encode P)

/-- Reachable stuck states agree between a finite `WF` script root and its encoding. -/
theorem stuck_encode_iff {k m : ℕ} {P : Fin m → List (Join.Op (Fin k) (Fin m))}
    (wf : Join.WF P) :
    Join.system.closure (Stuck Join.system Join.Final) (Join.root P) ↔
      Scoped.system.closure (Stuck Scoped.system TokensOnly) (expose (encode P) Fin.elim0) := by
  rw [← not_iff_not, ← deadlockFree_iff_not_closure_stuck, ← deadlockFree_iff_not_closure_stuck]
  exact deadlockFree_encode_iff wf

end Minerva.Process.Deadlock.JoinEncoding

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.final_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.final_iff

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.Represents.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.Represents.forward

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.Represents.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.Represents.backward

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.bisimulation

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.stuck_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.stuck_iff

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.deadlockFree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.deadlockFree_iff

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.resourceOrigin_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.resourceOrigin_injective

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.represents_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.represents_encode

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.deadlockFree_encode_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.deadlockFree_encode_iff

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.stuck_encode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.stuck_encode_iff

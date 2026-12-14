import Minerva.Process.Deadlock.JoinCompletionAdmission

/-!
# Completion retirement and the represented joined state

Checked subjects recover designated output identities from the existing state
relation, whose thread and token witnesses need not retain source coordinates.
Raw source paths then relate occurrence retirement to the model's joined flag.
These laws concern finite scripts and do not identify native handles or owners.
-/

namespace Minerva.Process.Deadlock.JoinEncoding

open Minerva.Process
open Scoped.Completion

private theorem safe_thread_pending {k m q n : ℕ} (ports : Ports q) (i : Fin q)
    (target own : Fin m) (origin : (ports i).origin = resourceOrigin (k := k) (.inr target))
    (chan : Fin k ⊕ Fin m → Fin n) (env : SubjectEnvironment n)
    (resolves : ∀ r, env (chan r) = some (resourceOrigin r)) (t p : ℕ)
    (w : List (Join.Op (Fin k) (Fin m)))
    (safe : SafeProcess ports (thread chan own t p w) env) :
    Scoped.Prefix.output (ports i).producer ∈ (thread chan own t p w).prefixes ↔ own = target := by
  induction w generalizing n chan env p with
  | nil =>
    have allowed : AllowedSubject ports (.output ⟨3 * Nat.pair t p + 2⟩)
        (some (resourceOrigin (k := k) (.inr own))) := by
      simpa only [resolves] using safe.1
    have named := allowed.output_subject_iff i
    rw [origin] at named
    have associated : (⟨3 * Nat.pair t p + 2⟩ : Scoped.OutputId) = (ports i).producer ↔
        own = target := by
      rw [named]
      exact ⟨fun h => Sum.inr.inj (resourceOrigin_injective h), fun h => h ▸ rfl⟩
    change Scoped.Prefix.output (ports i).producer ∈
      {Scoped.Prefix.output ⟨3 * Nat.pair t p + 2⟩} ↔ own = target
    rw [Multiset.mem_singleton, Scoped.Prefix.output.injEq]
    exact eq_comm.trans associated
  | cons op rest ih =>
    cases op with
    | acquire lock =>
      have lifted : ∀ r, (env.extend none) ((Fin.succ ∘ chan) r) = some (resourceOrigin r) :=
        fun r => resolves r
      simpa only [thread, Scoped.Process.prefixes, Multiset.mem_cons,
        reduceCtorEq, false_or] using
        ih (Fin.succ ∘ chan) (env.extend none) lifted (p + 1) safe.2
    | join joined =>
      have lifted : ∀ r, (env.extend none) ((Fin.succ ∘ chan) r) = some (resourceOrigin r) :=
        fun r => resolves r
      simpa only [thread, Scoped.Process.prefixes, Multiset.mem_cons,
        reduceCtorEq, false_or] using
        ih (Fin.succ ∘ chan) (env.extend none) lifted (p + 1) safe.2
    | release lock =>
      have allowed : AllowedSubject ports (.output ⟨3 * Nat.pair t p + 1⟩)
          (some (resourceOrigin (m := m) (.inl lock))) := by
        simpa only [resolves] using safe.1.1
      have other : (⟨3 * Nat.pair t p + 1⟩ : Scoped.OutputId) ≠ (ports i).producer := by
        intro named
        have same := (allowed.output_subject_iff i).mp named
        rw [origin] at same
        have impossible := resourceOrigin_injective same
        cases impossible
      simpa [thread, Scoped.Process.prefixes, other, Ne.symm other] using
        ih chan env resolves (p + 1) safe.2

private theorem safe_thread_rep_pending {k m q : ℕ} (ports : Ports q) (i : Fin q)
    (target own : Fin m) (origin : (ports i).origin = resourceOrigin (k := k) (.inr target))
    (w : List (Join.Op (Fin k) (Fin m))) (active : Multiset Scoped.Closure)
    (represented : ThreadRep resourceOrigin own w active)
    (safe : State.Safe ports ⟨active, 0⟩) :
    Scoped.Prefix.output (ports i).producer ∈ active.bind Scoped.Closure.prefixes ↔
      w ≠ [] ∧ own = target := by
  cases w with
  | nil =>
    change active = 0 at represented
    simp [represented]
  | cons op rest =>
    obtain ⟨n, chan, env, t, p, resolves, exposed⟩ := represented
    have exposedSafe : State.Safe ports (Scoped.expose (thread chan own t p (op :: rest)) env) := by
      intro closure member
      exact safe closure (exposed ▸ member)
    have syntaxSafe : SafeProcess ports (thread chan own t p (op :: rest))
        (SubjectEnvironment.concrete env) := by
      cases op <;> simpa only [thread, Scoped.expose, State.safe_pending_iff,
        Closure.Safe, SafeProcess, SubjectEnvironment.concrete] using exposedSafe
    have abstractResolves : ∀ r, (SubjectEnvironment.concrete env) (chan r) =
        some (resourceOrigin r) := fun r => congrArg some (resolves r)
    have prefixes : active.bind Scoped.Closure.prefixes =
        (thread chan own t p (op :: rest)).prefixes := by
      rw [← exposed]
      exact Scoped.expose_prefixes _ _
    rw [prefixes]
    simpa using safe_thread_pending ports i target own origin chan
      (SubjectEnvironment.concrete env) abstractResolves t p (op :: rest) syntaxSafe

private theorem safe_token_pending {k m q : ℕ} (ports : Ports q) (i : Fin q)
    (target : Fin m) (origin : (ports i).origin = resourceOrigin (k := k) (.inr target))
    (resource : Fin k ⊕ Fin m) (closure : Scoped.Closure)
    (token : Encoding.Token resourceOrigin resource closure) (safe : Closure.Safe ports closure) :
    Scoped.Prefix.output (ports i).producer ∈ closure.prefixes ↔ resource = .inr target := by
  obtain ⟨n, id, subject, payload, env, rfl, resolves⟩ := token
  have allowed : AllowedSubject ports (.output id) (some (resourceOrigin resource)) := by
    simpa only [resolves] using safe.1
  have named := allowed.output_subject_iff i
  rw [origin] at named
  have associated : id = (ports i).producer ↔ resource = .inr target := by
    rw [named]
    exact ⟨fun h => resourceOrigin_injective h, fun h => h ▸ rfl⟩
  change Scoped.Prefix.output (ports i).producer ∈ {Scoped.Prefix.output id} ↔ _
  rw [Multiset.mem_singleton, Scoped.Prefix.output.injEq]
  exact eq_comm.trans associated

private theorem safe_completion_rep_pending {k m q : ℕ} (ports : Ports q) (i : Fin q)
    (target own : Fin m) (origin : (ports i).origin = resourceOrigin (k := k) (.inr target))
    (w : List (Join.Op (Fin k) (Fin m))) (joined : Bool) (active : Multiset Scoped.Closure)
    (represented : CompletionRep resourceOrigin own w joined active)
    (safe : State.Safe ports ⟨active, 0⟩) :
    Scoped.Prefix.output (ports i).producer ∈ active.bind Scoped.Closure.prefixes ↔
      w = [] ∧ joined = false ∧ own = target := by
  cases w with
  | nil =>
    cases joined with
    | false =>
      obtain ⟨closure, rfl, token⟩ := represented
      have allowed := safe closure (by simp)
      simpa using safe_token_pending ports i target origin (.inr own) closure token allowed
    | true =>
      change active = 0 at represented
      simp [represented]
  | cons op rest =>
    cases joined <;> change active = 0 at represented <;> simp [represented]

private theorem safe_rep_pending {k m q : ℕ} (ports : Ports q) (i : Fin q)
    (target : Fin m) (origin : (ports i).origin = resourceOrigin (k := k) (.inr target))
    (P : Fin m → List (Join.Op (Fin k) (Fin m))) (s : Join.State (Fin k) (Fin m))
    (σ : Scoped.State) (represented : Represents resourceOrigin P s σ)
    (safe : State.Safe ports σ) :
    Scoped.Prefix.output (ports i).producer ∈ σ.prefixes ↔ s.joined target = false := by
  obtain ⟨_, finished, thr, tok, done, parts, threads, tokens, completions⟩ := represented
  have includeThread : ∀ own closure, closure ∈ thr own → closure ∈ σ.active := by
    intro own closure member
    rw [parts]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_sum.mpr ⟨own, Finset.mem_univ own, member⟩))))
  have includeDone : ∀ own closure, closure ∈ done own → closure ∈ σ.active := by
    intro own closure member
    rw [parts]
    exact Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_sum.mpr ⟨own, Finset.mem_univ own, member⟩))
  have threadSafe : ∀ own, State.Safe ports ⟨thr own, 0⟩ :=
    fun own closure member => safe closure (includeThread own closure member)
  have doneSafe : ∀ own, State.Safe ports ⟨done own, 0⟩ :=
    fun own closure member => safe closure (includeDone own closure member)
  constructor
  · intro pending
    obtain ⟨closure, member, occurrence⟩ := Multiset.mem_bind.mp pending
    have allowed := safe closure member
    rw [parts, Multiset.mem_add, Multiset.mem_add] at member
    rcases member with ((running | mutex) | complete)
    · obtain ⟨own, _, member⟩ := Multiset.mem_sum.mp running
      have localPending := Multiset.mem_bind.mpr ⟨closure, member, occurrence⟩
      obtain ⟨nonempty, equal⟩ := (safe_thread_rep_pending ports i target own origin
        (s.program own) (thr own) (threads own) (threadSafe own)).mp localPending
      subst own
      cases joined : s.joined target with
      | false => rfl
      | true => exact False.elim (nonempty (finished target joined))
    · obtain ⟨lock, _, member⟩ := Multiset.mem_sum.mp mutex
      have tokenRep := tokens lock
      cases holder : s.holder lock with
      | none =>
        rw [holder] at tokenRep
        obtain ⟨token, equal, tokenSubject⟩ := tokenRep
        rw [equal, Multiset.mem_singleton] at member
        subst closure
        have impossible := (safe_token_pending ports i target origin (.inl lock)
          token tokenSubject allowed).mp occurrence
        cases impossible
      | some own =>
        rw [holder] at tokenRep
        change tok lock = 0 at tokenRep
        rw [tokenRep] at member
        cases member
    · obtain ⟨own, _, member⟩ := Multiset.mem_sum.mp complete
      have localPending := Multiset.mem_bind.mpr ⟨closure, member, occurrence⟩
      obtain ⟨_, joined, rfl⟩ := (safe_completion_rep_pending ports i target own origin
        (s.program own) (s.joined own) (done own) (completions own)
        (doneSafe own)).mp localPending
      exact joined
  · intro joined
    cases program : s.program target with
    | nil =>
      have localPending := (safe_completion_rep_pending ports i target target origin
        (s.program target) (s.joined target) (done target) (completions target)
        (doneSafe target)).mpr ⟨program, joined, rfl⟩
      obtain ⟨closure, member, occurrence⟩ := Multiset.mem_bind.mp localPending
      exact Multiset.mem_bind.mpr ⟨closure, includeDone target closure member, occurrence⟩
    | cons op rest =>
      have nonempty : s.program target ≠ [] := by rw [program]; simp
      have localPending := (safe_thread_rep_pending ports i target target origin
        (s.program target) (thr target) (threads target) (threadSafe target)).mpr
          ⟨nonempty, rfl⟩
      obtain ⟨closure, member, occurrence⟩ := Multiset.mem_bind.mp localPending
      exact Multiset.mem_bind.mpr ⟨closure, includeThread target closure member, occurrence⟩

private theorem safe_rep_retired {k m q : ℕ} (ports : Ports q) (i : Fin q)
    (target : Fin m) (origin : (ports i).origin = resourceOrigin (k := k) (.inr target))
    (P : Fin m → List (Join.Op (Fin k) (Fin m))) (s : Join.State (Fin k) (Fin m))
    (σ : Scoped.State) (word : List Scoped.Action) (valid : Valid ports (encodeSource P))
    (path : Scoped.system.Path word (encodeSource P).initial σ)
    (represented : Represents resourceOrigin P s σ) :
    Scoped.Prefix.output (ports i).producer ∈ Scoped.consumed word ↔
      s.joined target = true := by
  have pending := safe_rep_pending ports i target origin P s σ represented (valid.run_safe path)
  have budget := (valid.pending_retired path i).1
  constructor
  · intro retired
    have retiredPositive := Multiset.count_pos.mpr retired
    cases joined : s.joined target with
    | false =>
      have pendingPositive := Multiset.count_pos.mpr (pending.mpr joined)
      omega
    | true => rfl
  · intro joined
    have absent : Scoped.Prefix.output (ports i).producer ∉ σ.prefixes := by
      intro occurrence
      have unjoined := pending.mp occurrence
      rw [joined] at unjoined
      cases unjoined
    have pendingZero := Multiset.count_eq_zero.mpr absent
    apply Multiset.count_pos.mp
    omega

variable {k m : ℕ} {P : Fin m → List (Join.Op (Fin k) (Fin m))}
    {s : Join.State (Fin k) (Fin m)} {σ : Scoped.State}

/-- Checked subjects identify the target's completion even in a dormant continuation. -/
theorem completion_pending_iff (represented : Represents resourceOrigin P s σ)
    (safe : State.Safe (completionPorts P) σ) (i : Fin (Join.sites P).length) :
    Scoped.Prefix.output (completionPorts P i).producer ∈ σ.prefixes ↔
      s.joined ((Join.sites P).get i).target = false :=
  safe_rep_pending (completionPorts P) i _ rfl P s σ represented safe

/-- A canonical producer retires exactly when its represented completion is spent. -/
theorem completion_retired_iff_joined (lin : Join.JoinLinear P) {word : List Scoped.Action}
    (path : Scoped.system.Path word (encodeSource P).initial σ)
    (represented : Represents resourceOrigin P s σ) (i : Fin (Join.sites P).length) :
    Scoped.Prefix.output (completionPorts P i).producer ∈ Scoped.consumed word ↔
      s.joined ((Join.sites P).get i).target = true :=
  safe_rep_retired (completionPorts P) i _ rfl P s σ word (completion_valid lin) path represented

/-- The spent flag records one actual rendezvous of the same canonical pair. -/
theorem completion_count_iff_joined (lin : Join.JoinLinear P) {word : List Scoped.Action}
    (path : Scoped.system.Path word (encodeSource P).initial σ)
    (represented : Represents resourceOrigin P s σ) (i : Fin (Join.sites P).length) :
    word.count (.communicate (completionPorts P i).producer (completionPorts P i).consumer) = 1 ↔
      s.joined ((Join.sites P).get i).target = true := by
  have counts := (completion_valid lin).rendezvous_count path i
  have retired := completion_retired_iff_joined lin path represented i
  constructor
  · intro executed
    apply retired.mp
    apply Multiset.count_pos.mp
    rw [← counts.1, executed]
    decide
  · intro joined
    have positive := Multiset.count_pos.mpr (retired.mpr joined)
    rw [← counts.1] at positive
    omega

/-- Retiring the actual source completion entails that the target's script has ended. -/
theorem completion_retired_finished (lin : Join.JoinLinear P) {word : List Scoped.Action}
    (path : Scoped.system.Path word (encodeSource P).initial σ)
    (represented : Represents resourceOrigin P s σ) (i : Fin (Join.sites P).length)
    (retired : Scoped.Prefix.output (completionPorts P i).producer ∈ Scoped.consumed word) :
    s.program ((Join.sites P).get i).target = [] :=
  represented.2.1 _ ((completion_retired_iff_joined lin path represented i).mp retired)

/-- Collection concerns exactly the indexed join targets, including dormant joins. -/
theorem completion_collected_iff_joined (lin : Join.JoinLinear P) {word : List Scoped.Action}
    (path : Scoped.system.Path word (encodeSource P).initial σ)
    (represented : Represents resourceOrigin P s σ) :
    Collected (completionPorts P) σ ↔
      ∀ i : Fin (Join.sites P).length, s.joined ((Join.sites P).get i).target = true := by
  rw [(completion_valid lin).collected_iff path]
  exact forall_congr' fun i => completion_count_iff_joined lin path represented i

end Minerva.Process.Deadlock.JoinEncoding

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.completion_pending_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.completion_pending_iff
/-- info: 'Minerva.Process.Deadlock.JoinEncoding.completion_retired_iff_joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.completion_retired_iff_joined
/-- info: 'Minerva.Process.Deadlock.JoinEncoding.completion_count_iff_joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.completion_count_iff_joined
/-- info: 'Minerva.Process.Deadlock.JoinEncoding.completion_retired_finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.completion_retired_finished
/-- info: 'Minerva.Process.Deadlock.JoinEncoding.completion_collected_iff_joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.completion_collected_iff_joined

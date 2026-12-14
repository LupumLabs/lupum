import Minerva.Process.Deadlock.JoinSites
import Minerva.Process.Deadlock.JoinEncodingSource
import Minerva.Process.Scoped.CompletionLedger

/-!
# Checked completion ports for indexed join sites

The profile retains every syntactic join site, including repeated targets.
Unjoined threads need no consuming occurrence. Binder coordinates resolve to
resource origins before checking; received payload slots grant no new subjects.
The profile checker accepts exactly `JoinLinear` families. Source construction
continues to admit every script family, including families refused by this check.
-/

namespace Minerva.Process.Deadlock.JoinEncoding

open Minerva.Process
open Scoped.Completion
open Encoding (parallelAll restrictLocks lockEnv)

/-- Each real join site declares its target's producer and its own input. -/
def completionPorts {k m : ℕ} (P : Fin m → List (Join.Op (Fin k) (Fin m))) :
    Ports (Join.sites P).length := fun i =>
  let site := (Join.sites P).get i
  { origin := resourceOrigin (k := k) (.inr site.target)
    producer := ⟨3 * Nat.pair site.target.val (P site.target).length + 2⟩
    consumer := ⟨Nat.pair site.thread.val site.position⟩ }

private theorem site_mem {k m : ℕ} (P : Fin m → List (Join.Op (Fin k) (Fin m)))
    (i : Fin (Join.sites P).length) : (Join.sites P).get i ∈ Join.sites P :=
  List.getElem_mem i.isLt

private theorem site_eq_of_coordinates {k m : ℕ}
    {P : Fin m → List (Join.Op (Fin k) (Fin m))} {left right : Join.Site (Fin m)}
    (hleft : left ∈ Join.sites P) (hright : right ∈ Join.sites P)
    (hthread : left.thread = right.thread) (hposition : left.position = right.position) :
    left = right := by
  have hleftOp := (Join.sites_getElem?_iff P left).mp hleft
  have hrightOp := (Join.sites_getElem?_iff P right).mp hright
  rw [hthread, hposition] at hleftOp
  have htarget := Join.Op.join.inj (Option.some.inj (hleftOp.symm.trans hrightOp))
  cases left
  cases right
  simp_all

private theorem origins_injective {k m : ℕ}
    {P : Fin m → List (Join.Op (Fin k) (Fin m))} (lin : Join.JoinLinear P) :
    Function.Injective (fun i => (completionPorts P i).origin) := by
  intro i j h
  apply Join.sites_target_injective lin
  exact Sum.inr.inj (resourceOrigin_injective h)

private theorem producers_injective {k m : ℕ}
    {P : Fin m → List (Join.Op (Fin k) (Fin m))} (lin : Join.JoinLinear P) :
    Function.Injective (fun i => (completionPorts P i).producer) := by
  intro i j h
  simp only [completionPorts, Scoped.OutputId.mk.injEq] at h
  have hp : Nat.pair ((Join.sites P).get i).target.val
      (P ((Join.sites P).get i).target).length =
      Nat.pair ((Join.sites P).get j).target.val
        (P ((Join.sites P).get j).target).length := by omega
  exact Join.sites_target_injective lin (Fin.ext (Nat.pair_eq_pair.mp hp).1)

private theorem consumers_injective {k m : ℕ}
    (P : Fin m → List (Join.Op (Fin k) (Fin m))) :
    Function.Injective (fun i => (completionPorts P i).consumer) := by
  intro i j h
  simp only [completionPorts, Scoped.InputId.mk.injEq, Nat.pair_eq_pair] at h
  apply (Join.sites_nodup P).injective_get
  exact site_eq_of_coordinates (site_mem P i) (site_mem P j) (Fin.ext h.1) h.2

private theorem linear_of_origins_injective {k m : ℕ}
    (P : Fin m → List (Join.Op (Fin k) (Fin m)))
    (injective : Function.Injective (fun i => (completionPorts P i).origin)) :
    Join.JoinLinear P := by
  apply (Join.sites_targets_nodup_iff P).mp
  apply (List.nodup_map_iff_inj_on (Join.sites_nodup P)).mpr
  intro left hleft right hright htarget
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hleft
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hright
  have hij : i = j := injective (by
    change resourceOrigin (k := k) (.inr ((Join.sites P).get i).target) =
      resourceOrigin (k := k) (.inr ((Join.sites P).get j).target)
    rw [hi, hj, htarget])
  exact hi.symm.trans ((congrArg (Join.sites P).get hij).trans hj)

private theorem completion_prefix_mem {L Θ : Type*} {n : ℕ}
    (chan : L ⊕ Θ → Fin n) (own : Θ) (t p : ℕ) (ops : List (Join.Op L Θ)) :
    Scoped.Prefix.output ⟨3 * Nat.pair t (p + ops.length) + 2⟩ ∈
      (thread chan own t p ops).prefixes := by
  induction ops generalizing n chan p with
  | nil => simp [thread, Scoped.Process.prefixes]
  | cons op rest ih =>
      have hposition : p + (op :: rest).length = (p + 1) + rest.length := by
        simp only [List.length_cons]
        omega
      rw [hposition]
      cases op with
      | acquire lock =>
          exact Multiset.mem_cons.mpr (Or.inr (ih (Fin.succ ∘ chan) (p + 1)))
      | release lock =>
          exact Multiset.mem_cons.mpr
            (Or.inr (Multiset.mem_add.mpr (Or.inr (ih chan (p + 1)))))
      | join target =>
          exact Multiset.mem_cons.mpr (Or.inr (ih (Fin.succ ∘ chan) (p + 1)))

private theorem join_prefix_mem {L Θ : Type*} {n : ℕ}
    (chan : L ⊕ Θ → Fin n) (own : Θ) (t p : ℕ)
    (before suffix : List (Join.Op L Θ)) (target : Θ) :
    Scoped.Prefix.input ⟨Nat.pair t (p + before.length)⟩ ∈
      (thread chan own t p (before ++ .join target :: suffix)).prefixes := by
  induction before generalizing n chan p with
  | nil => simp [thread, Scoped.Process.prefixes]
  | cons op before ih =>
      have hposition : p + (op :: before).length = (p + 1) + before.length := by
        simp only [List.length_cons]
        omega
      rw [hposition]
      cases op with
      | acquire lock =>
          exact Multiset.mem_cons.mpr (Or.inr (ih (Fin.succ ∘ chan) (p + 1)))
      | release lock =>
          exact Multiset.mem_cons.mpr
            (Or.inr (Multiset.mem_add.mpr (Or.inr (ih chan (p + 1)))))
      | join target =>
          exact Multiset.mem_cons.mpr (Or.inr (ih (Fin.succ ∘ chan) (p + 1)))

private theorem declared_prefixes_mem {k m : ℕ}
    (P : Fin m → List (Join.Op (Fin k) (Fin m))) (i : Fin (Join.sites P).length) :
    Scoped.Prefix.output (completionPorts P i).producer ∈ (encode P).prefixes ∧
      Scoped.Prefix.input (completionPorts P i).consumer ∈ (encode P).prefixes := by
  rw [encode_prefixes]
  constructor
  · apply Multiset.mem_add.mpr
    right
    apply Multiset.mem_sum.mpr
    refine ⟨((Join.sites P).get i).target, Finset.mem_univ _, ?_⟩
    simpa [completionPorts] using completion_prefix_mem channel
      ((Join.sites P).get i).target ((Join.sites P).get i).target.val 0
        (P ((Join.sites P).get i).target)
  · apply Multiset.mem_add.mpr
    right
    apply Multiset.mem_sum.mpr
    refine ⟨((Join.sites P).get i).thread, Finset.mem_univ _, ?_⟩
    obtain ⟨before, suffix, hops, hposition⟩ :=
      (Join.sites_mem_iff P ((Join.sites P).get i)).mp (site_mem P i)
    change Scoped.Prefix.input
      ⟨Nat.pair ((Join.sites P).get i).thread.val ((Join.sites P).get i).position⟩ ∈
        (thread channel ((Join.sites P).get i).thread ((Join.sites P).get i).thread.val
          0 (P ((Join.sites P).get i).thread)).prefixes
    rw [hops, hposition]
    simpa only [Nat.zero_add] using join_prefix_mem channel
      ((Join.sites P).get i).thread ((Join.sites P).get i).thread.val 0
        before suffix ((Join.sites P).get i).target

private theorem mutex_ne_completion {k m : ℕ} (lock : Fin k) (target : Fin m) :
    resourceOrigin (m := m) (.inl lock) ≠ resourceOrigin (k := k) (.inr target) := by
  intro h
  cases resourceOrigin_injective h

private theorem input_identifies_site {k m : ℕ}
    (P : Fin m → List (Join.Op (Fin k) (Fin m))) (own : Fin m) (pos : ℕ)
    (op : Join.Op (Fin k) (Fin m)) (hhead : (P own)[pos]? = some op)
    (i : Fin (Join.sites P).length)
    (hid : Scoped.InputId.mk (Nat.pair own.val pos) = (completionPorts P i).consumer) :
    own = ((Join.sites P).get i).thread ∧ pos = ((Join.sites P).get i).position ∧
      op = .join ((Join.sites P).get i).target := by
  have hpair : Nat.pair own.val pos =
      Nat.pair ((Join.sites P).get i).thread.val ((Join.sites P).get i).position :=
    congrArg Scoped.InputId.index hid
  obtain ⟨hthread, hposition⟩ := Nat.pair_eq_pair.mp hpair
  have hthreadFin : own = ((Join.sites P).get i).thread := Fin.ext hthread
  have hsite := (Join.sites_getElem?_iff P ((Join.sites P).get i)).mp (site_mem P i)
  rw [← hthreadFin, ← hposition] at hsite
  exact ⟨hthreadFin, hposition, Option.some.inj (hhead.symm.trans hsite)⟩

private theorem mutex_output_allowed {k m : ℕ}
    (P : Fin m → List (Join.Op (Fin k) (Fin m))) (lock : Fin k)
    (count residue : ℕ) (hresidue : residue < 2) :
    AllowedSubject (completionPorts P) (.output ⟨3 * count + residue⟩)
      (some (resourceOrigin (m := m) (.inl lock))) := by
  intro i
  constructor
  · rintro (absent | equal)
    · cases absent
    · exact (mutex_ne_completion lock ((Join.sites P).get i).target
        (Option.some.inj equal)).elim
  · rintro (output | input)
    · have hids : 3 * count + residue =
          3 * Nat.pair ((Join.sites P).get i).target.val
            (P ((Join.sites P).get i).target).length + 2 :=
        congrArg Scoped.OutputId.index (Scoped.Prefix.output.inj output)
      omega
    · cases input

private theorem acquire_allowed {k m : ℕ}
    (P : Fin m → List (Join.Op (Fin k) (Fin m))) (own : Fin m) (pos : ℕ)
    (lock : Fin k) (hhead : (P own)[pos]? = some (.acquire lock)) :
    AllowedSubject (completionPorts P) (.input ⟨Nat.pair own.val pos⟩)
      (some (resourceOrigin (m := m) (.inl lock))) := by
  intro i
  constructor
  · rintro (absent | equal)
    · cases absent
    · exact (mutex_ne_completion lock ((Join.sites P).get i).target
        (Option.some.inj equal)).elim
  · rintro (output | input)
    · cases output
    · have hrole := (input_identifies_site P own pos (.acquire lock) hhead i
        (Scoped.Prefix.input.inj input)).2.2
      cases hrole

private theorem completion_allowed {k m : ℕ}
    (P : Fin m → List (Join.Op (Fin k) (Fin m))) (own : Fin m) :
    AllowedSubject (completionPorts P)
      (.output ⟨3 * Nat.pair own.val (P own).length + 2⟩)
        (some (resourceOrigin (k := k) (.inr own))) := by
  intro i
  constructor
  · rintro (absent | equal)
    · cases absent
    · have htarget : own = ((Join.sites P).get i).target :=
        Sum.inr.inj (resourceOrigin_injective (Option.some.inj equal))
      left
      change Scoped.Prefix.output ⟨3 * Nat.pair own.val (P own).length + 2⟩ =
        .output ⟨3 * Nat.pair ((Join.sites P).get i).target.val
          (P ((Join.sites P).get i).target).length + 2⟩
      rw [htarget]
  · rintro (output | input)
    · have hids : 3 * Nat.pair own.val (P own).length + 2 =
          3 * Nat.pair ((Join.sites P).get i).target.val
            (P ((Join.sites P).get i).target).length + 2 :=
        congrArg Scoped.OutputId.index (Scoped.Prefix.output.inj output)
      have hp : Nat.pair own.val (P own).length =
          Nat.pair ((Join.sites P).get i).target.val
            (P ((Join.sites P).get i).target).length := by omega
      have htarget : own = ((Join.sites P).get i).target :=
        Fin.ext (Nat.pair_eq_pair.mp hp).1
      change some (resourceOrigin (k := k) (.inr own)) =
        some (resourceOrigin (k := k) (.inr ((Join.sites P).get i).target))
      rw [htarget]
    · cases input

private theorem join_allowed {k m : ℕ}
    (P : Fin m → List (Join.Op (Fin k) (Fin m))) (lin : Join.JoinLinear P)
    (own target : Fin m) (pos : ℕ) (hhead : (P own)[pos]? = some (.join target)) :
    AllowedSubject (completionPorts P) (.input ⟨Nat.pair own.val pos⟩)
      (some (resourceOrigin (k := k) (.inr target))) := by
  intro i
  constructor
  · rintro (absent | equal)
    · cases absent
    · let actual : Join.Site (Fin m) := ⟨own, pos, target⟩
      have hactual : actual ∈ Join.sites P :=
        (Join.sites_getElem?_iff P actual).mpr hhead
      have htarget : actual.target = ((Join.sites P).get i).target :=
        Sum.inr.inj (resourceOrigin_injective (Option.some.inj equal))
      have hsite := Join.sites_target_unique lin hactual (site_mem P i) htarget
      right
      change Scoped.Prefix.input ⟨Nat.pair actual.thread.val actual.position⟩ =
        .input ⟨Nat.pair ((Join.sites P).get i).thread.val ((Join.sites P).get i).position⟩
      rw [hsite]
  · rintro (output | input)
    · cases output
    · have htarget := Join.Op.join.inj
        (input_identifies_site P own pos (.join target) hhead i
          (Scoped.Prefix.input.inj input)).2.2
      change some (resourceOrigin (k := k) (.inr target)) =
        some (resourceOrigin (k := k) (.inr ((Join.sites P).get i).target))
      rw [htarget]

private theorem lift_resolves {k m n : ℕ}
    (chan : Fin k ⊕ Fin m → Fin n) (env : SubjectEnvironment n)
    (resolves : ∀ resource, env (chan resource) = some (resourceOrigin resource)) :
    ∀ resource, (SubjectEnvironment.extend env none) ((Fin.succ ∘ chan) resource) =
      some (resourceOrigin resource) := by
  intro resource
  exact resolves resource

private theorem thread_safe {k m n : ℕ}
    (P : Fin m → List (Join.Op (Fin k) (Fin m))) (lin : Join.JoinLinear P)
    (chan : Fin k ⊕ Fin m → Fin n) (env : SubjectEnvironment n)
    (resolves : ∀ resource, env (chan resource) = some (resourceOrigin resource))
    (own : Fin m) (before rest : List (Join.Op (Fin k) (Fin m)))
    (hscript : P own = before ++ rest) :
    SafeProcess (completionPorts P) (thread chan own own.val before.length rest) env := by
  induction rest generalizing n chan env before with
  | nil =>
      have hlength : (P own).length = before.length := by
        simpa using congrArg List.length hscript
      change AllowedSubject (completionPorts P)
        (.output ⟨3 * Nat.pair own.val before.length + 2⟩)
          (env (chan (.inr own))) ∧ True
      rw [resolves, ← hlength]
      exact ⟨completion_allowed P own, trivial⟩
  | cons op rest ih =>
      have hhead : (P own)[before.length]? = some op := by
        rw [hscript, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have htail : P own = (before ++ [op]) ++ rest := by
        simpa only [List.append_assoc, List.singleton_append] using hscript
      cases op with
      | acquire lock =>
          change AllowedSubject (completionPorts P) (.input ⟨Nat.pair own.val before.length⟩)
            (env (chan (.inl lock))) ∧
              SafeProcess (completionPorts P)
                (thread (Fin.succ ∘ chan) own own.val (before.length + 1) rest)
                  (SubjectEnvironment.extend env none)
          constructor
          · rw [resolves]
            exact acquire_allowed P own before.length lock hhead
          · have safe := ih (Fin.succ ∘ chan) (SubjectEnvironment.extend env none)
              (lift_resolves chan env resolves) (before ++ [.acquire lock]) htail
            rw [List.length_append, List.length_singleton] at safe
            exact safe
      | release lock =>
          change (AllowedSubject (completionPorts P)
            (.output ⟨3 * Nat.pair own.val before.length + 1⟩)
              (env (chan (.inl lock))) ∧ True) ∧
                SafeProcess (completionPorts P)
                  (thread chan own own.val (before.length + 1) rest) env
          refine ⟨⟨?_, trivial⟩, ?_⟩
          · rw [resolves]
            exact mutex_output_allowed P lock (Nat.pair own.val before.length) 1 (by decide)
          · have safe := ih chan env resolves (before ++ [.release lock]) htail
            rw [List.length_append, List.length_singleton] at safe
            exact safe
      | join target =>
          change AllowedSubject (completionPorts P) (.input ⟨Nat.pair own.val before.length⟩)
            (env (chan (.inr target))) ∧
              SafeProcess (completionPorts P)
                (thread (Fin.succ ∘ chan) own own.val (before.length + 1) rest)
                  (SubjectEnvironment.extend env none)
          constructor
          · rw [resolves]
            exact join_allowed P lin own target before.length hhead
          · have safe := ih (Fin.succ ∘ chan) (SubjectEnvironment.extend env none)
              (lift_resolves chan env resolves) (before ++ [.join target]) htail
            rw [List.length_append, List.length_singleton] at safe
            exact safe

private theorem restrict_safe {b : ℕ} (ports : Ports b) (n : ℕ) (process : Scoped.Process n)
    (safe : SafeProcess ports process (SubjectEnvironment.concrete (lockEnv n))) :
    SafeProcess ports (restrictLocks n process) Fin.elim0 := by
  induction n with
  | zero =>
      have henv : SubjectEnvironment.concrete (lockEnv 0) =
          (Fin.elim0 : SubjectEnvironment 0) := by
        funext i
        exact Fin.elim0 i
      rw [henv] at safe
      exact safe
  | succ n ih =>
      apply ih (.restrict ⟨n⟩ process)
      change SafeProcess ports process
        (SubjectEnvironment.extend (SubjectEnvironment.concrete (lockEnv n)) (some ⟨n⟩))
      rw [← SubjectEnvironment.concrete_extend, Encoding.lockEnv_extend]
      exact safe

private theorem parallelAll_safe {b n : ℕ} (ports : Ports b) (env : SubjectEnvironment n)
    (processes : List (Scoped.Process n))
    (safe : ∀ process ∈ processes, SafeProcess ports process env) :
    SafeProcess ports (parallelAll processes) env := by
  induction processes with
  | nil => trivial
  | cons process processes ih =>
      exact ⟨safe process (List.mem_cons_self ..),
        ih (fun next hnext => safe next (List.mem_cons_of_mem _ hnext))⟩

private theorem root_resolves {k m : ℕ} (resource : Fin k ⊕ Fin m) :
    (SubjectEnvironment.concrete (lockEnv (k + m))) (channel resource) =
      some (resourceOrigin resource) := by
  simp [SubjectEnvironment.concrete, lockEnv, channel, resourceOrigin]

private theorem encode_safe {k m : ℕ}
    (P : Fin m → List (Join.Op (Fin k) (Fin m))) (lin : Join.JoinLinear P) :
    SafeProcess (completionPorts P) (encode P) Fin.elim0 := by
  unfold encode
  apply restrict_safe
  constructor
  · apply parallelAll_safe
    intro process hprocess
    obtain ⟨lock, _, rfl⟩ := List.mem_map.mp hprocess
    constructor
    · rw [root_resolves]
      simpa only [Nat.add_zero] using mutex_output_allowed P lock lock.val 0 (by decide)
    · trivial
  · apply parallelAll_safe
    intro process hprocess
    obtain ⟨own, _, rfl⟩ := List.mem_map.mp hprocess
    exact thread_safe P lin channel (SubjectEnvironment.concrete (lockEnv (k + m)))
      root_resolves own [] (P own) (by simp)

/-- A linear script family validates the complete canonical join-site profile. -/
theorem completion_valid {k m : ℕ} {P : Fin m → List (Join.Op (Fin k) (Fin m))}
    (lin : Join.JoinLinear P) :
    Scoped.Completion.Valid (completionPorts P) (encodeSource P) := by
  exact ⟨origins_injective lin, producers_injective lin, consumers_injective P,
    declared_prefixes_mem P, encode_safe P lin⟩

/-- Profile validation rejects exactly repeated completion consumers. -/
theorem completion_valid_iff {k m : ℕ} (P : Fin m → List (Join.Op (Fin k) (Fin m))) :
    Scoped.Completion.Valid (completionPorts P) (encodeSource P) ↔ Join.JoinLinear P :=
  ⟨fun valid => linear_of_origins_injective P valid.1, completion_valid⟩

/-- The concrete finite admission checker has the same exact script boundary. -/
theorem completion_check_iff {k m : ℕ} (P : Fin m → List (Join.Op (Fin k) (Fin m))) :
    Scoped.Completion.check (completionPorts P) (encodeSource P) = true ↔ Join.JoinLinear P := by
  rw [Scoped.Completion.check_iff, completion_valid_iff]

end Minerva.Process.Deadlock.JoinEncoding

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.completion_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.completion_valid

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.completion_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.completion_valid_iff

/-- info: 'Minerva.Process.Deadlock.JoinEncoding.completion_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncoding.completion_check_iff

import Minerva.Process.Deadlock.JoinOrder
import Mathlib.Data.List.FinRange

/-!
# Finite materialized-receipt scripts

The aggregate keeps its body through receipt collection and reservation release.
Evidence is resident at entry. These are closed scripts, not native service claims.
-/

namespace Minerva.Process.Deadlock.ReceiptScripts

open MinervaOrder.Spine

abbrev Lock := Fin 2
abbrev Thread (k : ℕ) := Fin (2 * k + 2)

def body : Lock := 0
def reservation : Lock := 1
def aggregate (k : ℕ) : Thread k := ⟨0, by omega⟩
def owner (k : ℕ) : Thread k := ⟨1, by omega⟩
def commit {k : ℕ} (i : Fin k) : Thread k := ⟨i.val + 2, by omega⟩
def evidence {k : ℕ} (i : Fin k) : Thread k := ⟨k + i.val + 2, by omega⟩

@[simp] theorem body_ne_reservation : body ≠ reservation := by decide

@[simp] theorem aggregate_ne_owner (k : ℕ) : aggregate k ≠ owner k := by
  intro equal
  have := congrArg Fin.val equal
  simp [aggregate, owner] at this

@[simp] theorem commit_ne_aggregate {k : ℕ} (i : Fin k) : commit i ≠ aggregate k := by
  intro equal
  have := congrArg Fin.val equal
  simp [commit, aggregate] at this

@[simp] theorem commit_ne_owner {k : ℕ} (i : Fin k) : commit i ≠ owner k := by
  intro equal
  have := congrArg Fin.val equal
  simp [commit, owner] at this

@[simp] theorem evidence_ne_aggregate {k : ℕ} (i : Fin k) : evidence i ≠ aggregate k := by
  intro equal
  have := congrArg Fin.val equal
  simp [evidence, aggregate] at this

@[simp] theorem evidence_ne_owner {k : ℕ} (i : Fin k) : evidence i ≠ owner k := by
  intro equal
  have := congrArg Fin.val equal
  simp [evidence, owner] at this

@[simp] theorem commit_ne_evidence {k : ℕ} (i j : Fin k) : commit i ≠ evidence j := by
  intro equal
  have := congrArg Fin.val equal
  simp only [commit, evidence] at this
  omega

theorem commit_injective (k : ℕ) : Function.Injective (commit (k := k)) := by
  intro i j equal
  apply Fin.ext
  have := congrArg Fin.val equal
  simp only [commit] at this
  omega

theorem evidence_injective (k : ℕ) : Function.Injective (evidence (k := k)) := by
  intro i j equal
  apply Fin.ext
  have := congrArg Fin.val equal
  simp only [evidence] at this
  omega

theorem thread_cases {k : ℕ} (thread : Thread k) :
    thread = aggregate k ∨ thread = owner k ∨
      (∃ i : Fin k, thread = commit i) ∨ ∃ i : Fin k, thread = evidence i := by
  by_cases first : thread.val = 0
  · exact Or.inl (Fin.ext first)
  by_cases second : thread.val = 1
  · exact Or.inr (Or.inl (Fin.ext second))
  by_cases before : thread.val < k + 2
  · refine Or.inr (Or.inr (Or.inl ⟨⟨thread.val - 2, by omega⟩, ?_⟩))
    apply Fin.ext
    simp only [commit]
    omega
  · refine Or.inr (Or.inr (Or.inr ⟨⟨thread.val - (k + 2), by omega⟩, ?_⟩))
    apply Fin.ext
    simp only [evidence]
    omega

def commitThreads (k : ℕ) : List (Thread k) := (List.finRange k).map commit

@[simp] theorem mem_commitThreads {k : ℕ} (thread : Thread k) :
    thread ∈ commitThreads k ↔ ∃ i : Fin k, commit i = thread := by
  simp [commitThreads]

theorem commitThreads_nodup (k : ℕ) : (commitThreads k).Nodup :=
  (List.nodup_finRange k).map (commit_injective k)

def aggregateTail (k : ℕ) : List (Join.Op Lock (Thread k)) :=
  (commitThreads k).map Join.Op.join ++ [.join (owner k), .release body]

def program (k : ℕ) (thread : Thread k) : List (Join.Op Lock (Thread k)) :=
  if thread.val = 0 then .acquire body :: aggregateTail k
  else if thread.val = 1 then [.acquire reservation, .release reservation]
  else if before : thread.val < k + 2 then
    [.join ⟨k + thread.val, by omega⟩]
  else []

@[simp] theorem program_aggregate (k : ℕ) :
    program k (aggregate k) = .acquire body :: aggregateTail k := by
  simp [program, aggregate]

@[simp] theorem program_owner (k : ℕ) :
    program k (owner k) = [.acquire reservation, .release reservation] := by
  simp [program, owner]

@[simp] theorem program_commit {k : ℕ} (i : Fin k) :
    program k (commit i) = [.join (evidence i)] := by
  have before : i.val + 2 < k + 2 := by omega
  simp [program, commit, before, evidence, Nat.add_assoc]

@[simp] theorem program_evidence {k : ℕ} (i : Fin k) : program k (evidence i) = [] := by
  have after : ¬k + i.val + 2 < k + 2 := by omega
  simp [program, evidence, after]

def rank (k : ℕ) : Lock ⊕ Thread k → ℕ
  | .inl lock => if lock = body then 1 else 3
  | .inr thread =>
    if thread.val = 0 then 0 else if thread.val = 1 then 2
    else if thread.val < k + 2 then 4 else 5

def resourceLt (k : ℕ) (first second : Lock ⊕ Thread k) : Prop :=
  rank k first < rank k second

@[simp] theorem rank_body (k : ℕ) : rank k (.inl body) = 1 := by simp [rank]
@[simp] theorem rank_reservation (k : ℕ) : rank k (.inl reservation) = 3 := by
  simp [rank, Ne.symm body_ne_reservation]
@[simp] theorem rank_aggregate (k : ℕ) : rank k (.inr (aggregate k)) = 0 := by
  simp [rank, aggregate]
@[simp] theorem rank_owner (k : ℕ) : rank k (.inr (owner k)) = 2 := by
  simp [rank, owner]
@[simp] theorem rank_commit {k : ℕ} (i : Fin k) : rank k (.inr (commit i)) = 4 := by
  have before : i.val + 2 < k + 2 := by omega
  simp [rank, commit, before]
@[simp] theorem rank_evidence {k : ℕ} (i : Fin k) : rank k (.inr (evidence i)) = 5 := by
  have after : ¬k + i.val + 2 < k + 2 := by omega
  simp [rank, evidence, after]

private theorem along_joins {k : ℕ}
    (ok : Finset Lock → Join.Op Lock (Thread k) → Prop) (holds : Finset Lock)
    (targets : List (Thread k)) (rest : List (Join.Op Lock (Thread k)))
    (joins : ∀ target ∈ targets, ok holds (.join target)) (tail : Join.Along ok holds rest) :
    Join.Along ok holds (targets.map Join.Op.join ++ rest) := by
  induction targets with
  | nil => exact tail
  | cons target targets ih =>
    exact ⟨joins target (by simp),
      ih (fun next member => joins next (by simp [member]))⟩

private theorem fold_joins {k : ℕ} (holds : Finset Lock) (targets : List (Thread k)) :
    (targets.map (Join.Op.join (L := Lock))).foldl Join.record holds = holds := by
  induction targets with
  | nil => rfl
  | cons target targets ih => exact ih

private theorem join_targets_joins {k : ℕ} (targets : List (Thread k))
    (rest : List (Join.Op Lock (Thread k))) :
    Join.join_targets (targets.map Join.Op.join ++ rest) = targets ++ Join.join_targets rest := by
  induction targets with
  | nil => rfl
  | cons target targets ih => simp [Join.join_targets, ih]

@[simp] theorem aggregate_join_targets (k : ℕ) :
    Join.join_targets (program k (aggregate k)) = commitThreads k ++ [owner k] := by
  simp [aggregateTail, Join.join_targets, join_targets_joins]

private theorem target_consumer {k : ℕ} {caller target : Thread k}
    (member : target ∈ Join.join_targets (program k caller)) :
    (caller = aggregate k ∧ (target = owner k ∨ ∃ i : Fin k, target = commit i)) ∨
      ∃ i : Fin k, caller = commit i ∧ target = evidence i := by
  rcases thread_cases caller with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp only [aggregate_join_targets, List.mem_append, mem_commitThreads,
      List.mem_singleton] at member
    rcases member with ⟨i, rfl⟩ | rfl
    · exact Or.inl ⟨rfl, Or.inr ⟨i, rfl⟩⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · simp [Join.join_targets] at member
  · simp only [program_commit, Join.join_targets, List.mem_singleton] at member
    exact Or.inr ⟨i, rfl, member⟩
  · simp [Join.join_targets] at member

theorem wf (k : ℕ) : Join.WF (program k) := by
  apply (Join.wf_iff _).mpr
  intro thread
  rcases thread_cases thread with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [program_aggregate]
    refine ⟨trivial, ?_⟩
    apply along_joins
    · intro target member
      trivial
    · simp [Join.Along, Join.releaseOk, Join.record]
  · simp [Join.Along, Join.releaseOk, Join.record]
  · simp [Join.Along, Join.releaseOk]
  · simp [Join.Along]

theorem balanced (k : ℕ) : Join.Balanced (program k) := by
  intro thread
  rcases thread_cases thread with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [Join.held, aggregateTail, List.foldl_append, fold_joins, Join.record]
  · simp [Join.held, Join.record]
  · simp [Join.held, Join.record]
  · simp [Join.held]

theorem joinLinear (k : ℕ) : Join.JoinLinear (program k) := by
  constructor
  · intro thread
    rcases thread_cases thread with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [aggregate_join_targets]
      apply List.nodup_append.mpr
      refine ⟨commitThreads_nodup k, by simp, ?_⟩
      intro target member other singleton equal
      obtain ⟨i, rfl⟩ := mem_commitThreads target |>.mp member
      simp only [List.mem_singleton] at singleton
      exact commit_ne_owner i (equal.trans singleton)
    · simp [Join.join_targets]
    · simp [Join.join_targets]
    · simp [Join.join_targets]
  · intro first second different target firstMember secondMember
    rcases target_consumer firstMember with ⟨rfl, firstTarget⟩ | ⟨i, rfl, rfl⟩
    · rcases target_consumer secondMember with ⟨rfl, _⟩ | ⟨j, rfl, rfl⟩
      · exact different rfl
      · rcases firstTarget with ownerEqual | ⟨i, commitEqual⟩
        · exact evidence_ne_owner j ownerEqual
        · exact commit_ne_evidence i j commitEqual.symm
    · rcases target_consumer secondMember with ⟨rfl, secondTarget⟩ | ⟨j, rfl, equal⟩
      · rcases secondTarget with ownerEqual | ⟨j, commitEqual⟩
        · exact evidence_ne_owner i ownerEqual
        · exact commit_ne_evidence j i commitEqual.symm
      · exact different (congrArg commit (evidence_injective k equal))

theorem resourceOrdered (k : ℕ) : Join.Order.ResourceOrdered (resourceLt k) (program k) := by
  apply (Join.Order.resourceOrdered_iff _ _).mpr
  intro thread
  rcases thread_cases thread with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [program_aggregate]
    refine ⟨by simp [Join.Order.requestOk, Join.Order.request, resourceLt], ?_⟩
    apply along_joins
    · intro target member
      obtain ⟨i, rfl⟩ := mem_commitThreads target |>.mp member
      simp [Join.Order.requestOk, Join.Order.request, resourceLt, Join.record]
    · simp [Join.Along, Join.Order.requestOk, Join.Order.request, resourceLt, Join.record]
  · simp [Join.Along, Join.Order.requestOk, Join.Order.request, resourceLt]
  · simp [Join.Along, Join.Order.requestOk, Join.Order.request, resourceLt]
  · simp [Join.Along]

theorem deadlockFree (k : ℕ) :
    DeadlockFree Join.system Join.Final (Join.root (program k)) := by
  haveI : IsStrictOrder (Lock ⊕ Thread k) (resourceLt k) :=
    { irrefl := fun _ => Nat.lt_irrefl _, trans := fun _ _ _ => Nat.lt_trans }
  exact Join.Order.deadlockFree_of_resourceOrdered _ (wf k) (balanced k) (joinLinear k)
    (resourceOrdered k)

def entry (k : ℕ) : Join.State Lock (Thread k) where
  program := fun thread =>
    if thread = aggregate k then aggregateTail k
    else if thread = owner k then [.release reservation]
    else program k thread
  holder := fun lock => if lock = body then some (aggregate k) else some (owner k)
  joined := fun _ => false

@[simp] theorem entry_program_aggregate (k : ℕ) :
    (entry k).program (aggregate k) = aggregateTail k := by simp [entry]

@[simp] theorem entry_program_owner (k : ℕ) :
    (entry k).program (owner k) = [.release reservation] := by
  simp [entry, Ne.symm (aggregate_ne_owner k)]

@[simp] theorem entry_program_commit {k : ℕ} (i : Fin k) :
    (entry k).program (commit i) = [.join (evidence i)] := by simp [entry]

@[simp] theorem entry_program_evidence {k : ℕ} (i : Fin k) :
    (entry k).program (evidence i) = [] := by simp [entry]

@[simp] theorem entry_holder_body (k : ℕ) : (entry k).holder body = some (aggregate k) := by
  simp [entry]

@[simp] theorem entry_holder_reservation (k : ℕ) :
    (entry k).holder reservation = some (owner k) := by
  simp [entry, Ne.symm body_ne_reservation]

@[simp] theorem entry_joined (k : ℕ) (thread : Thread k) : (entry k).joined thread = false := rfl

private def bodyAcquired (k : ℕ) : Join.State Lock (Thread k) where
  program := Function.update (program k) (aggregate k) (aggregateTail k)
  holder := Function.update (fun _ => none) body (some (aggregate k))
  joined := fun _ => false

private theorem acquire_body (k : ℕ) :
    Join.fire (Join.root (program k)) (aggregate k) = some (bodyAcquired k) := by
  simp [Join.fire, Join.root, bodyAcquired]

private theorem acquire_reservation (k : ℕ) :
    Join.fire (bodyAcquired k) (owner k) = some (entry k) := by
  have stateEqual :
      Join.State.mk
        (Function.update (Function.update (program k) (aggregate k) (aggregateTail k))
          (owner k) [.release reservation])
        (Function.update (Function.update (fun _ => none) body (some (aggregate k)))
          reservation (some (owner k))) (fun _ => false) = entry k := by
    congr 1
    · funext thread
      by_cases first : thread = aggregate k
      · subst thread
        simp
      · by_cases second : thread = owner k
        · subst thread
          simp [Ne.symm (aggregate_ne_owner k)]
        · simp [first, second]
    · funext lock
      fin_cases lock <;> simp [body, reservation]
  simpa [Join.fire, bodyAcquired, Function.update_of_ne (Ne.symm (aggregate_ne_owner k)),
    Ne.symm body_ne_reservation] using congrArg some stateEqual

theorem entry_run (k : ℕ) :
    Join.run (Join.root (program k)) [aggregate k, owner k] = some (entry k) := by
  simp [Join.run, acquire_body, acquire_reservation]

theorem entry_path (k : ℕ) :
    Join.system.Path [aggregate k, owner k] (Join.root (program k)) (entry k) :=
  Join.run_path (entry_run k)

theorem entry_reachable (k : ℕ) : Join.system.Reach (Join.root (program k)) (entry k) :=
  (entry_path k).reach

end Minerva.Process.Deadlock.ReceiptScripts

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.body_ne_reservation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.body_ne_reservation

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.aggregate_ne_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.aggregate_ne_owner

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.commit_ne_aggregate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.commit_ne_aggregate

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.commit_ne_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.commit_ne_owner

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.evidence_ne_aggregate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.evidence_ne_aggregate

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.evidence_ne_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.evidence_ne_owner

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.commit_ne_evidence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.commit_ne_evidence

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.commit_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.commit_injective

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.evidence_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.evidence_injective

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.thread_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.thread_cases

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.mem_commitThreads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.mem_commitThreads

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.commitThreads_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.commitThreads_nodup

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.program_aggregate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.program_aggregate

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.program_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.program_owner

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.program_commit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.program_commit

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.program_evidence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.program_evidence

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.rank_body' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.rank_body

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.rank_reservation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.rank_reservation

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.rank_aggregate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.rank_aggregate

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.rank_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.rank_owner

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.rank_commit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.rank_commit

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.rank_evidence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.rank_evidence

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.aggregate_join_targets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.aggregate_join_targets

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.wf

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.balanced

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.joinLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.joinLinear

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.resourceOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.resourceOrdered

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.deadlockFree

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.entry_program_aggregate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.entry_program_aggregate

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.entry_program_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.entry_program_owner

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.entry_program_commit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.entry_program_commit

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.entry_program_evidence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.entry_program_evidence

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.entry_holder_body' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.entry_holder_body

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.entry_holder_reservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.entry_holder_reservation

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.entry_joined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.entry_joined

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.entry_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.entry_run

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.entry_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.entry_path

/-- info: 'Minerva.Process.Deadlock.ReceiptScripts.entry_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptScripts.entry_reachable

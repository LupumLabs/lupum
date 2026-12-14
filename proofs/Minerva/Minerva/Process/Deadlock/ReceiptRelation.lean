import Minerva.Process.Deadlock.ReceiptScripts
import Minerva.Process.Deadlock.ReceiptSuffix
import Minerva.Process.Deadlock.Transfer

/-! Canonical endpoint correspondence for arbitrary committed receipt subsets.
The reference keeps body and reservation ownership separate and consumes only
the longest ordered prefix of finished receipt producers. -/

namespace Minerva.Process.Deadlock.ReceiptRelation

open MinervaOrder.Spine ReceiptScripts

private def commitIndex {k : Nat} (thread : Thread k) : Option (Fin k) :=
  if bounds : 2 ≤ thread.val ∧ thread.val < k + 2 then
    some ⟨thread.val - 2, by omega⟩ else none

private def evidenceIndex {k : Nat} (thread : Thread k) : Option (Fin k) :=
  if bound : k + 2 ≤ thread.val then some ⟨thread.val - (k + 2), by omega⟩ else none

@[simp] private theorem commitIndex_aggregate (k : Nat) : commitIndex (aggregate k) = none := by
  simp [commitIndex, aggregate]
@[simp] private theorem commitIndex_owner (k : Nat) : commitIndex (owner k) = none := by
  simp [commitIndex, owner]
@[simp] private theorem commitIndex_commit {k : Nat} (i : Fin k) :
    commitIndex (commit i) = some i := by
  simp [commitIndex, commit, show i.val + 2 < k + 2 from by omega]
@[simp] private theorem commitIndex_evidence {k : Nat} (i : Fin k) :
    commitIndex (evidence i) = none := by
  simp [commitIndex, evidence, show ¬k + i.val + 2 < k + 2 from by omega]
@[simp] private theorem evidenceIndex_aggregate (k : Nat) :
    evidenceIndex (aggregate k) = none := by simp [evidenceIndex, aggregate]
@[simp] private theorem evidenceIndex_owner (k : Nat) : evidenceIndex (owner k) = none := by
  simp [evidenceIndex, owner]
@[simp] private theorem evidenceIndex_evidence {k : Nat} (i : Fin k) :
    evidenceIndex (evidence i) = some i := by
  simp [evidenceIndex, evidence, show k + 2 ≤ k + i.val + 2 from by omega]

private def ledger {k : Nat} (received : Fin k → Bool) (consumed : List (Fin k))
    (aggregateProgram : List (Join.Op Lock (Thread k)))
    (reservationHeld bodyHeld ownerConsumed : Bool) : Join.State Lock (Thread k) where
  program thread :=
    if thread = aggregate k then aggregateProgram
    else if thread = owner k then if reservationHeld then [.release reservation] else []
    else match commitIndex thread with
      | some i => if received i then [] else [.join (evidence i)]
      | none => []
  holder lock :=
    if lock = body then if bodyHeld then some (aggregate k) else none
    else if reservationHeld then some (owner k) else none
  joined thread :=
    if thread = owner k then ownerConsumed
    else match commitIndex thread with
      | some i => decide (i ∈ consumed)
      | none => match evidenceIndex thread with
        | some i => received i
        | none => false

@[simp] private theorem ledger_aggregate {k : Nat} (received : Fin k → Bool)
    (consumed aggregateProgram) (reservationHeld bodyHeld ownerConsumed) :
    (ledger received consumed aggregateProgram reservationHeld bodyHeld ownerConsumed).program
      (aggregate k) = aggregateProgram := by simp [ledger]
@[simp] private theorem ledger_owner {k : Nat} (received : Fin k → Bool)
    (consumed aggregateProgram) (reservationHeld bodyHeld ownerConsumed) :
    (ledger received consumed aggregateProgram reservationHeld bodyHeld ownerConsumed).program
      (owner k) = if reservationHeld then [.release reservation] else [] := by
  simp [ledger, Ne.symm (aggregate_ne_owner k)]
@[simp] private theorem ledger_commit {k : Nat} (received : Fin k → Bool)
    (consumed aggregateProgram) (reservationHeld bodyHeld ownerConsumed) (i : Fin k) :
    (ledger received consumed aggregateProgram reservationHeld bodyHeld ownerConsumed).program
      (commit i) = if received i then [] else [.join (evidence i)] := by simp [ledger]
@[simp] private theorem ledger_evidence {k : Nat} (received : Fin k → Bool)
    (consumed aggregateProgram) (reservationHeld bodyHeld ownerConsumed) (i : Fin k) :
    (ledger received consumed aggregateProgram reservationHeld bodyHeld ownerConsumed).program
      (evidence i) = [] := by simp [ledger]
@[simp] private theorem ledger_body {k : Nat} (received : Fin k → Bool)
    (consumed aggregateProgram) (reservationHeld bodyHeld ownerConsumed) :
    (ledger received consumed aggregateProgram reservationHeld bodyHeld ownerConsumed).holder
      body = if bodyHeld then some (aggregate k) else none := by simp [ledger]
@[simp] private theorem ledger_reservation {k : Nat} (received : Fin k → Bool)
    (consumed aggregateProgram) (reservationHeld bodyHeld ownerConsumed) :
    (ledger received consumed aggregateProgram reservationHeld bodyHeld ownerConsumed).holder
      reservation = if reservationHeld then some (owner k) else none := by
  simp [ledger, Ne.symm body_ne_reservation]
@[simp] private theorem ledger_joined_aggregate {k : Nat} (received : Fin k → Bool)
    (consumed aggregateProgram) (reservationHeld bodyHeld ownerConsumed) :
    (ledger received consumed aggregateProgram reservationHeld bodyHeld ownerConsumed).joined
      (aggregate k) = false := by simp [ledger]
@[simp] private theorem ledger_joined_owner {k : Nat} (received : Fin k → Bool)
    (consumed aggregateProgram) (reservationHeld bodyHeld ownerConsumed) :
    (ledger received consumed aggregateProgram reservationHeld bodyHeld ownerConsumed).joined
      (owner k) = ownerConsumed := by simp [ledger]
@[simp] private theorem ledger_joined_commit {k : Nat} (received : Fin k → Bool)
    (consumed aggregateProgram) (reservationHeld bodyHeld ownerConsumed) (i : Fin k) :
    (ledger received consumed aggregateProgram reservationHeld bodyHeld ownerConsumed).joined
      (commit i) = decide (i ∈ consumed) := by simp [ledger]
@[simp] private theorem ledger_joined_evidence {k : Nat} (received : Fin k → Bool)
    (consumed aggregateProgram) (reservationHeld bodyHeld ownerConsumed) (i : Fin k) :
    (ledger received consumed aggregateProgram reservationHeld bodyHeld ownerConsumed).joined
      (evidence i) = received i := by simp [ledger]

private theorem state_ext {k : Nat} {s t : Join.State Lock (Thread k)}
    (aggregateProgram : s.program (aggregate k) = t.program (aggregate k))
    (ownerProgram : s.program (owner k) = t.program (owner k))
    (commitPrograms : ∀ i, s.program (commit i) = t.program (commit i))
    (evidencePrograms : ∀ i, s.program (evidence i) = t.program (evidence i))
    (bodyHolder : s.holder body = t.holder body)
    (reservationHolder : s.holder reservation = t.holder reservation)
    (aggregateJoined : s.joined (aggregate k) = t.joined (aggregate k))
    (ownerJoined : s.joined (owner k) = t.joined (owner k))
    (commitJoined : ∀ i, s.joined (commit i) = t.joined (commit i))
    (evidenceJoined : ∀ i, s.joined (evidence i) = t.joined (evidence i)) : s = t := by
  have programs : s.program = t.program := by
    funext thread
    rcases thread_cases thread with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact aggregateProgram
    · exact ownerProgram
    · exact commitPrograms i
    · exact evidencePrograms i
  have holders : s.holder = t.holder := by
    funext lock
    fin_cases lock
    · exact bodyHolder
    · exact reservationHolder
  have joined : s.joined = t.joined := by
    funext thread
    rcases thread_cases thread with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact aggregateJoined
    · exact ownerJoined
    · exact commitJoined i
    · exact evidenceJoined i
  cases s
  cases t
  simp_all only

def consumedPrefix {k : Nat} (c : ReceiptSuffix.State k) : List (Fin k) :=
  (List.finRange k).takeWhile c.received

def pending {k : Nat} (c : ReceiptSuffix.State k) : List (Fin k) :=
  (List.finRange k).dropWhile c.received

def aggregateResidual {k : Nat} (c : ReceiptSuffix.State k) : List (Join.Op Lock (Thread k)) :=
  if c.bodyHeld then
    (pending c).map (fun i => .join (commit i)) ++
      (if c.reservationHeld then [.join (owner k), .release body] else [.release body])
  else []

/-- The bitmap selects producer completion; ordered ghost consumption stops at its first gap. -/
def canonical {k : Nat} (c : ReceiptSuffix.State k) : Join.State Lock (Thread k) :=
  ledger c.received (consumedPrefix c) (aggregateResidual c) c.reservationHeld c.bodyHeld
    (!c.reservationHeld)

def Represents {k : Nat} (c : ReceiptSuffix.State k) (s : Join.State Lock (Thread k)) : Prop :=
  s = canonical c

/-- Receipt completion and evidence consumption refer to the same indexed obligation. -/
theorem canonical_receipts {k : Nat} (c : ReceiptSuffix.State k) (i : Fin k) :
    (canonical c).program (commit i) = (if c.received i then [] else [.join (evidence i)]) ∧
      (canonical c).program (evidence i) = [] ∧
      (canonical c).joined (evidence i) = c.received i := by simp [canonical]

/-- Later finished producers remain unconsumed beyond the first missing receipt. -/
theorem canonical_consumption {k : Nat} (c : ReceiptSuffix.State k) (i : Fin k) :
    (canonical c).joined (commit i) = decide (i ∈ consumedPrefix c) ∧
      (canonical c).joined (owner k) = !c.reservationHeld ∧
      (canonical c).joined (aggregate k) = false := by simp [canonical]

/-- Body and reservation stay with their distinct script owners until their own releases. -/
theorem canonical_owners {k : Nat} (c : ReceiptSuffix.State k) :
    (canonical c).holder body = (if c.bodyHeld then some (aggregate k) else none) ∧
      (canonical c).holder reservation = (if c.reservationHeld then some (owner k) else none) ∧
      (canonical c).program (owner k) = (if c.reservationHeld then [.release reservation] else []) ∧
      (canonical c).program (aggregate k) = aggregateResidual c := by simp [canonical]

private def remainingProgram {k : Nat} (todo : List (Fin k)) : List (Join.Op Lock (Thread k)) :=
  todo.map (fun i => .join (commit i)) ++ [.join (owner k), .release body]

private def collecting {k : Nat} (received : Fin k → Bool)
    (consumed todo : List (Fin k)) : Join.State Lock (Thread k) :=
  ledger received consumed (remainingProgram todo) true true false

private theorem fire_commit {k : Nat} (received : Fin k → Bool)
    (consumed todo : List (Fin k)) (i : Fin k) (missing : received i = false) :
    Join.fire (collecting received consumed todo) (commit i) =
      some (collecting (Function.update received i true) consumed todo) := by
  unfold Join.fire
  simp only [collecting, ledger_commit, missing, Bool.false_eq_true, ↓reduceIte,
    ledger_evidence, ledger_joined_evidence, and_self]
  congr 1
  apply state_ext
  · simp [Function.update, Ne.symm (commit_ne_aggregate i)]
  · simp [Function.update, Ne.symm (commit_ne_owner i)]
  · intro j
    by_cases same : j = i
    · subst j
      simp
    · have different : commit j ≠ commit i := fun equal => same (commit_injective k equal)
      simp [Function.update, same, different]
  · intro j
    simp [Function.update, Ne.symm (commit_ne_evidence i j)]
  · simp
  · simp
  · simp [Function.update, Ne.symm (evidence_ne_aggregate i)]
  · simp [Function.update, Ne.symm (evidence_ne_owner i)]
  · intro j
    simp [Function.update, commit_ne_evidence]
  · intro j
    by_cases same : j = i
    · subst j
      simp
    · have different : evidence j ≠ evidence i := fun equal => same (evidence_injective k equal)
      simp [Function.update, same, different]

private def marked {k : Nat} (received : Fin k → Bool) (selected : List (Fin k)) : Fin k → Bool :=
  fun i => if i ∈ selected then true else received i

private theorem commit_selected {k : Nat} (selected : List (Fin k))
    (distinct : selected.Nodup) (received : Fin k → Bool) (todo : List (Fin k))
    (missing : ∀ i ∈ selected, received i = false) :
    Join.system.Reach (collecting received [] todo) (collecting (marked received selected) [] todo) := by
  induction selected generalizing received with
  | nil =>
      have same : marked received [] = received := by funext i; simp [marked]
      rw [same]
      exact LTS.Reach.refl Join.system _
  | cons i rest ih =>
      obtain ⟨fresh, restDistinct⟩ := List.nodup_cons.mp distinct
      have advanced := fire_commit received [] todo i (missing i (by simp))
      have restMissing : ∀ j ∈ rest, (Function.update received i true) j = false := by
        intro j member
        have different : j ≠ i := fun same => fresh (same ▸ member)
        simpa [Function.update, different] using missing j (by simp [member])
      have continued := ih restDistinct (Function.update received i true) restMissing
      have same : marked (Function.update received i true) rest = marked received (i :: rest) := by
        funext j
        by_cases equal : j = i <;> by_cases member : j ∈ rest <;>
          simp [marked, Function.update, equal, member]
      rw [same] at continued
      exact continued.head advanced

private theorem fire_collect {k : Nat} (received : Fin k → Bool)
    (consumed todo : List (Fin k)) (i : Fin k)
    (present : received i = true) (unspent : i ∉ consumed) :
    Join.fire (collecting received consumed (i :: todo)) (aggregate k) =
      some (collecting received (consumed ++ [i]) todo) := by
  have headProgram : (collecting received consumed (i :: todo)).program (aggregate k) =
      .join (commit i) :: remainingProgram todo := by
    simp [collecting, remainingProgram]
  have completed : (collecting received consumed (i :: todo)).program (commit i) = [] := by
    simp [collecting, present]
  have available : (collecting received consumed (i :: todo)).joined (commit i) = false := by
    simp [collecting, unspent]
  unfold Join.fire
  rw [headProgram]
  dsimp only
  rw [if_pos ⟨completed, available⟩]
  congr 1
  apply state_ext
  · simp [collecting]
  · simp [collecting, Function.update, Ne.symm (aggregate_ne_owner k)]
  · intro j
    simp [collecting, Function.update]
  · intro j
    simp [collecting, Function.update]
  · simp [collecting]
  · simp [collecting]
  · simp [collecting, Function.update, Ne.symm (commit_ne_aggregate i)]
  · simp [collecting, Function.update, Ne.symm (commit_ne_owner i)]
  · intro j
    by_cases same : j = i
    · subst j
      simp [collecting]
    · have different : commit j ≠ commit i := fun equal => same (commit_injective k equal)
      simp [collecting, Function.update, same, different]
  · intro j
    simp [collecting, Function.update, Ne.symm (commit_ne_evidence i j)]

private theorem consume_prefix {k : Nat} (received : Fin k → Bool)
    (todo consumed : List (Fin k)) (distinct : (consumed ++ todo).Nodup) :
    Join.system.Reach (collecting received consumed todo)
      (collecting received (consumed ++ todo.takeWhile received) (todo.dropWhile received)) := by
  induction todo generalizing consumed with
  | nil => simpa using LTS.Reach.refl Join.system (collecting received consumed [])
  | cons i rest ih =>
      cases present : received i with
      | false => simpa [present] using
          LTS.Reach.refl Join.system (collecting received consumed (i :: rest))
      | true =>
          have disjoint := (List.nodup_append.mp distinct).2.2
          have unspent : i ∉ consumed := fun member => disjoint i member i (by simp) rfl
          have nextDistinct : ((consumed ++ [i]) ++ rest).Nodup := by
            simpa only [List.append_assoc, List.singleton_append] using distinct
          have continued := ih (consumed ++ [i]) nextDistinct
          have reached := continued.head (fire_collect received consumed rest i present unspent)
          simpa [present, List.append_assoc] using reached

private theorem entry_collecting (k : Nat) :
    entry k = collecting (fun _ => false) [] (List.finRange k) := by
  apply state_ext <;>
    simp [collecting, remainingProgram, aggregateTail, commitThreads, List.map_map]

private theorem subset_collecting_reachable {k : Nat} (received : Fin k → Bool) :
    Join.system.Reach (Join.root (program k))
      (collecting received [] (List.finRange k)) := by
  let selected := (List.finRange k).filter received
  have selectedDistinct : selected.Nodup := (List.nodup_finRange k).filter _
  have selectedMissing : ∀ i ∈ selected, (fun _ : Fin k => false) i = false := by
    intro i member
    rfl
  have committed := commit_selected selected selectedDistinct (fun _ => false)
    (List.finRange k) selectedMissing
  have exactBits : marked (fun _ => false) selected = received := by
    funext i
    cases bit : received i <;> simp [marked, selected, bit]
  rw [exactBits, ← entry_collecting k] at committed
  exact (entry_reachable k).trans committed

private theorem fire_owner {k : Nat} (received : Fin k → Bool) (consumed : List (Fin k))
    (aggregateProgram : List (Join.Op Lock (Thread k))) :
    Join.fire (ledger received consumed aggregateProgram true true false) (owner k) =
      some (ledger received consumed aggregateProgram false true false) := by
  unfold Join.fire
  simp only [ledger_owner, ↓reduceIte, ledger_reservation]
  congr 1
  apply state_ext
  · simp [Function.update]
  · simp
  · intro i
    simp [Function.update]
  · intro i
    simp [Function.update]
  · simp [Function.update]
  · simp
  · simp
  · simp
  · intro i
    simp
  · intro i
    simp

private theorem fire_join_owner {k : Nat} (received : Fin k → Bool) (consumed : List (Fin k)) :
    Join.fire (ledger received consumed [.join (owner k), .release body] false true false)
      (aggregate k) = some (ledger received consumed [.release body] false true true) := by
  unfold Join.fire
  simp only [ledger_aggregate, ledger_owner, ledger_joined_owner, Bool.false_eq_true, if_false,
    and_self, if_true]
  congr 1
  apply state_ext
  · simp
  · simp [Function.update, Ne.symm (aggregate_ne_owner k)]
  · intro i
    simp [Function.update]
  · intro i
    simp [Function.update]
  · simp
  · simp
  · simp [Function.update]
  · simp
  · intro i
    simp [Function.update]
  · intro i
    simp [Function.update]

private theorem fire_body {k : Nat} (received : Fin k → Bool) (consumed : List (Fin k)) :
    Join.fire (ledger received consumed [.release body] false true true) (aggregate k) =
      some (ledger received consumed [] false false true) := by
  unfold Join.fire
  simp only [ledger_aggregate, ledger_body, ↓reduceIte]
  congr 1
  apply state_ext
  · simp
  · simp [Function.update, Ne.symm (aggregate_ne_owner k)]
  · intro i
    simp [Function.update]
  · intro i
    simp [Function.update]
  · simp
  · simp [Function.update, Ne.symm body_ne_reservation]
  · simp
  · simp
  · intro i
    simp
  · intro i
    simp

private theorem drop_all {α : Type} (received : α → Bool) (todo : List α)
    (complete : ∀ i ∈ todo, received i = true) : todo.dropWhile received = [] := by
  induction todo with
  | nil => rfl
  | cons i rest ih =>
      have first := complete i (by simp)
      simpa [first] using ih (fun j member => complete j (by simp [member]))

/-- Every invariant bitmap subset has its exact canonical witness reachable from the free script root. -/
theorem canonical_reachable {k : Nat} (c : ReceiptSuffix.State k) (valid : ReceiptSuffix.Invariant c) :
    Join.system.Reach (Join.root (program k)) (canonical c) := by
  have collected := subset_collecting_reachable c.received
  have normalized := consume_prefix c.received (List.finRange k) []
    (by simpa using List.nodup_finRange k)
  have normalizedReach := collected.trans normalized
  change Join.system.Reach (Join.root (program k))
    (collecting c.received (consumedPrefix c) (pending c)) at normalizedReach
  cases reservationHeld : c.reservationHeld with
  | true =>
      have bodyHeld : c.bodyHeld = true := by
        cases body : c.bodyHeld with
        | true => rfl
        | false => have released := (valid.2 body).2; simp [reservationHeld] at released
      simpa [canonical, aggregateResidual, reservationHeld, bodyHeld, collecting, remainingProgram]
        using normalizedReach
  | false =>
      have complete := valid.1 reservationHeld
      have noPending : pending c = [] := drop_all c.received _ (fun i _ => complete i)
      rw [noPending] at normalizedReach
      change Join.system.Reach (Join.root (program k))
        (ledger c.received (consumedPrefix c) [.join (owner k), .release body] true true false)
        at normalizedReach
      have released := normalizedReach.tail
        (fire_owner c.received (consumedPrefix c) [.join (owner k), .release body])
      have joined := released.tail (fire_join_owner c.received (consumedPrefix c))
      cases bodyHeld : c.bodyHeld with
      | true =>
          simpa [canonical, aggregateResidual, reservationHeld, bodyHeld, noPending] using joined
      | false =>
          simpa [canonical, aggregateResidual, reservationHeld, bodyHeld] using
            joined.tail (fire_body c.received (consumedPrefix c))

/-- Endpoint coverage quantifies over every service-reachable commitment subset. -/
theorem endpoint_coverage {k : Nat} {c : ReceiptSuffix.State k}
    (reached : (ReceiptSuffix.service k).Reach (ReceiptSuffix.entry k) c) :
    ∃ s, Join.system.Reach (Join.root (program k)) s ∧ Represents c s := by
  exact ⟨canonical c, canonical_reachable c
    (ReceiptSuffix.reachable_invariant (ReceiptSuffix.service_reach_full reached)), rfl⟩

private theorem final_terminal {k : Nat} {s : Join.State Lock (Thread k)} (finished : Join.Final s) :
    Join.system.Terminal s := by
  rw [Join.terminal_iff]
  intro thread
  simp [Join.fire, finished thread]

private theorem canonical_final {k : Nat} {c : ReceiptSuffix.State k} (finished : ReceiptSuffix.Final c) :
    Join.Final (canonical c) := by
  obtain ⟨complete, reservationHeld, bodyHeld⟩ := finished
  intro thread
  rcases thread_cases thread with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [canonical, aggregateResidual, bodyHeld]
  · simp [canonical, reservationHeld]
  · simp [canonical, complete i]
  · simp [canonical]

/-- Script finality reads bitmap commitment and both owner releases independently of concrete terminality. -/
theorem finality_of_related {k : Nat} {c : ReceiptSuffix.State k}
    {s : Join.State Lock (Thread k)} (related : Represents c s) (finished : Join.Final s) :
    ReceiptSuffix.Final c := by
  change s = canonical c at related
  subst s
  have complete : ReceiptSuffix.AllReceived c := by
    intro i
    have producerDone := finished (commit i)
    cases bit : c.received i with
    | true => rfl
    | false => simp [canonical, bit] at producerDone
  have reservationHeld : c.reservationHeld = false := by
    have ownerDone := finished (owner k)
    cases held : c.reservationHeld with
    | false => rfl
    | true => simp [canonical, held] at ownerDone
  have bodyHeld : c.bodyHeld = false := by
    have aggregateDone := finished (aggregate k)
    cases held : c.bodyHeld with
    | false => rfl
    | true =>
        simp [canonical, aggregateResidual, held, reservationHeld] at aggregateDone
  exact ⟨complete, reservationHeld, bodyHeld⟩

/-- Every reachable related service-terminal endpoint is script-terminal. -/
theorem blocking {k : Nat} {c : ReceiptSuffix.State k} {s : Join.State Lock (Thread k)}
    (_reached : (ReceiptSuffix.service k).Reach (ReceiptSuffix.entry k) c)
    (_scriptReached : Join.system.Reach (Join.root (program k)) s) (related : Represents c s)
    (terminal : (ReceiptSuffix.service k).Terminal c) : Join.system.Terminal s := by
  change s = canonical c at related
  subst s
  exact final_terminal (canonical_final ((ReceiptSuffix.service_terminal_iff_final c).mp terminal))

/-- Finality reflection uses the same related endpoint supplied to blocking. -/
theorem finality {k : Nat} {c : ReceiptSuffix.State k} {s : Join.State Lock (Thread k)}
    (_reached : (ReceiptSuffix.service k).Reach (ReceiptSuffix.entry k) c)
    (_scriptReached : Join.system.Reach (Join.root (program k)) s) (related : Represents c s)
    (_terminal : (ReceiptSuffix.service k).Terminal c) (finished : Join.Final s) : ReceiptSuffix.Final c :=
  finality_of_related related finished

/-- Duplicate notifications preserve the entire canonical receipt/owner correspondence. -/
theorem duplicate_preserves {k : Nat} {c t : ReceiptSuffix.State k}
    {s : Join.State Lock (Thread k)} {i : Fin k} (related : Represents c s)
    (duplicate : ReceiptSuffix.Step c (.duplicate i) t) : Represents t s := by
  exact ReceiptSuffix.duplicate_identity duplicate ▸ related

/-- The accepted finite script certificate transfers through canonical endpoint coverage. -/
theorem service_deadlockFree (k : Nat) :
    DeadlockFree (ReceiptSuffix.service k) ReceiptSuffix.Final (ReceiptSuffix.entry k) := by
  refine deadlockFree_of_endpoint_coverage (ReceiptSuffix.service k) Join.system ReceiptSuffix.Final
    Join.Final (ReceiptSuffix.entry k) (Join.root (program k)) Represents ?_ ?_ ?_ (deadlockFree k)
  · intro c reached
    exact endpoint_coverage reached
  · intro c s reached scriptReached related terminal
    exact blocking reached scriptReached related terminal
  · intro c s reached scriptReached related terminal finished
    exact finality reached scriptReached related terminal finished

end Minerva.Process.Deadlock.ReceiptRelation

/-- info: 'Minerva.Process.Deadlock.ReceiptRelation.canonical_receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptRelation.canonical_receipts
/-- info: 'Minerva.Process.Deadlock.ReceiptRelation.canonical_consumption' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptRelation.canonical_consumption
/-- info: 'Minerva.Process.Deadlock.ReceiptRelation.canonical_owners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptRelation.canonical_owners
/-- info: 'Minerva.Process.Deadlock.ReceiptRelation.canonical_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptRelation.canonical_reachable
/-- info: 'Minerva.Process.Deadlock.ReceiptRelation.endpoint_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptRelation.endpoint_coverage
/-- info: 'Minerva.Process.Deadlock.ReceiptRelation.finality_of_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptRelation.finality_of_related
/-- info: 'Minerva.Process.Deadlock.ReceiptRelation.blocking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptRelation.blocking
/-- info: 'Minerva.Process.Deadlock.ReceiptRelation.finality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptRelation.finality
/-- info: 'Minerva.Process.Deadlock.ReceiptRelation.duplicate_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptRelation.duplicate_preserves
/-- info: 'Minerva.Process.Deadlock.ReceiptRelation.service_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptRelation.service_deadlockFree

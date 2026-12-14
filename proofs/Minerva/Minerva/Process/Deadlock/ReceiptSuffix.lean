import Minerva.Process.Deadlock.Basic

/-! A closed local suffix with resident receipt evidence and distinct reservation
and body releases. Duplicate notifications are raw identity steps; the explicit
service projection omits those events when measuring useful blockage. -/

namespace Minerva.Process.Deadlock.ReceiptSuffix

open MinervaOrder.Spine

structure State (k : Nat) where
  received : Fin k → Bool
  reservationHeld : Bool
  bodyHeld : Bool

def entry (k : Nat) : State k := ⟨fun _ => false, true, true⟩

def AllReceived {k : Nat} (s : State k) : Prop := ∀ i, s.received i = true

def Final {k : Nat} (s : State k) : Prop :=
  AllReceived s ∧ s.reservationHeld = false ∧ s.bodyHeld = false

/-- Release order is separate from receipt completion. -/
def Invariant {k : Nat} (s : State k) : Prop :=
  (s.reservationHeld = false → AllReceived s) ∧
    (s.bodyHeld = false → AllReceived s ∧ s.reservationHeld = false)

inductive Action (k : Nat)
  | commit (index : Fin k)
  | duplicate (index : Fin k)
  | releaseReservation
  | releaseBody

inductive Step {k : Nat} : State k → Action k → State k → Prop
  | commit (s : State k) (i : Fin k) (missing : s.received i = false) :
      Step s (.commit i) { s with received := Function.update s.received i true }
  | duplicate (s : State k) (i : Fin k) (present : s.received i = true) :
      Step s (.duplicate i) s
  | releaseReservation (s : State k) (complete : AllReceived s)
      (held : s.reservationHeld = true) :
      Step s .releaseReservation { s with reservationHeld := false }
  | releaseBody (s : State k) (complete : AllReceived s)
      (released : s.reservationHeld = false) (held : s.bodyHeld = true) :
      Step s .releaseBody { s with bodyHeld := false }

def system (k : Nat) : LTS (State k) (Action k) := ⟨Step⟩

def Productive {k : Nat} : Action k → Prop
  | .duplicate _ => False
  | _ => True

/-- Useful local service uses the same rules, explicitly excluding duplicate stutters. -/
def service (k : Nat) : LTS (State k) (Action k) :=
  ⟨fun s action t => Step s action t ∧ Productive action⟩

private theorem missing_or_all {k : Nat} (received : Fin k → Bool) :
    (∃ i, received i = false) ∨ ∀ i, received i = true := by
  induction k with
  | zero => exact Or.inr (fun i => Fin.elim0 i)
  | succ k ih =>
      cases first : received 0 with
      | false => exact Or.inl ⟨0, first⟩
      | true =>
          rcases ih (fun i => received i.succ) with ⟨i, missing⟩ | complete
          · exact Or.inl ⟨i.succ, missing⟩
          · exact Or.inr (Fin.cases first complete)

private theorem all_update {k : Nat} (s : State k) (i : Fin k)
    (complete : AllReceived s) :
    AllReceived { s with received := Function.update s.received i true } := by
  intro j
  by_cases same : j = i
  · simp [same]
  · simpa [Function.update, same] using complete j

/-- The suffix starts before any bitmap commitment and with both owners retained. -/
theorem entry_invariant (k : Nat) : Invariant (entry k) := by
  simp [Invariant, entry]

/-- Every raw event preserves the receipt and release-order obligations. -/
theorem invariant_step {k : Nat} {s t : State k} {action : Action k}
    (valid : Invariant s) (stepped : Step s action t) : Invariant t := by
  cases stepped with
  | commit i missing =>
      exact ⟨fun released => all_update s i (valid.1 released), fun released =>
        ⟨all_update s i (valid.2 released).1, (valid.2 released).2⟩⟩
  | duplicate => exact valid
  | releaseReservation complete held =>
      exact ⟨fun _ => complete, fun _ => ⟨complete, rfl⟩⟩
  | releaseBody complete released held =>
      exact ⟨fun _ => complete, fun _ => ⟨complete, released⟩⟩

/-- Reachability retains distinct reservation and body obligations. -/
theorem reachable_invariant {k : Nat} {s : State k}
    (reached : (system k).Reach (entry k) s) : Invariant s := by
  induction reached with
  | refl => exact entry_invariant k
  | tail _ moved ih =>
      obtain ⟨action, stepped⟩ := moved
      exact invariant_step ih stepped

/-- Committed receipt facts persist through every raw event. -/
theorem received_persistent {k : Nat} {s t : State k} (i : Fin k)
    (reached : (system k).Reach s t) (present : s.received i = true) :
    t.received i = true := by
  induction reached with
  | refl => exact present
  | tail _ moved ih =>
      obtain ⟨action, stepped⟩ := moved
      cases stepped with
      | commit j missing =>
          by_cases same : i = j
          · simp [same]
          · simpa [Function.update, same] using ih
      | duplicate => exact ih
      | releaseReservation => exact ih
      | releaseBody => exact ih

/-- Duplicate processing changes no receipt or owner field. -/
theorem duplicate_identity {k : Nat} {s t : State k} {i : Fin k}
    (stepped : Step s (.duplicate i) t) : t = s := by
  cases stepped
  rfl

/-- Every useful service step is an unchanged raw step. -/
theorem service_step_full {k : Nat} {s t : State k} {action : Action k}
    (stepped : (service k).step s action t) : (system k).step s action t := stepped.1

/-- Service paths are raw paths, so raw reach invariants apply. -/
theorem service_reach_full {k : Nat} {s t : State k}
    (reached : (service k).Reach s t) : (system k).Reach s t := by
  induction reached with
  | refl => exact LTS.Reach.refl (system k) s
  | tail _ moved ih =>
      obtain ⟨action, stepped⟩ := moved
      exact ih.tail (service_step_full stepped)

/-- Every unfinished suffix has a specified useful local operation. -/
theorem service_progress {k : Nat} (s : State k) :
    Final s ∨ ∃ action t, (service k).step s action t := by
  rcases missing_or_all s.received with ⟨i, missing⟩ | complete
  · exact Or.inr ⟨.commit i, _, Step.commit s i missing, trivial⟩
  · cases reservation : s.reservationHeld with
    | true => exact Or.inr ⟨.releaseReservation, _, Step.releaseReservation s complete reservation,
        trivial⟩
    | false =>
        cases body : s.bodyHeld with
        | true => exact Or.inr ⟨.releaseBody, _, Step.releaseBody s complete reservation body,
            trivial⟩
        | false => exact Or.inl ⟨complete, reservation, body⟩

/-- Useful service is quiescent exactly when receipts and both releases are complete. -/
theorem service_terminal_iff_final {k : Nat} (s : State k) :
    (service k).Terminal s ↔ Final s := by
  constructor
  · intro terminal
    rcases service_progress s with complete | ⟨action, t, stepped⟩
    · exact complete
    · exact False.elim (terminal action t stepped)
  · rintro ⟨complete, reservation, body⟩ action t ⟨stepped, productive⟩
    cases stepped with
    | commit i missing => simp [complete i] at missing
    | duplicate => exact productive
    | releaseReservation _ held => simp [reservation] at held
    | releaseBody _ _ held => simp [body] at held

end Minerva.Process.Deadlock.ReceiptSuffix

/-- info: 'Minerva.Process.Deadlock.ReceiptSuffix.entry_invariant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptSuffix.entry_invariant
/-- info: 'Minerva.Process.Deadlock.ReceiptSuffix.invariant_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptSuffix.invariant_step
/-- info: 'Minerva.Process.Deadlock.ReceiptSuffix.reachable_invariant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptSuffix.reachable_invariant
/-- info: 'Minerva.Process.Deadlock.ReceiptSuffix.received_persistent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptSuffix.received_persistent
/-- info: 'Minerva.Process.Deadlock.ReceiptSuffix.duplicate_identity' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptSuffix.duplicate_identity
/-- info: 'Minerva.Process.Deadlock.ReceiptSuffix.service_step_full' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptSuffix.service_step_full
/-- info: 'Minerva.Process.Deadlock.ReceiptSuffix.service_reach_full' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptSuffix.service_reach_full
/-- info: 'Minerva.Process.Deadlock.ReceiptSuffix.service_progress' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptSuffix.service_progress
/-- info: 'Minerva.Process.Deadlock.ReceiptSuffix.service_terminal_iff_final' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptSuffix.service_terminal_iff_final

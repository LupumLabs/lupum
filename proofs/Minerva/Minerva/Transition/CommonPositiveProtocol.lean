import Minerva.Transition.AffineProbeBudget

set_option autoImplicit false

/-!
# One public protocol for positive states

A supplied machine determines the response and next machine state for each
return, or the verdict of a source terminal. Many concrete states and actual
rows can realize it. To cover a family of positive starts, relate every start
to the same initial machine state. Other states impose no machine obligations.
-/

namespace Minerva.Transition.CommonPositiveProtocol

open TypedExitTesting
open AffineProbeBudget (Charge Runs ends_iff_exists_runs)

universe i
variable {I : Interface.{i}} {conv : I.Terminal → Bool} {v : I.View} {d : Nat}

structure Machine (I : Interface.{i}) (conv : I.Terminal → Bool) where
  Control : I.View → Type i
  represents : {v : I.View} → Control v → I.State v → Prop
  step : {v : I.View} → Control v → (a : I.Command v) →
    (Σ r : I.Response a, Control (I.next r)) ⊕ Bool
  returns : ∀ {v} {control : Control v} {s : I.State v} {a : I.Command v}
      {r : I.Response a} {t : I.State (I.next r)},
    represents control s → I.row s a (.inl ⟨r, t⟩) →
    ∃ control', step control a = .inl ⟨r, control'⟩ ∧ represents control' t
  terminates : ∀ {v} {control : Control v} {s : I.State v} {a : I.Command v} {reason},
    represents control s → I.row s a (.inr reason) → step control a = .inr (conv reason)

namespace Machine

theorem lift_return (machine : Machine I conv) {control : machine.Control v}
    {s : I.State v} {a : I.Command v} {r : I.Response a} {control' : machine.Control (I.next r)}
    (represented : machine.represents control s) (step : machine.step control a = .inl ⟨r, control'⟩) :
    ∃ t, I.row s a (.inl ⟨r, t⟩) ∧ machine.represents control' t := by
  obtain ⟨outcome, row⟩ := I.total s a
  rcases outcome with ⟨r', t⟩ | reason
  · obtain ⟨next, actual, nextRep⟩ := machine.returns represented row
    have same : (⟨r', next⟩ : Σ r : I.Response a, machine.Control (I.next r)) = ⟨r, control'⟩ :=
      Sum.inl.inj (actual.symm.trans step)
    cases same
    exact ⟨t, row, nextRep⟩
  · have impossible := (machine.terminates represented row).symm.trans step
    cases impossible

/-- The terminal verdict is common. Each lift retains its own actual reason. -/
theorem lift_terminal (machine : Machine I conv) {control : machine.Control v}
    {s : I.State v} {a : I.Command v} {pass : Bool}
    (represented : machine.represents control s) (step : machine.step control a = .inr pass) :
    ∃ reason, I.row s a (.inr reason) ∧ conv reason = pass := by
  obtain ⟨outcome, row⟩ := I.total s a
  rcases outcome with ⟨r, t⟩ | reason
  · obtain ⟨next, actual, _⟩ := machine.returns represented row
    have impossible := actual.symm.trans step
    cases impossible
  · exact ⟨reason, row, Sum.inr.inj ((machine.terminates represented row).symm.trans step)⟩

def evaluate (machine : Machine I conv) (charge : Charge I) :
    {d : Nat} → {v : I.View} → Client I d v → machine.Control v → Bool × Nat
  | _, _, .halt pass, _ => (pass, 0)
  | _, _, .act a branch, control =>
    match machine.step control a with
    | .inr pass => (pass, charge a)
    | .inl ⟨r, next⟩ =>
      let (pass, spend) := machine.evaluate charge (branch r) next
      (pass, charge a + spend)

theorem run_agrees (machine : Machine I conv) (charge : Charge I) (c : Client I d v)
    (control : machine.Control v) {s : I.State v} (represented : machine.represents control s)
    {e : Ending I.Terminal} {k : Nat} (run : Runs charge c s e k) :
    (machine.evaluate charge c control).2 = k ∧
      ((machine.evaluate charge c control).1 = true ↔ e.Accepted conv) := by
  induction c generalizing k with
  | halt pass =>
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨rfl, Iff.rfl⟩
  | act a branch ih =>
    rcases run with ⟨reason, row, rfl, rfl⟩ | ⟨r, t, rest, row, tail, rfl⟩
    · rw [evaluate, machine.terminates represented row]
      exact ⟨rfl, Iff.rfl⟩
    · obtain ⟨next, step, nextRep⟩ := machine.returns represented row
      rw [evaluate, step]
      obtain ⟨cost, verdict⟩ := ih r next nextRep tail
      exact ⟨congrArg (charge a + ·) cost, verdict⟩

theorem exists_run (machine : Machine I conv) (charge : Charge I) (c : Client I d v)
    (control : machine.Control v) {s : I.State v} (represented : machine.represents control s) :
    ∃ e, Runs charge c s e (machine.evaluate charge c control).2 ∧
      (e.Accepted conv ↔ (machine.evaluate charge c control).1 = true) := by
  obtain ⟨e, ends⟩ := c.exists_ending s
  obtain ⟨k, run⟩ := (ends_iff_exists_runs charge c s e).1 ends
  obtain ⟨cost, verdict⟩ := machine.run_agrees charge c control represented run
  exact ⟨e, cost.symm ▸ run, verdict.symm⟩

end Machine

end Minerva.Transition.CommonPositiveProtocol

/-- info: 'Minerva.Transition.CommonPositiveProtocol.Machine' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CommonPositiveProtocol.Machine

/-- info: 'Minerva.Transition.CommonPositiveProtocol.Machine.lift_return' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CommonPositiveProtocol.Machine.lift_return

/-- info: 'Minerva.Transition.CommonPositiveProtocol.Machine.lift_terminal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CommonPositiveProtocol.Machine.lift_terminal

/-- info: 'Minerva.Transition.CommonPositiveProtocol.Machine.evaluate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CommonPositiveProtocol.Machine.evaluate

/-- info: 'Minerva.Transition.CommonPositiveProtocol.Machine.run_agrees' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CommonPositiveProtocol.Machine.run_agrees

/-- info: 'Minerva.Transition.CommonPositiveProtocol.Machine.exists_run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CommonPositiveProtocol.Machine.exists_run

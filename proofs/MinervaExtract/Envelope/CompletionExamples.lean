import Envelope.Completion

/-! Completion regressions use an infinite carrier and an unobserved call counter.
These are Lean evaluators, not generated Rust correspondence instances. -/

namespace Envelope.Execution.Examples

open Aeneas Aeneas.Std Result MinervaOrder.FairClosure

def action (_ : Unit) (s : ℕ) : ℕ := max s 1

def evaluate (_ : Unit) (c : ℕ × ℕ) : Result (ℕ × ℕ) :=
  ok (max c.1 1, c.2 + 1)

def represents (c : ℕ × ℕ) (s : ℕ) : Prop := c.1 = s

def check (c : ℕ × ℕ) : Result Bool := ok (decide (1 ≤ c.1))

private theorem execution : Certificate evaluate action represents := by
  constructor
  intro c s hs i
  exact ⟨(max c.1 1, c.2 + 1), rfl, by simpa [represents, action] using congrArg (max · 1) hs⟩

private theorem terminal : TerminalCertificate check action represents := by
  constructor
  intro c s hs hc i
  have hbound : 1 ≤ c.1 := by simpa [check] using hc
  change max s 1 = s
  exact max_eq_left (hs ▸ hbound)

private theorem barrier : Barrier action := by
  intro x z hx hz i
  have hfixed : max z 1 = z := hz ()
  exact max_le hx (max_eq_left_iff.mp hfixed)

/-- Concrete bookkeeping can keep changing after the represented state is terminal. -/
theorem completed_observation (w : List Unit) {c c' : ℕ × ℕ} {s : ℕ}
    (hs : represents c s) (hc : complete evaluate check w c = ok (.completed c')) :
    represents c' (stepWord action w s) ∧
      LeastCommonFixed action s (stepWord action w s) :=
  execution.complete_sound terminal barrier w (fun x _ _ => Nat.le_max_left x 1) hs hc

theorem unconditional_check_unsound :
    ¬TerminalCertificate (fun _ => ok true) action represents := by
  intro cert
  have hfixed := cert.sound (0, 0) 0 rfl rfl ()
  norm_num [action] at hfixed

example : complete evaluate check [] (0, 7) = ok (.unconfirmed (0, 7)) := rfl

example : complete evaluate (fun _ => ok false) [] (3, 7) =
    ok (.unconfirmed (3, 7)) := rfl

example : complete evaluate check [] (3, 7) = ok (.completed (3, 7)) := rfl

example : complete evaluate check [(), ()] (0, 7) = ok (.completed (1, 9)) := rfl

example (e : Error) : complete (fun (_ : Unit) (_ : ℕ) => fail e)
    (fun _ => ok true) [()] 0 = fail e := rfl

example (e : Error) : complete evaluate (fun _ => fail e) [()] (0, 0) = fail e := rfl

example : complete evaluate (fun _ => div) [()] (0, 0) = div := rfl

example : complete (fun (_ : Unit) (_ : ℕ) => div)
    (fun _ => ok true) [()] 0 = div := rfl

end Envelope.Execution.Examples

/-- info: 'Envelope.Execution.Examples.completed_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Execution.Examples.completed_observation

/-- info: 'Envelope.Execution.Examples.unconditional_check_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Execution.Examples.unconditional_check_unsound

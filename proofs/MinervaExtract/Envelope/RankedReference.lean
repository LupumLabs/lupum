import Envelope.Completion
import MinervaOrder.RankedInterpreter

/-!
# Checked reference completion

The indexed certificates below name the flat Lean reference evaluator. They
are not certificates for generated Rust code. Extraction must replace this
contact with a proved source-derived evaluator before a Rust claim is admitted.
-/

namespace Envelope.RankedReference

open Aeneas Aeneas.Std Result
open MinervaOrder.RankedChecked MinervaOrder.RankedProgram
open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure

private def lift {α : Type*} : Option α → Result α
  | some value => ok value
  | none => fail .panic

variable {n : ℕ} {raw : Syntax n}

def eval (_ : Checked raw) (i : Fin n) (s : raw.State) : Result raw.State :=
  lift (select raw i s)

def checkTerminal (_ : Checked raw) (s : raw.State) : Result Bool :=
  lift (completion raw s)

/-- The actual flat evaluator supplies the indexed step premise. -/
theorem execution_certificate (checked : Checked raw) :
    Execution.Certificate (eval checked) (unit (target checked.program)) Eq where
  step c s hrep i := by
    subst c
    exact ⟨unit (target checked.program) i s,
      by simp [eval, checked.select_eq, lift], rfl⟩

theorem terminal_certificate (checked : Checked raw) :
    Execution.TerminalCertificate (checkTerminal checked) (unit (target checked.program)) Eq :=
  .of_ranked_demand checked.certificate (by
    intro c s hrep hc
    subst c
    simpa [checkTerminal, checked.completion_eq, lift] using hc)

/-- A completed result from this checked reference program is its least endpoint. -/
theorem completed_least (checked : Checked raw) (word : List (Fin n)) (seed result : raw.State)
    (hc : Execution.complete (eval checked) (checkTerminal checked) word seed =
      ok (.completed result)) :
    LeastCommonFixed (unit (target checked.program)) seed result := by
  obtain ⟨hrep, least⟩ := (execution_certificate checked).complete_sound
    (terminal_certificate checked) (checked.certificate.barrier (demand_monotone checked.program))
    word (fun s _ i => le_unit (target checked.program) i s) rfl hc
  exact hrep ▸ least

/-- Unconfirmed execution retains the exact represented prefix. -/
theorem unconfirmed_progress (checked : Checked raw) (word : List (Fin n))
    (seed result : raw.State)
    (hc : Execution.complete (eval checked) (checkTerminal checked) word seed =
      ok (.unconfirmed result)) :
    result = stepWord (unit (target checked.program)) word seed :=
  (execution_certificate checked).unconfirmed_represents word rfl hc

end Envelope.RankedReference

/-- info: 'Envelope.RankedReference.execution_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.RankedReference.execution_certificate

/-- info: 'Envelope.RankedReference.terminal_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.RankedReference.terminal_certificate

/-- info: 'Envelope.RankedReference.completed_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.RankedReference.completed_least

/-- info: 'Envelope.RankedReference.unconfirmed_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.RankedReference.unconfirmed_progress

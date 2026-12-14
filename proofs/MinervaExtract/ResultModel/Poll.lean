import ResultModel.State

namespace MinervaExtract.ResultModel.Poll

open Aeneas Aeneas.Std Result

/-- State includes retained inputs, pending work, and returned storage. -/
structure Machine (S Stop Label : Type) where
  classify : S → Option Stop
  step : S → Result (Label × S)

structure Checkpoint (S Stop Label : Type) where
  state : S
  status : Option Stop
  trace : List Label

variable {S Stop Label : Type}

def Checkpoint.prepend (label : Label) (out : Checkpoint S Stop Label) :
    Checkpoint S Stop Label := { out with trace := label :: out.trace }

/-- Classification is stable and independent of invocation fuel. Traces are ghost data. -/
def run (machine : Machine S Stop Label) : Nat → S → Result (Checkpoint S Stop Label)
  | fuel, state =>
    match machine.classify state with
    | some stop => ok ⟨state, some stop, []⟩
    | none => match fuel with
      | 0 => ok ⟨state, none, []⟩
      | fuel + 1 => do
        let (label, next) ← machine.step state
        let out ← run machine fuel next
        ok (out.prepend label)

theorem run_zero (machine : Machine S Stop Label) (state : S) :
    run machine 0 state = ok ⟨state, machine.classify state, []⟩ := by
  cases h : machine.classify state <;> simp [run, h]

theorem run_stopped (machine : Machine S Stop Label) (state : S) (stop : Stop)
    (stopped : machine.classify state = some stop) (fuel : Nat) :
    run machine fuel state = ok ⟨state, some stop, []⟩ := by
  cases fuel <;> simp [run, stopped]

/-- The first call's full state feeds the second; outer failures keep their meaning. -/
def resume (machine : Machine S Stop Label) (fuel : Nat)
    (first : Checkpoint S Stop Label) : Result (Checkpoint S Stop Label) := do
  let second ← run machine fuel first.state
  ok { second with trace := first.trace ++ second.trace }

theorem run_add (machine : Machine S Stop Label) (first second : Nat) (state : S) :
    run machine (first + second) state = (do
      let out ← run machine first state
      resume machine second out) := by
  induction first generalizing state with
  | zero =>
    simp only [Nat.zero_add, run_zero, bind_tc_ok, resume, List.nil_append]
    cases run machine second state <;> rfl
  | succ first ih =>
    cases stopped : machine.classify state with
    | some stop => simp [run_stopped machine state stop stopped, resume]
    | none =>
      simp only [Nat.succ_add, run, stopped]
      cases step : machine.step state with
      | fail _ => rfl
      | div => rfl
      | ok pair =>
        rcases pair with ⟨label, next⟩
        simp only [bind_tc_ok, ih, resume, bind_assoc]
        cases firstRun : run machine first next with
        | fail _ => rfl
        | div => rfl
        | ok out =>
          simp only [bind_tc_ok, Checkpoint.prepend]
          cases run machine second out.state <;> rfl

/-- A bounded local return and invariant preservation suffice for each invocation. -/
theorem run_total (machine : Machine S Stop Label) (Inv : S → Prop)
    (stepTotal : ∀ state, Inv state → machine.classify state = none →
      ∃ label next, machine.step state = ok (label, next) ∧ Inv next)
    (fuel : Nat) (state : S) (valid : Inv state) :
    ∃ out, run machine fuel state = ok out ∧ Inv out.state ∧
      out.status = machine.classify out.state ∧ out.trace.length ≤ fuel ∧
      (out.status = none → out.trace.length = fuel) := by
  induction fuel generalizing state with
  | zero => exact ⟨⟨state, machine.classify state, []⟩, run_zero _ _, valid, rfl,
      Nat.le_refl _, fun _ => rfl⟩
  | succ fuel ih =>
    cases stopped : machine.classify state with
    | some stop =>
      exact ⟨⟨state, some stop, []⟩, run_stopped _ _ _ stopped _, valid, stopped.symm,
        Nat.zero_le _, by simp⟩
    | none =>
      obtain ⟨label, next, step, nextValid⟩ := stepTotal state valid stopped
      obtain ⟨out, returned, finalValid, status, bound, paused⟩ := ih next nextValid
      refine ⟨out.prepend label, ?_, finalValid, status, Nat.succ_le_succ bound, ?_⟩
      · simp [run, stopped, step, returned]
      · intro h
        exact congrArg Nat.succ (paused h)

theorem run_returned (machine : Machine S Stop Label) (fuel : Nat) (state : S)
    (out : Checkpoint S Stop Label) (returned : run machine fuel state = ok out) :
    out.status = machine.classify out.state ∧ out.trace.length ≤ fuel ∧
      (out.status = none → out.trace.length = fuel) := by
  induction fuel generalizing state out with
  | zero =>
    rw [run_zero] at returned
    cases Result.ok.inj returned
    exact ⟨rfl, Nat.le_refl _, fun _ => rfl⟩
  | succ fuel ih =>
    cases stopped : machine.classify state with
    | some stop =>
      rw [run_stopped machine state stop stopped] at returned
      cases Result.ok.inj returned
      exact ⟨stopped.symm, Nat.zero_le _, by simp⟩
    | none =>
      simp only [run, stopped] at returned
      cases step : machine.step state with
      | fail _ => simp [step] at returned
      | div => simp [step] at returned
      | ok pair =>
        rcases pair with ⟨label, next⟩
        simp only [step, bind_tc_ok] at returned
        cases call : run machine fuel next with
        | fail _ => simp [call] at returned
        | div => simp [call] at returned
        | ok tail =>
          simp only [call, bind_tc_ok, Result.ok.injEq] at returned
          subst out
          obtain ⟨status, bound, paused⟩ := ih next tail call
          exact ⟨status, Nat.succ_le_succ bound, fun h => congrArg Nat.succ (paused h)⟩

theorem run_classifies (machine : Machine S Stop Label) (fuel : Nat) (state : S)
    (out : Checkpoint S Stop Label) (returned : run machine fuel state = ok out) :
    out.status = machine.classify out.state := by
  induction fuel generalizing state out with
  | zero =>
    rw [run_zero] at returned
    cases Result.ok.inj returned
    rfl
  | succ fuel ih =>
    cases stopped : machine.classify state with
    | some stop =>
      rw [run_stopped machine state stop stopped] at returned
      cases Result.ok.inj returned
      exact stopped.symm
    | none =>
      simp only [run, stopped] at returned
      cases step : machine.step state with
      | fail _ => simp [step] at returned
      | div => simp [step] at returned
      | ok pair =>
        rcases pair with ⟨label, next⟩
        simp only [step, bind_tc_ok] at returned
        cases call : run machine fuel next with
        | fail _ => simp [call] at returned
        | div => simp [call] at returned
        | ok tail =>
          simp only [call, bind_tc_ok, Result.ok.injEq] at returned
          subst out
          exact ih next tail call

theorem run_extend (machine : Machine S Stop Label) (fuel extra : Nat) (state : S)
    (out : Checkpoint S Stop Label) (stop : Stop)
    (returned : run machine fuel state = ok out) (stopped : out.status = some stop) :
    run machine (fuel + extra) state = ok out := by
  have classified : machine.classify out.state = some stop :=
    (run_classifies machine fuel state out returned).symm.trans stopped
  rw [run_add, returned]
  simp only [bind_tc_ok, resume, run_stopped machine out.state stop classified, List.append_nil]
  cases out
  cases stopped
  rfl

/-- Successful exhaustion requires progress of all work and excludes refusing stops. -/
theorem run_exhausts (machine : Machine S Stop Label) (Inv : S → Prop)
    (Success : Stop → Prop) (relation : S → S → Prop) (wellFounded : WellFounded relation)
    (stepTotal : ∀ state, Inv state → machine.classify state = none →
      ∃ label next, machine.step state = ok (label, next) ∧ Inv next ∧ relation next state)
    (stopSuccess : ∀ state stop, Inv state → machine.classify state = some stop → Success stop)
    (state : S) (valid : Inv state) :
    ∃ fuel out stop, run machine fuel state = ok out ∧ out.status = some stop ∧
      Inv out.state ∧ Success stop ∧
      ∀ extra, run machine (fuel + extra) state = ok out := by
  induction state using wellFounded.induction with
  | h state ih =>
    cases stopped : machine.classify state with
    | some stop =>
      refine ⟨0, ⟨state, some stop, []⟩, stop, run_stopped _ _ _ stopped _, rfl,
        valid, stopSuccess state stop valid stopped, ?_⟩
      intro extra
      exact run_stopped _ _ _ stopped _
    | none =>
      obtain ⟨label, next, step, nextValid, smaller⟩ := stepTotal state valid stopped
      obtain ⟨fuel, out, stop, returned, status, finalValid, success, _⟩ := ih next smaller nextValid
      have call : run machine (fuel + 1) state = ok (out.prepend label) := by
        simp [run, stopped, step, returned]
      exact ⟨fuel + 1, out.prepend label, stop, call, status, finalValid, success,
        fun extra => run_extend machine _ extra state _ stop call status⟩

end MinervaExtract.ResultModel.Poll

/-- info: 'MinervaExtract.ResultModel.Poll.Machine' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Poll.Machine

/-- info: 'MinervaExtract.ResultModel.Poll.Checkpoint' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Poll.Checkpoint

/-- info: 'MinervaExtract.ResultModel.Poll.Checkpoint.prepend' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Poll.Checkpoint.prepend

/-- info: 'MinervaExtract.ResultModel.Poll.run' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Poll.run

/-- info: 'MinervaExtract.ResultModel.Poll.run_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Poll.run_zero

/-- info: 'MinervaExtract.ResultModel.Poll.run_stopped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Poll.run_stopped

/-- info: 'MinervaExtract.ResultModel.Poll.resume' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Poll.resume

/-- info: 'MinervaExtract.ResultModel.Poll.run_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Poll.run_add

/-- info: 'MinervaExtract.ResultModel.Poll.run_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Poll.run_total

/-- info: 'MinervaExtract.ResultModel.Poll.run_classifies' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Poll.run_classifies

/-- info: 'MinervaExtract.ResultModel.Poll.run_extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Poll.run_extend

/-- info: 'MinervaExtract.ResultModel.Poll.run_exhausts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Poll.run_exhausts

/-- info: 'MinervaExtract.ResultModel.Poll.run_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Poll.run_returned

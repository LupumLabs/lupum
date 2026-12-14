import ResultModel.StateRetainedMap
import Mathlib.Logic.Equiv.Defs

/-! Typed response schedules retain the producer occurrence and its actual return. -/

namespace Minerva.Verification.ResultTransport

open Aeneas Aeneas.Std Result
open MinervaExtract.ResultModel

variable {P P' P'' A E S : Type}

/-- A child response exists only at the actual successful producer fibre. -/
def Tail (C : A → S → Type) : State.Computation A E S → Type
  | .ok (.Ok a, state) => C a state
  | _ => Unit

/-- Every stopping producer has one stop marker and no child response. -/
abbrev Schedule (runP : P → State.Computation A E S) (C : P → A → S → Type) :=
  Σ p : P, Tail (C p) (runP p)

/-- Local response bijections preserve every producer channel and its exact state. -/
structure ResponseTransport (runP : P → State.Computation A E S)
    (runP' : P' → State.Computation A E S)
    (C : P → A → S → Type) (C' : P' → A → S → Type) where
  producer : P ≃ P'
  producer_run : ∀ p, runP' (producer p) = runP p
  child : ∀ p a state, C p a state ≃ C' (producer p) a state

/-- Lift child response bijections through the producer's exact result channel. -/
def tailEquiv {C D : A → S → Type}
    (child : ∀ a state, C a state ≃ D a state) (result : State.Computation A E S) :
    Tail C result ≃ Tail D result :=
  match result with
  | .ok (.Ok a, state) => child a state
  | .ok (.Err _, _) => Equiv.refl Unit
  | .fail _ => Equiv.refl Unit
  | .div => Equiv.refl Unit

private theorem tailEquiv_refl (C : A → S → Type) (result : State.Computation A E S) :
    tailEquiv (fun a state => Equiv.refl (C a state)) result = Equiv.refl (Tail C result) := by
  cases result with
  | fail _ | div => rfl
  | ok pair => rcases pair with ⟨row, state⟩; cases row <;> rfl

private theorem tailEquiv_comp_cast {C D H : A → S → Type}
    (first : ∀ a state, C a state ≃ D a state)
    (second : ∀ a state, D a state ≃ H a state)
    {result middle last : State.Computation A E S}
    (left : middle = result) (right : last = middle) (response : Tail C result) :
    (Equiv.cast (congrArg (Tail H) (right.trans left).symm))
      (tailEquiv (fun a state => (first a state).trans (second a state)) result response) =
    (Equiv.cast (congrArg (Tail H) right.symm))
      (tailEquiv second middle ((Equiv.cast (congrArg (Tail D) left.symm))
        (tailEquiv first result response))) := by
  cases left
  cases right
  cases result with
  | fail _ | div => rfl
  | ok pair => rcases pair with ⟨row, state⟩; cases row <;> rfl

namespace ResponseTransport

variable {runP : P → State.Computation A E S} {runP' : P' → State.Computation A E S}
  {runP'' : P'' → State.Computation A E S}
  {C : P → A → S → Type} {C' : P' → A → S → Type} {C'' : P'' → A → S → Type}

/-- Assemble the schedule bijection from the local producer and child bijections. -/
def scheduleEquiv (transport : ResponseTransport runP runP' C C') :
    Schedule runP C ≃ Schedule runP' C' :=
  Equiv.sigmaCongr transport.producer fun p =>
    (tailEquiv (transport.child p) (runP p)).trans
      (Equiv.cast (congrArg (Tail (C' (transport.producer p))) (transport.producer_run p).symm))

theorem schedule_symm_apply_apply (transport : ResponseTransport runP runP' C C')
    (schedule : Schedule runP C) :
    transport.scheduleEquiv.symm (transport.scheduleEquiv schedule) = schedule :=
  transport.scheduleEquiv.symm_apply_apply schedule

theorem schedule_apply_symm_apply (transport : ResponseTransport runP runP' C C')
    (schedule : Schedule runP' C') :
    transport.scheduleEquiv (transport.scheduleEquiv.symm schedule) = schedule :=
  transport.scheduleEquiv.apply_symm_apply schedule

/-- Identity evidence accepts every schedule of the declared domain. -/
def refl (runP : P → State.Computation A E S) (C : P → A → S → Type) :
    ResponseTransport runP runP C C where
  producer := Equiv.refl P
  producer_run := fun _ => rfl
  child := fun p a state => Equiv.refl (C p a state)

/-- Composition retains the actual intermediate response occurrence. -/
def trans (first : ResponseTransport runP runP' C C')
    (second : ResponseTransport runP' runP'' C' C'') :
    ResponseTransport runP runP'' C C'' where
  producer := first.producer.trans second.producer
  producer_run := fun p => (second.producer_run (first.producer p)).trans (first.producer_run p)
  child := fun p a state => (first.child p a state).trans (second.child (first.producer p) a state)

theorem scheduleEquiv_refl (runP : P → State.Computation A E S) (C : P → A → S → Type) :
    (refl runP C).scheduleEquiv = Equiv.refl (Schedule runP C) := by
  apply Equiv.ext
  rintro ⟨p, response⟩
  simp [scheduleEquiv, refl, Equiv.sigmaCongr, Equiv.sigmaCongrRight,
    Equiv.sigmaCongrLeft, tailEquiv_refl]
  rfl

theorem scheduleEquiv_trans (first : ResponseTransport runP runP' C C')
    (second : ResponseTransport runP' runP'' C' C'') :
    (first.trans second).scheduleEquiv = first.scheduleEquiv.trans second.scheduleEquiv := by
  apply Equiv.ext
  rintro ⟨p, response⟩
  exact congrArg (fun response =>
    (⟨second.producer (first.producer p), response⟩ : Schedule runP'' C''))
    (tailEquiv_comp_cast (first.child p) (second.child (first.producer p))
      (first.producer_run p) (second.producer_run (first.producer p)) response)

end ResponseTransport

end Minerva.Verification.ResultTransport

/-- info: 'Minerva.Verification.ResultTransport.Tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.Tail

/-- info: 'Minerva.Verification.ResultTransport.Schedule' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.Schedule

/-- info: 'Minerva.Verification.ResultTransport.ResponseTransport' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.ResponseTransport

/-- info: 'Minerva.Verification.ResultTransport.tailEquiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.tailEquiv

/-- info: 'Minerva.Verification.ResultTransport.ResponseTransport.scheduleEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.ResponseTransport.scheduleEquiv

/-- info: 'Minerva.Verification.ResultTransport.ResponseTransport.schedule_symm_apply_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.ResponseTransport.schedule_symm_apply_apply

/-- info: 'Minerva.Verification.ResultTransport.ResponseTransport.schedule_apply_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.ResponseTransport.schedule_apply_symm_apply

/-- info: 'Minerva.Verification.ResultTransport.ResponseTransport.refl' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.ResponseTransport.refl

/-- info: 'Minerva.Verification.ResultTransport.ResponseTransport.trans' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.ResponseTransport.trans

/-- info: 'Minerva.Verification.ResultTransport.ResponseTransport.scheduleEquiv_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.ResponseTransport.scheduleEquiv_refl

/-- info: 'Minerva.Verification.ResultTransport.ResponseTransport.scheduleEquiv_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.ResponseTransport.scheduleEquiv_trans

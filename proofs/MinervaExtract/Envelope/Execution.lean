/- Generated evaluations and mathematical actions are indexed together..

A certificate proves successful generated evaluation and preservation of a named
representation relation for every represented state. It lifts to finite words and
infinite *executed* traces. Source normal-return adequacy and source liveness remain
separate obligations. No certificate is constructed from artifact identity alone.
-/
import Envelope.Certified

open Aeneas Aeneas.Std Result
open MinervaOrder.FairClosure MinervaOrder.SignedEnvelope MinervaOrder.UnitEnvelope

namespace Envelope.Execution

/-- The exact generated evaluator, action family, and representation are type indices.
The relation is required at every step, not merely for an initial encoding. -/
structure Certificate {ι C S : Type*} (eval : ι → C → Result C)
    (actions : ι → S → S) (rep : C → S → Prop) : Prop where
  step : ∀ c s, rep c s → ∀ i, ∃ c', eval i c = ok c' ∧ rep c' (actions i s)

/-- Execute a finite word using the selected generated evaluator at every step. -/
def trace {ι C : Type*} (eval : ι → C → Result C) : List ι → C → Result C
  | [], c => ok c
  | i :: w, c => do
      let c' ← eval i c
      trace eval w c'

/-- Composition reuses the output representation as the next input contract. -/
theorem Certificate.trace {ι C S : Type*} {eval : ι → C → Result C}
    {actions : ι → S → S} {rep : C → S → Prop} (cert : Certificate eval actions rep)
    (w : List ι) {c : C} {s : S} (hc : rep c s) :
    ∃ c', trace eval w c = ok c' ∧ rep c' (stepWord actions w s) := by
  induction w generalizing c s with
  | nil => exact ⟨c, rfl, hc⟩
  | cons i w ih =>
    obtain ⟨c', he, hr⟩ := cert.step c s hc i
    obtain ⟨c'', ht, hrep⟩ := ih hr
    exact ⟨c'', by simp only [Envelope.Execution.trace, he, bind_tc_ok, ht], hrep⟩

/-- An executed trace records actual successful generated calls. -/
def Executed {ι C : Type*} (eval : ι → C → Result C) (schedule : ℕ → ι)
    (states : ℕ → C) : Prop := ∀ t, eval (schedule t) (states t) = ok (states (t + 1))

/-- Every prefix of an executed trace denotes the corresponding mathematical run. -/
theorem Certificate.run {ι C S : Type*} {eval : ι → C → Result C}
    {actions : ι → S → S} {rep : C → S → Prop} (cert : Certificate eval actions rep)
    {schedule : ℕ → ι} {states : ℕ → C} {s : S}
    (hstart : rep (states 0) s) (hexec : Executed eval schedule states) :
    ∀ t, rep (states t) (run actions s schedule t) := by
  intro t
  induction t with
  | zero => exact hstart
  | succ t ih =>
    obtain ⟨c', he, hr⟩ := cert.step _ _ ih (schedule t)
    have hc : c' = states (t + 1) := by simpa [hexec t] using he.symm
    simpa [hc, run_succ] using hr

/-- Mathematical least closure transfers to observations of every fair executed trace.
Representation need not be injective: unobserved concrete state need not stabilize. -/
theorem Certificate.leastClosure {ι C S : Type*} [PartialOrder S]
    {eval : ι → C → Result C} {actions : ι → S → S} {rep : C → S → Prop}
    (cert : Certificate eval actions rep) {s : S} (hclose : LeastClosure actions s)
    {schedule : ℕ → ι} {states : ℕ → C} (hstart : rep (states 0) s)
    (hexec : Executed eval schedule states) (hfair : Fair schedule) :
    ∃ p, LeastCommonFixed actions s p ∧ ∃ T, ∀ t, T ≤ t → rep (states t) p := by
  obtain ⟨p, hp, hs⟩ := hclose
  obtain ⟨T, hT⟩ := hs schedule hfair
  exact ⟨p, hp, T, fun t ht => hT t ht ▸ cert.run hstart hexec t⟩

/-- Unit execution and operational containment form one indexed credential. A jump
or whole-vector evaluator must prove equality to these actions to inhabit it. -/
structure UnitProgram {n : ℕ} {C : Type*} {h : Fin n → ℕ}
    (eval : Fin n → C → Result C) (F : Net h) (rep : C → Box h → Prop)
    (E : Envelope (Fin n)) : Prop where
  execution : Certificate eval (unit F) rep
  envelope : OperationalCertificate E F

/-- Acceptance is used only after the evaluator-to-unit-action correspondence is supplied. -/
theorem UnitProgram.admitted {n : ℕ} {C : Type*} {h : Fin n → ℕ}
    {eval : Fin n → C → Result C} {F : Net h} {rep : C → Box h → Prop}
    {E : Env} (hE : WF n E) (hb : minerva.metis.envelope.SignedEnvelope.admits E = ok true)
    (program : UnitProgram eval F rep (envelopeOf E hE)) {s : Box h}
    {schedule : ℕ → Fin n} {states : ℕ → C} (hstart : rep (states 0) s)
    (hexec : Executed eval schedule states) (hfair : Fair schedule) :
    ∃ p, LeastCommonFixed (unit F) s p ∧ ∃ T, ∀ t, T ≤ t → rep (states t) p :=
  program.execution.leastClosure (Certified.admits_operational hE hb program.envelope s)
    hstart hexec hfair

/-- Whole-target calls have their own certificate family. Action indices need not
coincide with state coordinates; each call may update several coordinates. -/
structure WholeProgram {n : ℕ} {ι C : Type*} {h : Fin n → ℕ}
    (eval : ι → C → Result C) (targets : ι → Net h) (rep : C → Box h → Prop)
    (E : Envelope (Fin n)) : Prop where
  execution : Certificate eval targets rep
  envelopes : ∀ i, RawCertificate E (targets i)

/-- The stricter generated monotonicity decision certifies whole-target families.
Unit admission alone is deliberately insufficient for this interface. -/
theorem WholeProgram.leastClosure {n : ℕ} {ι C : Type*} [Fintype ι] [Nonempty ι]
    {h : Fin n → ℕ} {eval : ι → C → Result C} {targets : ι → Net h}
    {rep : C → Box h → Prop} {E : Env} (hE : WF n E)
    (hb : minerva.metis.envelope.SignedEnvelope.is_monotone E = ok true)
    (program : WholeProgram eval targets rep (envelopeOf E hE)) (s : Box h) :
    LeastClosure targets s := by
  obtain ⟨b, he, hm⟩ := is_monotone_eq hE
  have ht : b = true := ok.inj (he.symm.trans hb)
  apply leastClosure_of_monotone s (fun i => (program.envelopes i).inflationary)
  intro k x y hxy i
  apply fullMono (F := targets k) (i := i) _ hxy
  intro j ha
  exact hm.mp ht j.val i.val ((envelopeOf_neg E hE j i).mp
    ((program.envelopes k).covers j i (-1) ha))

/-- Whole-target acceptance transfers through the same executed-trace boundary. -/
theorem WholeProgram.admitted {n : ℕ} {ι C : Type*} [Fintype ι] [Nonempty ι]
    {h : Fin n → ℕ} {eval : ι → C → Result C} {targets : ι → Net h}
    {rep : C → Box h → Prop} {E : Env} (hE : WF n E)
    (hb : minerva.metis.envelope.SignedEnvelope.is_monotone E = ok true)
    (program : WholeProgram eval targets rep (envelopeOf E hE)) {s : Box h}
    {schedule : ℕ → ι} {states : ℕ → C} (hstart : rep (states 0) s)
    (hexec : Executed eval schedule states) (hfair : Fair schedule) :
    ∃ p, LeastCommonFixed targets s p ∧ ∃ T, ∀ t, T ≤ t → rep (states t) p :=
  program.execution.leastClosure (program.leastClosure hE hb s) hstart hexec hfair

/-- info: 'Envelope.Execution.Certificate.trace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Envelope.Execution.Certificate.trace

/-- info: 'Envelope.Execution.Certificate.run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Envelope.Execution.Certificate.run

/-- info: 'Envelope.Execution.Certificate.leastClosure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Envelope.Execution.Certificate.leastClosure

/-- info: 'Envelope.Execution.UnitProgram.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Execution.UnitProgram.admitted

/-- info: 'Envelope.Execution.WholeProgram.leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Execution.WholeProgram.leastClosure

/-- info: 'Envelope.Execution.WholeProgram.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Execution.WholeProgram.admitted

end Envelope.Execution

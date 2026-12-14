import Envelope.Execution
import MinervaOrder.RankedProgram

/-!
# Checked finite completion

Successful evaluation and terminal checking name the same representation and
actions. A failed check or an unfinished trace supplies no completion evidence.
No fairness, finite carrier, or injective representation is required.
-/

namespace Envelope.Execution

open Aeneas Aeneas.Std Result
open MinervaOrder.FairClosure MinervaOrder.SignedEnvelope

/-- Acceptance establishes terminality for every state represented by the result. -/
structure TerminalCertificate {ι C S : Type*} (check : C → Result Bool)
    (actions : ι → S → S) (rep : C → S → Prop) : Prop where
  sound : ∀ c s, rep c s → check c = ok true → CommonFixed actions s

variable {ι C S : Type*} {eval : ι → C → Result C}
  {actions : ι → S → S} {rep : C → S → Prop} {check : C → Result Bool}

/-- A successful terminal check classifies the returned state; both outcomes retain it. -/
inductive CompletionResult (C : Type*) where
  | unconfirmed : C → CompletionResult C
  | completed : C → CompletionResult C

/-- A negative check retains progress without deciding nonterminality.
Evaluation and checking failures propagate. -/
def complete (eval : ι → C → Result C) (check : C → Result Bool)
    (w : List ι) (c : C) : Result (CompletionResult C) :=
  match Execution.trace eval w c with
  | fail e => fail e
  | div => div
  | ok result =>
    match check result with
    | fail e => fail e
    | div => div
    | ok accepted => ok (if accepted then .completed result else .unconfirmed result)

theorem complete_eq_completed_iff (w : List ι) (c c' : C) :
    complete eval check w c = ok (.completed c') ↔
      Execution.trace eval w c = ok c' ∧ check c' = ok true := by
  cases ht : Execution.trace eval w c with
  | fail e => simp [complete, ht]
  | div => simp [complete, ht]
  | ok result =>
    by_cases he : result = c'
    · subst c'
      cases hc : check result with
      | fail e => simp [complete, ht, hc]
      | div => simp [complete, ht, hc]
      | ok accepted => cases accepted <;> simp [complete, ht, hc]
    · cases hc : check result with
      | fail e => simp [complete, ht, hc, he]
      | div => simp [complete, ht, hc, he]
      | ok accepted => cases accepted <;> simp [complete, ht, hc, he]

theorem complete_eq_unconfirmed_iff (w : List ι) (c c' : C) :
    complete eval check w c = ok (.unconfirmed c') ↔
      Execution.trace eval w c = ok c' ∧ check c' = ok false := by
  cases ht : Execution.trace eval w c with
  | fail e => simp [complete, ht]
  | div => simp [complete, ht]
  | ok result =>
    by_cases he : result = c'
    · subst c'
      cases hc : check result with
      | fail e => simp [complete, ht, hc]
      | div => simp [complete, ht, hc]
      | ok accepted => cases accepted <;> simp [complete, ht, hc]
    · cases hc : check result with
      | fail e => simp [complete, ht, hc, he]
      | div => simp [complete, ht, hc, he]
      | ok accepted => cases accepted <;> simp [complete, ht, hc, he]

/-- The supplied successful result is the one obtained by the certified word. -/
theorem Certificate.trace_represents (cert : Certificate eval actions rep)
    (w : List ι) {c c' : C} {s : S} (hstart : rep c s)
    (hexec : Execution.trace eval w c = ok c') : rep c' (stepWord actions w s) := by
  obtain ⟨result, hresult, hrep⟩ := cert.trace w hstart
  have heq : result = c' := ok.inj (hresult.symm.trans hexec)
  exact heq ▸ hrep

/-- A conservative check can withhold completion without losing represented progress. -/
theorem Certificate.unconfirmed_represents (cert : Certificate eval actions rep)
    (w : List ι) {c c' : C} {s : S} (hstart : rep c s)
    (hc : complete eval check w c = ok (.unconfirmed c')) :
    rep c' (stepWord actions w s) :=
  cert.trace_represents w hstart ((complete_eq_unconfirmed_iff w c c').mp hc).1

theorem Certificate.observed_completion [PartialOrder S]
    (cert : Certificate eval actions rep) (terminal : TerminalCertificate check actions rep)
    (barrier : Barrier actions) (w : List ι) {c c' : C} {s : S}
    (hinfl : InflationaryOn actions s) (hstart : rep c s)
    (hexec : Execution.trace eval w c = ok c') (hterminal : check c' = ok true) :
    rep c' (stepWord actions w s) ∧
      LeastCommonFixed actions s (stepWord actions w s) := by
  have hrep := cert.trace_represents w hstart hexec
  exact ⟨hrep, barrier.observed_completion hinfl ⟨w, rfl⟩
    (terminal.sound _ _ hrep hterminal)⟩

theorem Certificate.complete_sound [PartialOrder S]
    (cert : Certificate eval actions rep) (terminal : TerminalCertificate check actions rep)
    (barrier : Barrier actions) (w : List ι) {c c' : C} {s : S}
    (hinfl : InflationaryOn actions s) (hstart : rep c s)
    (hc : complete eval check w c = ok (.completed c')) :
    rep c' (stepWord actions w s) ∧
      LeastCommonFixed actions s (stepWord actions w s) := by
  obtain ⟨hexec, hterminal⟩ := (complete_eq_completed_iff w c c').mp hc
  exact cert.observed_completion terminal barrier w hinfl hstart hexec hterminal

variable {h : ι → ℕ} [DecidableEq ι] {F d : Net h} {rank : ι → ℕ}
  {boxRep : C → Box h → Prop}

/-- Ranked descent makes absence of deficits a sound terminal observation.
Checking this fact needs neither demand monotonicity nor a scheduling premise. -/
theorem TerminalCertificate.of_ranked_demand
    (ranked : MinervaOrder.RankedDemand.Certificate F d rank)
    (hcheck : ∀ c s, boxRep c s → check c = ok true → d s ≤ s) :
    TerminalCertificate check (unit F) boxRep where
  sound c s hrep hc := (commonFixed_unit_iff ranked.inflationary s).mpr
    ((ranked.fixed_iff s).mpr (hcheck c s hrep hc))

theorem Certificate.ranked_completion (cert : Certificate eval (unit F) boxRep)
    (ranked : MinervaOrder.RankedDemand.Certificate F d rank) (hd : Monotone d)
    (hcheck : ∀ c s, boxRep c s → check c = ok true → d s ≤ s)
    (w : List ι) {c c' : C} {s : Box h} (hstart : boxRep c s)
    (hc : complete eval check w c = ok (.completed c')) :
    boxRep c' (stepWord (unit F) w s) ∧
      LeastCommonFixed (unit F) s (stepWord (unit F) w s) :=
  cert.complete_sound (.of_ranked_demand ranked hcheck) (ranked.barrier hd) w
    (fun x _ i => le_unit F i x) hstart hc

theorem Certificate.literal_completion (p : MinervaOrder.RankedProgram.Program ι)
    (hr : MinervaOrder.RankedProgram.Ranked p rank)
    (cert : Certificate eval (unit (MinervaOrder.RankedProgram.target p)) boxRep)
    (hcheck : ∀ c s, boxRep c s → check c = ok true →
      MinervaOrder.RankedProgram.demand p s ≤ s)
    (w : List ι) {c c' : C} {s : Box h} (hstart : boxRep c s)
    (hc : complete eval check w c = ok (.completed c')) :
    boxRep c' (stepWord (unit (MinervaOrder.RankedProgram.target p)) w s) ∧
      LeastCommonFixed (unit (MinervaOrder.RankedProgram.target p)) s
        (stepWord (unit (MinervaOrder.RankedProgram.target p)) w s) :=
  cert.ranked_completion (MinervaOrder.RankedProgram.certificate p hr)
    (MinervaOrder.RankedProgram.demand_monotone p) hcheck w hstart hc

end Envelope.Execution

/-- info: 'Envelope.Execution.complete_eq_completed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Execution.complete_eq_completed_iff

/-- info: 'Envelope.Execution.Certificate.trace_represents' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Envelope.Execution.Certificate.trace_represents

/-- info: 'Envelope.Execution.Certificate.observed_completion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Envelope.Execution.Certificate.observed_completion

/-- info: 'Envelope.Execution.Certificate.complete_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Execution.Certificate.complete_sound

/-- info: 'Envelope.Execution.TerminalCertificate.of_ranked_demand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Execution.TerminalCertificate.of_ranked_demand

/-- info: 'Envelope.Execution.Certificate.ranked_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Execution.Certificate.ranked_completion

/-- info: 'Envelope.Execution.Certificate.literal_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Execution.Certificate.literal_completion

/-- info: 'Envelope.Execution.complete_eq_unconfirmed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Execution.complete_eq_unconfirmed_iff

/-- info: 'Envelope.Execution.Certificate.unconfirmed_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Execution.Certificate.unconfirmed_represents

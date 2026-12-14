/- The shipped causal gate's whole-vector mutation, composed over finite fixed
input families. This proves advancement histories, not the buffer's selection
policy or deliverability of every proposed event. No source scheduler is assumed
fair by the generated model. -/
import Envelope.Execution
import Envelope.BoxEncoding
import VersionVector.Exchange
import MinervaOrder.JoinFamily
import MinervaOrder.EnvelopeExpr

open Aeneas Aeneas.Std Result
open MinervaOrder.FairClosure MinervaOrder.SignedEnvelope MinervaOrder.UnitEnvelope

namespace Envelope.CausalAdvance
open VersionVector
abbrev Vector := minerva.metis.version_vector.VersionVector
abbrev advance := minerva.metis.gate.causal.causal_advance_extraction_root

/-- Extraction keeps the caller's mutation and the selected merge root equal. -/
theorem advance_eq_merge (v : Vector) (sender : Key) (deps : Vector) :
    advance v sender deps =
      minerva.metis.version_vector.lattice.version_vector_merge_extraction_root v deps := rfl

/-- The concrete invariant is retained as well as the selected-coordinate observation. -/
def Represents {n : ℕ} {h : Fin n → ℕ} (keys : Fin n → Key) (v : Vector) (s : Box h) : Prop :=
  Wire.EncoderWellFormed v ∧ Certified.RepresentsBox keys v s

/-- The actual mutable-state return denotes the whole target and is reusable as input. -/
theorem advance_represents {n : ℕ} {h : Fin n → ℕ} (keys : Fin n → Key)
    {v deps : Vector} {s incoming : Box h} (hv : Represents keys v s)
    (hd : Represents keys deps incoming) (sender : Key) :
    ∃ r, advance v sender deps = ok r ∧ Represents keys r (joinTarget incoming s) := by
  rw [advance_eq_merge]
  have hs := Certified.merge_refines_joinTarget keys v deps s incoming hv.2 hd.2
  have hw := Wire.merge_preserves_wellFormed v deps hv.1 hd.1
  cases he : minerva.metis.version_vector.lattice.version_vector_merge_extraction_root v deps with
  | ok r => exact ⟨r, rfl, by simpa [he] using hw, by simpa [he] using hs⟩
  | fail e => simp [he] at hs
  | div => simp [he] at hs

/-- An arbitrary fixed finite family of event-dependency vectors. Sender is retained
at the exact caller boundary even though this mutation does not inspect it. -/
def evaluate {ι : Type*} (senders : ι → Key) (inputs : ι → Vector) (i : ι) (v : Vector) :
    Result Vector := advance v (senders i) (inputs i)

/-- Each repeated call preserves the same representation relation. -/
theorem execution_certificate {n : ℕ} {ι : Type*} {h : Fin n → ℕ}
    (keys : Fin n → Key) (senders : ι → Key) (inputs : ι → Vector) (incoming : ι → Box h)
    (hi : ∀ i, Represents keys (inputs i) (incoming i)) :
    Execution.Certificate (evaluate senders inputs) (fun i => joinTarget (incoming i))
      (Represents keys) :=
  ⟨fun _ _ hv i => advance_represents keys hv (hi i) (senders i)⟩

/-- The family has a derived diagonal envelope, with whole-target execution recorded. -/
theorem whole_program {n : ℕ} {ι : Type*} {h : Fin n → ℕ}
    (keys : Fin n → Key) (senders : ι → Key) (inputs : ι → Vector) (incoming : ι → Box h)
    (hi : ∀ i, Represents keys (inputs i) (incoming i)) :
    Execution.WholeProgram (evaluate senders inputs) (fun i => joinTarget (incoming i))
      (Represents keys) diagonalEnvelope :=
  by
  refine ⟨execution_certificate keys senders inputs incoming hi, ?_⟩
  intro i
  have cert := MinervaOrder.EnvelopeExpr.certificate
    (h := h) (fun j => MinervaOrder.EnvelopeExpr.Expr.constant ((incoming i).1 j))
  simpa only [MinervaOrder.EnvelopeExpr.constants_target,
    MinervaOrder.EnvelopeExpr.constants_infer] using cert

/-- Explicit encoding discharges the full-box premise and the collection invariant. -/
theorem encoded_represents {n : ℕ} {h : Fin n → ℕ} (keys : Fin n → Key)
    (injective : Function.Injective keys) (bound : ∀ i, h i < 2 ^ 64) (s : Box h) :
    Represents keys (BoxEncoding.encode keys bound s) s :=
  ⟨BoxEncoding.encode_wellFormed keys bound s,
    BoxEncoding.encode_represents keys injective bound s⟩

/-- Every finite encoded history evaluates successfully in the generated model and
matches the specified sequence of whole-target actions. No per-step premise is owed. -/
theorem encoded_trace {n : ℕ} {ι : Type*} {h : Fin n → ℕ} (keys : Fin n → Key)
    (injective : Function.Injective keys) (bound : ∀ i, h i < 2 ^ 64)
    (senders : ι → Key) (incoming : ι → Box h) (s : Box h) (w : List ι) :
    ∃ r, Execution.trace (evaluate senders (fun i => BoxEncoding.encode keys bound (incoming i)))
        w (BoxEncoding.encode keys bound s) = ok r ∧
      Represents keys r (stepWord (fun i => joinTarget (incoming i)) w s) :=
  (execution_certificate keys senders _ incoming (fun _ => encoded_represents keys injective bound _)).trace
    w (encoded_represents keys injective bound s)

/-- The inferred permissions are linked to a caller-supplied generated envelope.
The caller supplies permission inclusion, never the operation's dependency proof. -/
theorem encoded_admitted {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {h : Fin n → ℕ} (keys : Fin n → Key) (injective : Function.Injective keys)
    (bound : ∀ i, h i < 2 ^ 64) (senders : ι → Key) (incoming : ι → Box h)
    {E : Env} (hE : WF n E)
    (hb : minerva.metis.envelope.SignedEnvelope.is_monotone E = ok true)
    (hdiag : ∀ i, envelopeOf E hE i i 1) (s : Box h)
    {schedule : ℕ → ι} {states : ℕ → Vector}
    (hstart : states 0 = BoxEncoding.encode keys bound s)
    (hexec : Execution.Executed
      (evaluate senders (fun i => BoxEncoding.encode keys bound (incoming i))) schedule states)
    (hfair : Fair schedule) :
    ∃ p, LeastCommonFixed (fun i => joinTarget (incoming i)) s p ∧
      ∃ T, ∀ t, T ≤ t → Represents keys (states t) p := by
  have prog := whole_program keys senders _ incoming
    (fun _ => encoded_represents keys injective bound _)
  have linked : Execution.WholeProgram
      (evaluate senders (fun i => BoxEncoding.encode keys bound (incoming i)))
      (fun i => joinTarget (incoming i)) (Represents keys) (envelopeOf E hE) := by
    refine ⟨prog.execution, fun k => ⟨(prog.envelopes k).inflationary, ?_⟩⟩
    intro j i sign ha
    obtain ⟨rfl, rfl⟩ := (prog.envelopes k).covers j i sign ha
    exact hdiag j
  apply linked.admitted hE hb _ hexec hfair
  simpa [hstart] using encoded_represents keys injective bound s

section Canonical
open VersionVector.Exchange (Canon)
variable {ι : Type*}

/-- Canonical vectors give a stronger observation: equality of the whole returned state. -/
theorem canonical_certificate (senders : ι → Key) (inputs : ι → Canon) :
    Execution.Certificate (evaluate senders (fun i => (inputs i).1))
      (MinervaOrder.JoinFamily.action inputs) (fun v s => v = s.1) := by
  constructor
  intro v s hv i
  subst v
  refine ⟨(s ⊔ inputs i).1, ?_, rfl⟩
  exact (advance_eq_merge _ _ _).trans (Exchange.merge_eq_join s (inputs i))

/-- One covering word of actual generated caller evaluations reaches the least common
fixed point. Duplicates and any order are allowed; every input must be selected. -/
theorem covering_trace [Fintype ι] [Nonempty ι] (senders : ι → Key) (inputs : ι → Canon)
    (s : Canon) (w : List ι) (hw : Covers w) :
    Execution.trace (evaluate senders (fun i => (inputs i).1)) w s.1 =
      ok (MinervaOrder.JoinFamily.endpoint inputs s).1 := by
  obtain ⟨r, he, hr⟩ := (canonical_certificate senders inputs).trace w (c := s.1) (s := s) rfl
  rw [MinervaOrder.JoinFamily.word_eq_endpoint inputs w hw s] at hr
  simpa [hr] using he

/-- Every fair executed caller history stabilizes at the whole canonical least endpoint. -/
theorem fair_execution [Fintype ι] [Nonempty ι] (senders : ι → Key) (inputs : ι → Canon)
    (s : Canon) {schedule : ℕ → ι} {states : ℕ → Vector} (hstart : states 0 = s.1)
    (hexec : Execution.Executed (evaluate senders (fun i => (inputs i).1)) schedule states)
    (hfair : Fair schedule) :
    ∃ T, ∀ t, T ≤ t → states t = (MinervaOrder.JoinFamily.endpoint inputs s).1 := by
  obtain ⟨p, hp, T, hT⟩ := (canonical_certificate senders inputs).leastClosure
    (MinervaOrder.JoinFamily.leastClosure inputs s) hstart hexec hfair
  have he := hp.unique (MinervaOrder.JoinFamily.endpoint_least inputs s)
  exact ⟨T, fun t ht => he ▸ hT t ht⟩
end Canonical

/-- info: 'Envelope.CausalAdvance.advance_eq_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.CausalAdvance.advance_eq_merge

/-- info: 'Envelope.CausalAdvance.advance_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.CausalAdvance.advance_represents

/-- info: 'Envelope.CausalAdvance.execution_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.CausalAdvance.execution_certificate

/-- info: 'Envelope.CausalAdvance.whole_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.CausalAdvance.whole_program

/-- info: 'Envelope.CausalAdvance.encoded_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.CausalAdvance.encoded_represents

/-- info: 'Envelope.CausalAdvance.encoded_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.CausalAdvance.encoded_trace

/-- info: 'Envelope.CausalAdvance.encoded_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.CausalAdvance.encoded_admitted

/-- info: 'Envelope.CausalAdvance.canonical_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.CausalAdvance.canonical_certificate

/-- info: 'Envelope.CausalAdvance.covering_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.CausalAdvance.covering_trace

/-- info: 'Envelope.CausalAdvance.fair_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.CausalAdvance.fair_execution

end Envelope.CausalAdvance

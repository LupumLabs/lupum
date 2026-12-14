/- The envelope law at the generated decision (S834 and intake).

   `MinervaOrder.SignedEnvelope` proves the exact law: on active stations, every
   inflationary realization of an envelope is fork-free from every seed under unit updates
   exactly when the envelope is safe, and a safe envelope's realizations reach their least
   fixed points on every fair schedule; the inhibited-station carrier realizes every unsafe
   envelope and forks. `Envelope.Proofs` proves that the generated `admits` decides safety
   of the denoted envelope, that the generated `refusal` names an offending pair exactly
   when it refuses, and that the generated `is_monotone` decides the absence of negative
   arcs. This module composes the two: acceptance by the shipped decision is a statement
   about every inflationary network on every positive height inside the declared envelope,
   and a refusal is a carrier. The claims are relative to translation adequacy only. -/
import Envelope.Proofs

open Aeneas Aeneas.Std Result
open minerva
open MinervaOrder.SignedEnvelope
open MinervaOrder.FairClosure

namespace Envelope.Admission

/-- A well-formed envelope has a positive station count, so `Fin n` is nonempty. -/
theorem nonempty_of_wf {n : ℕ} {E : Env} (hE : WF n E) : Nonempty (Fin n) :=
  ⟨⟨0, hE.pos⟩⟩

/-- Acceptance by the shipped `admits` excludes forks: every inflationary network on any
heights whose raw arcs lie inside the denoted envelope is fork-free from every seed under
unit updates. -/
theorem admits_forkFree {n : ℕ} {E : Env} (hE : WF n E)
    (hb : minerva.metis.envelope.SignedEnvelope.admits E = ok true) (h : Fin n → ℕ) (F : Net h)
    (hF : Inflationary F) (hR : Realizes (envelopeOf E hE) F) (s : Box h) : ¬Fork F s := by
  haveI := nonempty_of_wf hE
  obtain ⟨b, hb', hsafe⟩ := admits_eq hE
  have hbt : b = true := ok.inj (hb'.symm.trans hb)
  exact not_fork_of_safe hF (hsafe.mp hbt) hR s

/-- Acceptance by the shipped `admits` gives least closure: every seed reaches the least
fixed point above it on every fair schedule of unit actions. -/
theorem admits_leastClosure {n : ℕ} {E : Env} (hE : WF n E)
    (hb : minerva.metis.envelope.SignedEnvelope.admits E = ok true) (h : Fin n → ℕ) (F : Net h)
    (hF : Inflationary F) (hR : Realizes (envelopeOf E hE) F) (s : Box h) :
    LeastClosure (unit F) s := by
  haveI := nonempty_of_wf hE
  obtain ⟨b, hb', hsafe⟩ := admits_eq hE
  have hbt : b = true := ok.inj (hb'.symm.trans hb)
  exact leastClosure_of_noCrossNegative (noCrossNegative_of_safe hF (hsafe.mp hbt) hR) s

/-- On active stations the shipped decision is exact: it answers `true` exactly when every
inflationary realization of the denoted envelope is fork-free from every seed. -/
theorem admits_iff_forkFree {n : ℕ} {E : Env} (hE : WF n E) (h : Fin n → ℕ) (hact : ∀ k, 0 < h k) :
    ∃ b : Bool, minerva.metis.envelope.SignedEnvelope.admits E = ok b ∧
      (b = true ↔ ∀ F : Net h, Inflationary F → Realizes (envelopeOf E hE) F → ∀ s, ¬Fork F s) := by
  haveI := nonempty_of_wf hE
  obtain ⟨b, hb, hsafe⟩ := admits_eq hE
  refine ⟨b, hb, ?_⟩
  rw [hsafe]
  exact safe_iff (envelopeOf E hE) hact

/-- A refusal is a carrier: the inhibited-station network on the refused pair realizes the
denoted envelope and forks, on any positive heights. -/
theorem refusal_forks {n : ℕ} {E : Env} (hE : WF n E) {R : Ref}
    (hr : minerva.metis.envelope.SignedEnvelope.refusal E = ok (some R)) (h : Fin n → ℕ)
    (hact : ∀ k, 0 < h k) :
    ∃ F : Net h, Inflationary F ∧ Realizes (envelopeOf E hE) F ∧ ∃ s, Fork F s := by
  obtain ⟨r, hr', _, hnames⟩ := refusal_eq hE
  have hrR : r = some R := ok.inj (hr'.symm.trans hr)
  obtain ⟨hne, ht, hh, hneg, hpos⟩ := hnames R hrR
  have hji : (⟨R.tail.val, ht⟩ : Fin n) ≠ ⟨R.head.val, hh⟩ := fun heq => hne (Fin.mk.inj heq)
  refine ⟨inhibit h ⟨R.tail.val, ht⟩ ⟨R.head.val, hh⟩, inhibit_inflationary h _ _, ?_, _,
    inhibit_fork hji (hact _) (hact _)⟩
  exact inhibit_realizes hji ((envelopeOf_neg E hE _ _).mpr hneg) ((envelopeOf_pos E hE _ _).mpr hpos)

/-- Whenever the shipped decision answers `false`, some inflationary realization forks on
any positive heights. -/
theorem admits_false_forks {n : ℕ} {E : Env} (hE : WF n E)
    (hb : minerva.metis.envelope.SignedEnvelope.admits E = ok false) (h : Fin n → ℕ)
    (hact : ∀ k, 0 < h k) :
    ∃ F : Net h, Inflationary F ∧ Realizes (envelopeOf E hE) F ∧ ∃ s, Fork F s := by
  obtain ⟨b, hb', hsafe⟩ := admits_eq hE
  have hbf : b = false := ok.inj (hb'.symm.trans hb)
  have hunsafe : ¬Safe (envelopeOf E hE) := fun hs => by
    have := hsafe.mpr hs
    rw [hbf] at this
    exact Bool.false_ne_true this
  obtain ⟨r, hr, hnone, hnames⟩ := refusal_eq hE
  cases r with
  | none => exact absurd (hnone.mp rfl) hunsafe
  | some R => exact refusal_forks hE hr h hact

/-- Acceptance by the shipped `is_monotone` gives least closure under the jump discipline
too: every realization reaches the least fixed point above every seed on every fair schedule
of jump actions. -/
theorem is_monotone_leastClosure_jump {n : ℕ} {E : Env} (hE : WF n E)
    (hb : minerva.metis.envelope.SignedEnvelope.is_monotone E = ok true) (h : Fin n → ℕ) (F : Net h)
    (hF : Inflationary F) (hR : Realizes (envelopeOf E hE) F) (s : Box h) :
    LeastClosure (jump F) s := by
  haveI := nonempty_of_wf hE
  obtain ⟨b, hb', hmono⟩ := is_monotone_eq hE
  have hbt : b = true := ok.inj (hb'.symm.trans hb)
  have hno : NoNegative F := fun j i hneg =>
    hmono.mp hbt j.val i.val ((envelopeOf_neg E hE j i).mp (hR j i (-1) hneg))
  exact leastClosure_jump_of_noNegative hF hno s

/-! ## Axiom footprints -/

/-- info: 'Envelope.Admission.nonempty_of_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Admission.nonempty_of_wf

/-- info: 'Envelope.Admission.admits_forkFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Admission.admits_forkFree

/-- info: 'Envelope.Admission.admits_leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Admission.admits_leastClosure

/-- info: 'Envelope.Admission.admits_iff_forkFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Admission.admits_iff_forkFree

/-- info: 'Envelope.Admission.refusal_forks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Admission.refusal_forks

/-- info: 'Envelope.Admission.admits_false_forks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Admission.admits_false_forks

/-- info: 'Envelope.Admission.is_monotone_leastClosure_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.Admission.is_monotone_leastClosure_jump

end Envelope.Admission

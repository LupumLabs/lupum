import MinervaOrder.IntuitionisticCompletion
import MinervaOrder.IntuitionisticDeduction

/-!
# Evidence valid in every completion

Non-forcing and forced negation are distinct claims. A failed implication
uses stable evidence for both operands at a discovered reachable witness.
-/

namespace MinervaOrder.Intuitionistic

universe u v

inductive Claim
  | forced
  | notForced
  | negationForced
  deriving DecidableEq, Repr

def Claim.Holds {W : Type u} [Preorder W] {Atom : Type v}
    (M : Model W Atom) (w : W) (φ : Formula Atom) : Claim → Prop
  | .forced => M.Forces w φ
  | .notForced => ¬M.Forces w φ
  | .negationForced => M.Forces w φ.neg

inductive Evidence {Known : Type u} {Atom : Type v} (P : Exploration Known Atom) :
    Known → Formula Atom → Claim → Prop
  | positive_forced {w φ} : φ.Positive → P.model.Forces ⟨w⟩ φ → Evidence P w φ .forced
  | positive_not_forced {w φ} : φ.Positive → (¬P.model.Forces ⟨w⟩ φ) → Evidence P w φ .notForced
  | deduction {w Γ φ} : Derives Γ φ →
      (∀ ψ ∈ Γ, Evidence P w ψ .forced) → Evidence P w φ .forced
  | implication_failure {w v φ ψ} : P.system.Reach w v →
      Evidence P v φ .forced → Evidence P v ψ .notForced → Evidence P w (.imp φ ψ) .notForced
  | closed_cone {w φ claim} : P.ClosedCone w → Claim.Holds P.model ⟨w⟩ φ claim →
      Evidence P w φ claim
  | negation {w φ} : Evidence P w φ.neg .forced → Evidence P w φ .negationForced
  | negation_not_forced {w φ} : Evidence P w φ .negationForced → Evidence P w φ .notForced

namespace Evidence

variable {Known : Type u} {Atom : Type v} {P : Exploration Known Atom}
  {w : Known} {φ : Formula Atom} {claim : Claim}

theorem sound (evidence : Evidence P w φ claim) (C : Completion P) :
    Claim.Holds C.model ⟨C.embed w⟩ φ claim := by
  induction evidence with
  | positive_forced positive h => exact (C.forces_positive_iff positive _).mpr h
  | positive_not_forced positive h =>
    exact fun hc => h ((C.forces_positive_iff positive _).mp hc)
  | deduction derivation _ ih =>
    exact derivation.sound C.model _ (fun ψ hψ => ih ψ hψ)
  | implication_failure reachable _ _ antecedent consequent =>
    exact fun h => consequent (h _ (C.reach reachable) antecedent)
  | @closed_cone w φ claim closed h =>
    cases claim with
    | forced => exact (C.forces_iff_of_closed_cone closed _).mpr h
    | notForced => exact fun hc => h ((C.forces_iff_of_closed_cone closed _).mp hc)
    | negationForced => exact (C.forces_iff_of_closed_cone closed _).mpr h
  | negation _ ih => exact ih
  | negation_not_forced _ ih => exact fun h => ih _ le_rfl h

theorem forces (evidence : Evidence P w φ .forced) : P.Forces w φ :=
  evidence.sound

theorem not_forces (evidence : Evidence P w φ .notForced) : P.NotForces w φ :=
  evidence.sound

theorem forces_negation (evidence : Evidence P w φ .negationForced) : P.Forces w φ.neg :=
  evidence.sound

theorem consistent (forced : Evidence P w φ .forced) (notForced : Evidence P w φ .notForced) : False :=
  P.forces_not_forces_incompatible w φ ⟨forced.forces, notForced.not_forces⟩

/-- Both non-forcing claims may have evidence without cone closure. -/
theorem neither (notForced : Evidence P w φ .notForced)
    (notNegation : Evidence P w φ.neg .notForced) (C : Completion P) :
    ¬C.Forces w φ ∧ ¬C.Forces w φ.neg :=
  ⟨notForced.sound C, notNegation.sound C⟩

end Evidence

end MinervaOrder.Intuitionistic

/-- info: 'MinervaOrder.Intuitionistic.Evidence.sound' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Evidence.sound

/-- info: 'MinervaOrder.Intuitionistic.Evidence.forces' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Evidence.forces

/-- info: 'MinervaOrder.Intuitionistic.Evidence.not_forces' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Evidence.not_forces

/-- info: 'MinervaOrder.Intuitionistic.Evidence.forces_negation' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Evidence.forces_negation

/-- info: 'MinervaOrder.Intuitionistic.Evidence.consistent' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Evidence.consistent

/-- info: 'MinervaOrder.Intuitionistic.Evidence.neither' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Evidence.neither

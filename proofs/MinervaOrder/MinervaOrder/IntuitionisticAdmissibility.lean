import MinervaOrder.IntuitionisticPresentation
import MinervaOrder.IntuitionisticCertificates

/-!
# Finite candidates over an exact observation

Admissibility compares immediate edges, including edges to anonymous worlds.
Candidate closure flags have no authority over the observed closed rows.
-/

namespace MinervaOrder.Intuitionistic.Finite

universe u

variable {known worlds : ℕ} {F : Frame known} {G : Frame worlds} {Atom : Type u}

structure Admissible (P : Presentation F) (M : Model F Atom)
    (Q : Presentation G) (N : Model G Atom) where
  embed : Fin known ↪ Fin worlds
  atoms : ∀ w a, N.value a (embed w) = M.value a w
  steps : ∀ {w v}, some v ∈ (P.rows w).slots → some (embed v) ∈ (Q.rows (embed w)).slots
  closed : ∀ w, (P.rows w).closed = true → ∀ v,
    some v ∈ (Q.rows (embed w)).slots → ∃ k, some k ∈ (P.rows w).slots ∧ embed k = v

namespace Admissible

variable {P : Presentation F} {M : Model F Atom} {Q : Presentation G} {N : Model G Atom}

def completion (A : Admissible P M Q N) : Completion (P.exploration M) where
  World := Fin worlds
  system := Q.system
  model := (Q.exploration N).model
  embed := A.embed
  steps := A.steps
  atoms w a := by change (N.value a (A.embed w) = true) ↔ M.value a w = true; rw [A.atoms]
  closed := A.closed

theorem forces_iff (A : Admissible P M Q N) (w : Fin known) (φ : Formula Atom) :
    A.completion.Forces w φ ↔ N.semantic.Forces ⟨A.embed w⟩ φ :=
  Q.forces_iff N (A.embed w) φ

theorem evaluate_iff (A : Admissible P M Q N) (w : Fin known) (φ : Formula Atom) :
    N.evaluate φ (A.embed w) = true ↔ A.completion.Forces w φ :=
  Q.evaluate_iff N (A.embed w) φ

theorem claim_iff (A : Admissible P M Q N) (w : Fin known) (φ : Formula Atom) (claim : Claim) :
    claim.Holds A.completion.model ⟨A.completion.embed w⟩ φ ↔
      claim.Holds N.semantic ⟨A.embed w⟩ φ := by
  cases claim with
  | forced => exact A.forces_iff w φ
  | notForced => exact not_congr (A.forces_iff w φ)
  | negationForced => exact A.forces_iff w φ.neg

/-- One checked countercompletion suffices, independently of any finite search bound. -/
theorem refutes (A : Admissible P M Q N) (w : Fin known) (φ : Formula Atom) (claim : Claim)
    (failure : ¬claim.Holds N.semantic ⟨A.embed w⟩ φ) :
    ¬∀ C : Completion (P.exploration M), claim.Holds C.model ⟨C.embed w⟩ φ :=
  fun universal => failure ((A.claim_iff w φ claim).mp (universal A.completion))

theorem closed_row_iff (A : Admissible P M Q N) (w : Fin known)
    (closed : (P.rows w).closed = true) (v : Fin worlds) :
    some v ∈ (Q.rows (A.embed w)).slots ↔ ∃ k, some k ∈ (P.rows w).slots ∧ A.embed k = v := by
  constructor
  · exact A.closed w closed v
  · rintro ⟨k, edge, rfl⟩
    exact A.steps edge

def refl (P : Presentation F) (M : Model F Atom) : Admissible P M P M where
  embed := Function.Embedding.refl _
  atoms _ _ := rfl
  steps edge := edge
  closed _ _ v edge := ⟨v, edge, rfl⟩

end Admissible

end MinervaOrder.Intuitionistic.Finite

/-- info: 'MinervaOrder.Intuitionistic.Finite.Admissible.forces_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Admissible.forces_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.Admissible.evaluate_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Admissible.evaluate_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.Admissible.claim_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Admissible.claim_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.Admissible.refutes' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Admissible.refutes
/-- info: 'MinervaOrder.Intuitionistic.Finite.Admissible.closed_row_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Admissible.closed_row_iff

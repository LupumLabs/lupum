import ScopedProbe.Shift

namespace ScopedProbe

open Aeneas Aeneas.Std Result issy_scoped_probe Minerva.Issy

inductive ReplacementSlot {Γ Δ Θ : List (Minerva.Issy.Formula String)} {p}
    (argument : Derivation Θ p) (ρ : Renaming Θ Δ) (binder : Nat) :
    {q : Minerva.Issy.Formula String} → Variable Γ q → Derivation Δ q → Prop where
  | selected {slot : Variable Γ p} (offset : position slot = binder) :
      ReplacementSlot argument ρ binder slot (argument.rename ρ)
  | preserved {q} {slot : Variable Γ q} {target : Variable Δ q}
      (different : position slot ≠ binder)
      (offset : position target = if position slot < binder then position slot else position slot - 1) :
      ReplacementSlot argument ρ binder slot (.hypothesis target)

def ReplacementPositions {Γ Δ Θ : List (Minerva.Issy.Formula String)} {p}
    (σ : Substitution Γ Δ) (argument : Derivation Θ p) (ρ : Renaming Θ Δ) (binder : Nat) : Prop :=
  ∀ {q} (slot : Variable Γ q), ReplacementSlot argument ρ binder slot (σ slot)

theorem ReplacementSlot.lift {Γ Δ Θ : List (Minerva.Issy.Formula String)} {p q}
    {argument : Derivation Θ p} {ρ : Renaming Θ Δ} {binder : Nat}
    {slot : Variable Γ q} {replacement : Derivation Δ q}
    (relation : ReplacementSlot argument ρ binder slot replacement) (r : Minerva.Issy.Formula String) :
    ReplacementSlot argument (fun prior => Variable.there (q := r) (ρ prior)) (binder + 1)
      (Variable.there (q := r) slot) (replacement.rename Variable.there) := by
  cases relation with
  | selected offset =>
    rw [Derivation.rename_comp]
    exact .selected (by simp only [position, offset])
  | preserved different offset =>
    simp only [Derivation.rename]
    apply ReplacementSlot.preserved
    · simp only [position]
      omega
    · simp only [position, offset]
      split <;> split <;> omega

theorem ReplacementPositions.lift {Γ Δ Θ : List (Minerva.Issy.Formula String)} {p}
    {σ : Substitution Γ Δ} {argument : Derivation Θ p} {ρ : Renaming Θ Δ} {binder : Nat}
    (positions : ReplacementPositions σ argument ρ binder) (q : Minerva.Issy.Formula String) :
    ReplacementPositions (σ.lift (p := q)) argument (fun slot => .there (ρ slot)) (binder + 1) := by
  intro r slot
  cases slot with
  | here => exact .preserved (by simp [position]) (by simp [position])
  | there prior => exact (positions prior).lift q

theorem ShiftPositions.weaken {Γ Δ : List (Minerva.Issy.Formula String)}
    {ρ : Renaming Γ Δ} {amount : Nat} (positions : ShiftPositions ρ 0 amount)
    (p : Minerva.Issy.Formula String) :
    ShiftPositions (fun slot => Variable.there (q := p) (ρ slot)) 0 (amount + 1) := by
  intro q slot
  simp only [position, positions slot, Nat.not_lt_zero, if_false]
  omega

def instantiation {Γ : List (Minerva.Issy.Formula String)} {p} (argument : Derivation Γ p) :
    Substitution (p :: Γ) Γ := fun slot =>
  match slot with
  | .here => argument
  | .there prior => .hypothesis prior

theorem instantiation_positions {Γ : List (Minerva.Issy.Formula String)} {p}
    (argument : Derivation Γ p) :
    ReplacementPositions (instantiation argument) argument (fun slot => slot) 0 := by
  intro q slot
  cases slot with
  | here =>
    simpa only [instantiation, Derivation.rename_identity, position] using
      (ReplacementSlot.selected (argument := argument) (ρ := fun slot => slot)
        (slot := Variable.here) rfl)
  | there prior =>
    exact .preserved (by simp [position]) (by simp [position])

def budgetError (nodes depth : Nat) : Option scoped.Error :=
  if 255 < nodes then some .Nodes else if 32 < depth then some .Depth else none

def replacementError {Γ Δ : List (Minerva.Issy.Formula String)} {p}
    (proof : Derivation Γ p) (σ : Substitution Γ Δ) : Option scoped.Error :=
  match proof with
  | .hypothesis _ => none
  | .introduce body =>
      match replacementError body σ.lift with
      | some error => some error
      | none => budgetError (proofNodes (body.replace σ.lift) + 1) (proofDepth (body.replace σ.lift) + 1)
  | .eliminate function argument =>
      match replacementError function σ with
      | some error => some error
      | none => match replacementError argument σ with
        | some error => some error
        | none => budgetError (proofNodes (function.replace σ) + proofNodes (argument.replace σ) + 1)
            (1 + max (proofDepth (function.replace σ)) (proofDepth (argument.replace σ)))

theorem budgetError_resource {nodes depth : Nat} {error : scoped.Error}
    (refused : budgetError nodes depth = some error) : error = .Nodes ∨ error = .Depth := by
  unfold budgetError at refused
  split at refused
  · simp_all
  · split at refused <;> simp_all

theorem replacementError_resource {Γ Δ : List (Minerva.Issy.Formula String)} {p}
    (proof : Derivation Γ p) (σ : Substitution Γ Δ) (error : scoped.Error)
    (refused : replacementError proof σ = some error) : error = .Nodes ∨ error = .Depth := by
  induction proof generalizing Δ with
  | hypothesis => simp [replacementError] at refused
  | introduce body ih =>
    cases child : replacementError body σ.lift with
    | none => exact budgetError_resource (by simpa only [replacementError, child] using refused)
    | some actual =>
      have same : actual = error := by simpa only [replacementError, child, Option.some.injEq] using refused
      subst actual
      exact ih σ.lift child
  | eliminate function argument ihf iha =>
    cases first : replacementError function σ with
    | some actual =>
      have same : actual = error := by simpa only [replacementError, first, Option.some.injEq] using refused
      subst actual
      exact ihf σ first
    | none =>
      cases second : replacementError argument σ with
      | some actual =>
        have same : actual = error := by
          simpa only [replacementError, first, second, Option.some.injEq] using refused
        subst actual
        exact iha σ second
      | none => exact budgetError_resource (by simpa only [replacementError, first, second] using refused)

end ScopedProbe

/-- info: 'ScopedProbe.ReplacementSlot' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.ReplacementSlot

/-- info: 'ScopedProbe.ReplacementPositions' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.ReplacementPositions

/-- info: 'ScopedProbe.ReplacementSlot.lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ReplacementSlot.lift

/-- info: 'ScopedProbe.ReplacementPositions.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ReplacementPositions.lift

/-- info: 'ScopedProbe.ShiftPositions.weaken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ShiftPositions.weaken

/-- info: 'ScopedProbe.instantiation' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.instantiation

/-- info: 'ScopedProbe.instantiation_positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.instantiation_positions

/-- info: 'ScopedProbe.budgetError' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.budgetError

/-- info: 'ScopedProbe.replacementError' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.replacementError

/-- info: 'ScopedProbe.budgetError_resource' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ScopedProbe.budgetError_resource

/-- info: 'ScopedProbe.replacementError_resource' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ScopedProbe.replacementError_resource

import Minerva.Issy.Context

/-! Intrinsic derivations retain the position and type of every bound hypothesis. -/

namespace Minerva.Issy

universe u v
variable {Atom : Type u}

inductive Derivation : List (Formula Atom) → Formula Atom → Type u where
  | hypothesis {Γ p} (slot : Variable Γ p) : Derivation Γ p
  | introduce {Γ p q} (body : Derivation (p :: Γ) q) : Derivation Γ (.imp p q)
  | eliminate {Γ p q} (function : Derivation Γ (.imp p q))
      (argument : Derivation Γ p) : Derivation Γ q

namespace Derivation

def rename {Γ Δ : List (Formula Atom)} {p : Formula Atom}
    (ρ : Renaming Γ Δ) (d : Derivation Γ p) : Derivation Δ p :=
  match d with
  | .hypothesis slot => .hypothesis (ρ slot)
  | .introduce body => .introduce (body.rename ρ.lift)
  | .eliminate function argument => .eliminate (function.rename ρ) (argument.rename ρ)

theorem rename_identity {Γ : List (Formula Atom)} {p} (proof : Derivation Γ p) :
    proof.rename (fun slot => slot) = proof := by
  induction proof with
  | hypothesis => rfl
  | @introduce Γ a b body ih =>
    have lifted : (fun {q} (slot : Variable (a :: Γ) q) =>
        Renaming.lift (fun {r} (prior : Variable Γ r) => prior) slot) =
        (fun {q} (slot : Variable (a :: Γ) q) => slot) := by
      funext q slot
      cases slot <;> rfl
    simp only [Derivation.rename, lifted, ih]
  | eliminate _ _ ihf iha => simp only [Derivation.rename, ihf, iha]

theorem rename_comp {Γ Δ Θ : List (Formula Atom)} {p}
    (proof : Derivation Γ p) (ρ : Renaming Γ Δ) (τ : Renaming Δ Θ) :
    (proof.rename ρ).rename τ = proof.rename (fun slot => τ (ρ slot)) := by
  induction proof generalizing Δ Θ with
  | hypothesis => rfl
  | @introduce Γ a b body ih =>
    have lifted : (fun {q} (slot : Variable (a :: Γ) q) => τ.lift (ρ.lift slot)) =
        (fun {q} (slot : Variable (a :: Γ) q) =>
          Renaming.lift (fun prior => τ (ρ prior)) slot) := by
      funext q slot
      cases slot <;> rfl
    simp only [Derivation.rename, ih, lifted]
  | eliminate _ _ ihf iha => simp only [Derivation.rename, ihf, iha]

def substitute {Target : Type v} (σ : Atom → Formula Target)
    {Γ : List (Formula Atom)} {p : Formula Atom} (d : Derivation Γ p) :
    Derivation (Γ.map (Formula.substitute σ)) (p.substitute σ) :=
  match d with
  | .hypothesis slot => .hypothesis (slot.map σ)
  | .introduce body => .introduce (body.substitute σ)
  | .eliminate function argument => .eliminate (function.substitute σ) (argument.substitute σ)

/-- Formula discharge deliberately rebinds all matching occurrences to the new binder. -/
def discharge [DecidableEq Atom] {Γ : List (Formula Atom)} {p q : Formula Atom}
    (d : Derivation Γ q) : Derivation (Γ.filter (· != p)) (.imp p q) :=
  .introduce (d.rename (fun {a} slot =>
    if equal : a = p then equal.symm ▸ Variable.here
    else .there (slot.filter (· != p) (by simp [equal]))))

def applyIn {Γ Δ Θ : List (Formula Atom)} {p q : Formula Atom}
    (left : Renaming Γ Θ) (right : Renaming Δ Θ)
    (function : Derivation Γ (.imp p q)) (argument : Derivation Δ p) : Derivation Θ q :=
  .eliminate (function.rename left) (argument.rename right)

end Derivation

abbrev Substitution (Γ Δ : List (Formula Atom)) := ∀ {p}, Variable Γ p → Derivation Δ p

def Substitution.lift {Γ Δ : List (Formula Atom)} {p : Formula Atom}
    (σ : Substitution Γ Δ) : Substitution (p :: Γ) (p :: Δ) := fun slot =>
  match slot with
  | .here => .hypothesis .here
  | .there prior => (σ prior).rename Variable.there

def Derivation.replace {Γ Δ : List (Formula Atom)} {p : Formula Atom}
    (σ : Substitution Γ Δ) (d : Derivation Γ p) : Derivation Δ p :=
  match d with
  | .hypothesis slot => σ slot
  | .introduce body => .introduce (body.replace σ.lift)
  | .eliminate function argument => .eliminate (function.replace σ) (argument.replace σ)

def Derivation.instantiate {Γ : List (Formula Atom)} {p q : Formula Atom}
    (body : Derivation (p :: Γ) q) (argument : Derivation Γ p) : Derivation Γ q :=
  body.replace (show Substitution (p :: Γ) Γ from fun slot => match slot with
    | .here => argument
    | .there prior => .hypothesis prior)

end Minerva.Issy

/-- info: 'Minerva.Issy.Derivation.rename' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.Derivation.rename

/-- info: 'Minerva.Issy.Derivation.substitute' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.Derivation.substitute

/-- info: 'Minerva.Issy.Derivation.discharge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Issy.Derivation.discharge

/-- info: 'Minerva.Issy.Derivation.applyIn' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.Derivation.applyIn

/-- info: 'Minerva.Issy.Substitution.lift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.Substitution.lift

/-- info: 'Minerva.Issy.Derivation.replace' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.Derivation.replace

/-- info: 'Minerva.Issy.Derivation.instantiate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.Derivation.instantiate

/-- info: 'Minerva.Issy.Derivation.rename_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Issy.Derivation.rename_identity

/-- info: 'Minerva.Issy.Derivation.rename_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Issy.Derivation.rename_comp

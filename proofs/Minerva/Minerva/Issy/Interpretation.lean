import Minerva.Issy.Deduction

/-! Interpretation retains data-bearing witnesses by their hypothesis position. -/

namespace Minerva.Issy

universe u v
variable {Atom : Type u}

def Formula.Witness (atoms : Atom → Type v) : Formula Atom → Type v
  | .atom a => atoms a
  | .imp p q => p.Witness atoms → q.Witness atoms

abbrev Environment (atoms : Atom → Type v) (Γ : List (Formula Atom)) :=
  ∀ {p}, Variable Γ p → p.Witness atoms

def Environment.extend {atoms : Atom → Type v} {Γ : List (Formula Atom)} {p : Formula Atom}
    (environment : Environment atoms Γ) (witness : p.Witness atoms) : Environment atoms (p :: Γ) :=
  fun slot => match slot with
    | .here => witness
    | .there prior => environment prior

def Environment.empty (atoms : Atom → Type v) : Environment atoms [] := fun slot => nomatch slot

def Derivation.interpret (atoms : Atom → Type v) {Γ : List (Formula Atom)}
    {p : Formula Atom} (d : Derivation Γ p) (environment : Environment atoms Γ) : p.Witness atoms :=
  match d with
  | .hypothesis slot => environment slot
  | .introduce body => fun witness => body.interpret atoms (environment.extend witness)
  | .eliminate function argument => function.interpret atoms environment (argument.interpret atoms environment)

theorem Derivation.interpret_rename (atoms : Atom → Type v)
    {Γ Δ : List (Formula Atom)} {p : Formula Atom} (d : Derivation Γ p)
    (ρ : Renaming Γ Δ) (environment : Environment atoms Δ) :
    (d.rename ρ).interpret atoms environment = d.interpret atoms (fun slot => environment (ρ slot)) := by
  induction d generalizing Δ with
  | hypothesis => rfl
  | introduce body ih =>
    funext witness
    simp only [rename, interpret]
    rw [ih]
    congr 1
    funext a slot
    cases slot <;> rfl
  | eliminate function argument ihf iha => simp only [rename, interpret, ihf, iha]

theorem Derivation.interpret_replace (atoms : Atom → Type v)
    {Γ Δ : List (Formula Atom)} {p : Formula Atom} (d : Derivation Γ p)
    (σ : Substitution Γ Δ) (environment : Environment atoms Δ) :
    (d.replace σ).interpret atoms environment =
      d.interpret atoms (fun slot => (σ slot).interpret atoms environment) := by
  induction d generalizing Δ with
  | hypothesis => rfl
  | introduce body ih =>
    funext witness
    simp only [replace, interpret]
    rw [ih]
    congr 1
    funext a slot
    cases slot with
    | here => rfl
    | there prior => exact (σ prior).interpret_rename atoms Variable.there (environment.extend witness)
  | eliminate function argument ihf iha => simp only [replace, interpret, ihf, iha]

theorem Derivation.interpret_instantiate (atoms : Atom → Type v)
    {Γ : List (Formula Atom)} {p q : Formula Atom} (body : Derivation (p :: Γ) q)
    (argument : Derivation Γ p) (environment : Environment atoms Γ) :
    (body.instantiate argument).interpret atoms environment =
      body.interpret atoms (environment.extend (argument.interpret atoms environment)) := by
  rw [instantiate, interpret_replace]
  congr 1
  funext a slot
  cases slot <;> rfl

def identity (p : Formula Atom) : Derivation [] (.imp p p) := .introduce (.hypothesis .here)

theorem identity_interpret (atoms : Atom → Type v) (p : Formula Atom)
    (witness : p.Witness atoms) :
    (identity p).interpret atoms (Environment.empty atoms) witness = witness := rfl

end Minerva.Issy

/-- info: 'Minerva.Issy.Derivation.interpret' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.Derivation.interpret

/-- info: 'Minerva.Issy.Derivation.interpret_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Issy.Derivation.interpret_rename

/-- info: 'Minerva.Issy.Derivation.interpret_replace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Issy.Derivation.interpret_replace

/-- info: 'Minerva.Issy.Derivation.interpret_instantiate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Issy.Derivation.interpret_instantiate

/-- info: 'Minerva.Issy.identity' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.identity

/-- info: 'Minerva.Issy.identity_interpret' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.identity_interpret

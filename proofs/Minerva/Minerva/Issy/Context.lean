import Minerva.Issy.Syntax

/-! Hypothesis positions remain distinct even when their formulas coincide. -/

namespace Minerva.Issy

universe u v
variable {Atom : Type u}

inductive Variable : List (Formula Atom) → Formula Atom → Type u where
  | here {Γ p} : Variable (p :: Γ) p
  | there {Γ p q} (prior : Variable Γ p) : Variable (q :: Γ) p

namespace Variable

theorem member {Γ : List (Formula Atom)} {p : Formula Atom} (slot : Variable Γ p) : p ∈ Γ := by
  induction slot with
  | here => exact List.mem_cons_self
  | there _ ih => exact List.mem_cons_of_mem _ ih

def map {Target : Type v} (σ : Atom → Formula Target)
    {Γ : List (Formula Atom)} {p : Formula Atom} (slot : Variable Γ p) :
    Variable (Γ.map (Formula.substitute σ)) (p.substitute σ) :=
  match slot with
  | .here => .here
  | .there prior => .there (prior.map σ)

def filter (keep : Formula Atom → Bool) {Γ : List (Formula Atom)} {p : Formula Atom}
    (slot : Variable Γ p) (kept : keep p = true) : Variable (Γ.filter keep) p :=
  match slot with
  | .here => by simpa [List.filter_cons, kept] using (Variable.here (Γ := _))
  | @there _ Γ p q prior => by
      cases h : keep q with
      | false => simpa [List.filter_cons, h] using prior.filter keep kept
      | true => simpa [List.filter_cons, h] using Variable.there (q := q) (prior.filter keep kept)

end Variable

abbrev Renaming (Γ Δ : List (Formula Atom)) := ∀ {p}, Variable Γ p → Variable Δ p

def Renaming.lift {Γ Δ : List (Formula Atom)} {p : Formula Atom}
    (ρ : Renaming Γ Δ) : Renaming (p :: Γ) (p :: Δ) := fun slot =>
  match slot with
  | .here => .here
  | .there prior => .there (ρ prior)

end Minerva.Issy

/-- info: 'Minerva.Issy.Variable.member' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.Variable.member

/-- info: 'Minerva.Issy.Variable.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.Variable.map

/-- info: 'Minerva.Issy.Variable.filter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Issy.Variable.filter

/-- info: 'Minerva.Issy.Renaming.lift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.Renaming.lift

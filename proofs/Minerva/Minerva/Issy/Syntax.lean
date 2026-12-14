/-! The implicational fragment. Atoms denote propositions, not Boolean terms. -/

namespace Minerva.Issy

universe u v

inductive Formula (Atom : Type u) where
  | atom (name : Atom)
  | imp (premise consequent : Formula Atom)
  deriving DecidableEq

namespace Formula

def substitute {Atom : Type u} {Target : Type v} (σ : Atom → Formula Target) :
    Formula Atom → Formula Target
  | .atom a => σ a
  | .imp p q => .imp (p.substitute σ) (q.substitute σ)

theorem substitute_id {Atom : Type u} (p : Formula Atom) :
    p.substitute .atom = p := by
  induction p with
  | atom => rfl
  | imp p q hp hq => simp [substitute, hp, hq]

end Formula
end Minerva.Issy

/-- info: 'Minerva.Issy.Formula.substitute_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Issy.Formula.substitute_id

import Minerva.Issy.Deduction
import MinervaOrder.IntuitionisticDeduction

/-! Issy's restricted derivations inherit the existing intuitionistic Kripke soundness. -/

namespace Minerva.Integration.IssyIntuit

universe u v
variable {Atom : Type u}

def embed : Issy.Formula Atom → MinervaOrder.Intuitionistic.Formula Atom
  | .atom a => .atom a
  | .imp p q => .imp (embed p) (embed q)

theorem derivation {Γ : List (Issy.Formula Atom)} {p : Issy.Formula Atom}
    (d : Issy.Derivation Γ p) :
    MinervaOrder.Intuitionistic.Derives {q | ∃ a ∈ Γ, embed a = q} (embed p) := by
  induction d with
  | hypothesis slot => exact .assumption ⟨_, slot.member, rfl⟩
  | @introduce Γ p q body ih =>
    apply MinervaOrder.Intuitionistic.Derives.imp_intro
    apply ih.weakening
    rintro _ ⟨a, member, rfl⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨a, member, rfl⟩
  | eliminate function argument ihf iha => exact .imp_elim ihf iha

theorem sound {Γ : List (Issy.Formula Atom)} {p : Issy.Formula Atom}
    (d : Issy.Derivation Γ p) {W : Type v} [Preorder W]
    (model : MinervaOrder.Intuitionistic.Model W Atom) (world : W)
    (assumptions : ∀ a ∈ Γ, model.Forces world (embed a)) : model.Forces world (embed p) :=
  (derivation d).sound model world (by
    rintro _ ⟨a, member, rfl⟩
    exact assumptions a member)

end Minerva.Integration.IssyIntuit

/-- info: 'Minerva.Integration.IssyIntuit.derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.IssyIntuit.derivation

/-- info: 'Minerva.Integration.IssyIntuit.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.IssyIntuit.sound

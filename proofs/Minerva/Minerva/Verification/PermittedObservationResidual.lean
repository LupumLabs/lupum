import Minerva.Verification.PermittedObservation
import Mathlib.SetTheory.Cardinal.Finite

/-! With unrestricted proposals, each cumulative message is itself a
proposal. This makes differences between future decisions observable
in a single step. -/

namespace Minerva.Verification.DotMapRekey.Display.Permission

variable {D : Type}

/-- The initial cut requires no observation. Every other reachable cut
has passed the display test and can be reached in one delivery. -/
def Possible (R : State D → State D → Prop) (q : State D) : Prop :=
  q = empty ∨ Harmless R q

/-- The current cut need not be retained if another has identical
decisions for all possible next messages. -/
def Residual (R : State D → State D → Prop) (q r : State D) : Prop :=
  ∀ m : State D, Harmless R (merge q m) ↔ Harmless R (merge r m)

def cutSetoid (R : State D → State D → Prop) : Setoid {q : State D // Possible R q} where
  r q r := Residual R q.val r.val
  iseqv := ⟨fun _ _ => Iff.rfl, fun h m => (h m).symm,
    fun h₁ h₂ m => (h₁ m).trans (h₂ m)⟩

abbrev Classes (R : State D → State D → Prop) := Quotient (cutSetoid R)

instance [Finite D] (R : State D → State D → Prop) : Finite (Classes R) := by
  letI : Finite (Cell Unit Unit) := Finite.of_equiv (Option Bool) ternary.symm
  unfold Classes
  infer_instance

end Minerva.Verification.DotMapRekey.Display.Permission

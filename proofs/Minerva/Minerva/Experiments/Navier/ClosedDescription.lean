import Mathlib.Order.Closure
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Defs

/-!
The closure is order-theoretic. Its carrier and ordering are supplied explicitly;
neither Fourier projection nor an FFT is asserted to be such a closure.

Closed information is a value component, not the identity of an effectful
computation. The solver's returned support and boundary data must remain
available to dependent sequencing. No pure quotient law is required here.
-/

namespace Minerva.Navier

universe u

/-- A finite coefficient presentation can accompany closed information and a
fully specified boundary value. The interpretation/adequacy of that boundary
type is a model obligation, not a consequence of the three closure laws. -/
structure FieldValue (Modes Information Boundary : Type u) [Fintype Modes] [Preorder Information]
    (closure : ClosureOperator Information) where
  coefficients : Modes → ℝ × ℝ
  information : closure.Closeds
  boundary : Boundary

/-- Closure creates a closed description; extensivity does not assert that
the concrete numerical field has grown, or that physical time is monotone
in this information order. -/
def closeDescription {Information : Type u} [Preorder Information]
    (closure : ClosureOperator Information) (x : Information) : closure.Closeds :=
  closure.toCloseds x

theorem closeDescription_extensive {Information : Type u} [Preorder Information]
    (closure : ClosureOperator Information) (x : Information) :
    x ≤ (closeDescription closure x).val := closure.le_closure x

theorem closeDescription_idempotent {Information : Type u} [Preorder Information]
    (closure : ClosureOperator Information) (x : Information) :
    (closeDescription closure (closeDescription closure x).val).val =
      (closeDescription closure x).val := closure.idempotent x

end Minerva.Navier

/-- info: 'Minerva.Navier.closeDescription_extensive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Navier.closeDescription_extensive
/-- info: 'Minerva.Navier.closeDescription_idempotent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Navier.closeDescription_idempotent

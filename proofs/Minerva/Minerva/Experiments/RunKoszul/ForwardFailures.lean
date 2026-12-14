import Minerva.Experiments.RunKoszul.RunKoszul

/-!
# Forward failures and their types

Definitions for the missing-type theorem packet, over `Minerva.Process.Cubes` and
the complexes `K(0, t)` of `RunKoszul` (`KCell`, `kbd`).

* `FwdFailure S x a b c`: `a`, `b`, `c` are distinct, and every vertex of the unit cube at `x`
  on `{a, b, c}` is legal except `x + e a + e c`, which is illegal. Its type is the pair `{a, c}`.
* `NoType S a c`: no forward failure of type `{a, c}`, with any third direction, at a point
  reached from the origin.
* `FailureBase S x`: there is a forward failure at `x`.
* `ThreeDirections i j k`: `i`, `j`, `k` are pairwise distinct and every direction is one of them.
* `CancelDir S a`: if `a :: u` and `a :: v` are flip-related, so are `u` and `v`, seen from
  `e a`.
* `FirstLetter S r a`: some word flip-related to `r` begins with `a`.
* `KoszulExact S t`: every integral cycle of `K(0, t)` is a boundary. `KoszulContractible S t`:
  there is a `ℤ`-linear `H` on the chains of `K(0, t)` with `kbd (H z) + H (kbd z) = z` for
  every `z`.
-/

namespace Minerva.Experiments.RunKoszul

open Minerva.Process.Cubes Relation

section Defs

variable {Θ : Type*} [DecidableEq Θ]

/-- The directions are exactly `i`, `j`, `k`, pairwise distinct. -/
structure ThreeDirections (i j k : Θ) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  cover : ∀ a : Θ, a = i ∨ a = j ∨ a = k

/-- A forward failure at `x` of type `{a, c}`, third direction `b`: `a`, `b`, `c` are distinct,
and every vertex of the unit cube at `x` on `{a, b, c}` is legal except `x + e a + e c`, which is
illegal. -/
def FwdFailure (S : VSys Θ) (x : Θ → ℕ) (a b c : Θ) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    (∀ A ⊆ ({a, b, c} : Finset Θ), A ≠ {a, c} → S.legal (up x A)) ∧ ¬ S.legal (up x {a, c})

/-- No forward failure of type `{a, c}` at a point reached from the origin. -/
def NoType (S : VSys Θ) (a c : Θ) : Prop :=
  ∀ x, Reached S x → ∀ b, ¬ FwdFailure S x a b c

/-- `x` is a forward-failure base. -/
def FailureBase (S : VSys Θ) (x : Θ → ℕ) : Prop := ∃ a b c, FwdFailure S x a b c

/-- First-step cancellation in the direction `a`. -/
def CancelDir (S : VSys Θ) (a : Θ) : Prop :=
  ∀ u v : List Θ, Flips S (a :: u) (a :: v) → Flips (S.shift (vec [a])) u v

/-- `a` is a first letter of the class of `r`. -/
def FirstLetter (S : VSys Θ) (r : List Θ) (a : Θ) : Prop := ∃ y, Flips S r (a :: y)

end Defs

section Complexes

variable {Θ : Type*} [LinearOrder Θ]

/-- Every integral cycle of `K(0, t)` is a boundary. -/
def KoszulExact (S : VSys Θ) (t : Θ → ℕ) : Prop :=
  ∀ z : KCell S t →₀ ℤ, kbd z = 0 → ∃ w, kbd w = z

/-- `K(0, t)` has an integral contracting homotopy. -/
def KoszulContractible (S : VSys Θ) (t : Θ → ℕ) : Prop :=
  ∃ H : (KCell S t →₀ ℤ) →ₗ[ℤ] (KCell S t →₀ ℤ), ∀ z, kbd (H z) + H (kbd z) = z

end Complexes

end Minerva.Experiments.RunKoszul

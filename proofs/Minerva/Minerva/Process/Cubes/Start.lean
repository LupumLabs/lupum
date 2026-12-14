import Minerva.Process.Cubes.Forward

/-!
# Vector systems: first steps and the count at the source

## The question

Three threads and the top-filling axiom (`CubeAxiom`: three legal squares at `x` close to a
cube): do the classes of runs to a target satisfy the count recursion over legal cubes (`I2`,
register Q513 (b))? Right cancellation fails there (by finite search, not proved here), so the
proof of the forward case in `Count`, which reads a class by its last steps, does not apply. The
subtree reads a class by its first steps instead and takes the count at the source.

## What the module owns

* `LeftCancel`: a first step cancels.
* `StartsSquare`: two first steps of a class over a legal vertex are the two orders of a square
  that starts the class.
* `StartCube`: the cube at the origin in the directions `A` is legal.
* `J2`: the count recursion over the legal cubes at the source.

## Proved in the subtree

No theorem here. With three threads and `CubeAxiom`: `leftCancel_of_cubeAxiom_three` and
`startsSquare_of_cubeAxiom_three` in `FirstStep`; `J2_of_start_three` in `StartCount`, from
cancellation and start squares at every shift; `J2_of_cubeAxiom_three` and
`I2_of_cubeAxiom_three` in `Three`. For any finite type of threads: `J2_of_local` in
`StartCount` (the class by class form of `J2` gives `J2`), `I2_of_J2`, `J2_of_I2` in
`Transpose` (`J2` at every shift iff `I2` at every shift), and `I2Local_of_J2Local` in `Fine`
(with cancellation, the class by class form at every shift gives `I2Local`). With `CubeAxiom` and
every pair graph chordal (`Chordal`), for any finite type of threads: `leftCancel_of_chordal`
and `startsSquare_of_chordal` in `ChordalStep`; `J2_of_start_chordal` in `ChordalCount`;
`J2_of_chordal` and `I2_of_chordal` in `ChordalAll`; `I2Local_of_chordal` in `Fine`, and with
three threads `I2Local_of_cubeAxiom_three`.

## Not claimed

* `I2` under `CubeAxiom` alone for more than three threads; four threads refute it
  (`fourCycle_not_I2` in `Exhibits`).
-/

namespace Minerva.Process.Cubes

variable {Θ : Type*} [DecidableEq Θ] (S : VSys Θ)

/-- A first step cancels: the class of `a :: u` fixes the class of `u` seen from `e a`. -/
def LeftCancel : Prop := ∀ (a : Θ) (u v : List Θ), Flips S (a :: u) (a :: v) →
  Flips (S.shift (vec [a])) u v

/-- Two first steps of one class, over a legal `e a + e b`, are the two orders of a square that
starts the class. -/
def StartsSquare : Prop := ∀ (a b : Θ) (u v : List Θ), a ≠ b → Flips S (a :: u) (b :: v) →
  S.legal (vec [a, b]) →
    ∃ y, Flips (S.shift (vec [a])) u (b :: y) ∧ Flips (S.shift (vec [b])) v (a :: y)

/-- The cube at the origin in the directions `A` is legal. -/
def StartCube (A : Finset Θ) : Prop := ∀ B, B ⊆ A → S.legal (up 0 B)

open Classical in
/-- The count recursion over the legal cubes at the source: for every target `t ≠ 0`,
`classes S t` is the sum, over the nonempty `A` with a legal start cube and `t` positive on `A`,
of `(-1) ^ (|A| + 1)` times the classes from the top of the cube to `t`. -/
def J2 [Fintype Θ] : Prop := ∀ t : Θ → ℕ, t ≠ (fun _ => 0) →
  (classes S t : ℤ) =
    ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter fun A =>
        A.Nonempty ∧ StartCube S A ∧ ∀ i ∈ A, 0 < t i,
      (-1) ^ (A.card + 1) * (classes (S.shift (up 0 A)) (down t A) : ℤ)

end Minerva.Process.Cubes

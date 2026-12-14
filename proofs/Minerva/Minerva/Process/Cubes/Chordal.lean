import Minerva.Process.Cubes.StartCount

/-!
# Vector systems: chordal pair graphs

## The question

With three threads the top-filling axiom (`CubeAxiom`) gives the count (`I2_of_cubeAxiom_three`
in `Three`). That proof uses three threads at one point: a walk of first letters with no
shortening is short. With four threads the axiom is not enough. Is it enough, for any number of
threads, when the pairs of first steps that can be taken in both orders form a chordal graph at
every legal vector?

## What the module owns

* `PairAdj S a b`: the pair graph at the origin; `a ≠ b`, and `e a`, `e b`, `e a + e b` are legal.
* `ChordalAt S`: every cycle of at least four distinct letters in the pair graph at the origin
  has a chord.
* `Chordal S`: the pair graph is chordal at every legal vector, seen from it (`VSys.shift`).
* `J2Local S`: the class by class form of `J2`; for every nonempty run, the nonempty legal start
  cubes that begin its class have alternating sum one.

At most three threads every pair graph is chordal (`chordal_of_card_le_three` in `ChordalStep`),
so the three-thread theorem of `Three` is a case of `I2_of_chordal` in `ChordalAll`. The
four-cycle exhibit shows that chordality cannot be dropped: `fourCycle` satisfies `CubeAxiom` and
not `I2` (`fourCycle_not_I2` in `Exhibits`), and its pair graph at the origin is the chordless
cycle `0, 2, 1, 3`.

## Proved in the subtree

No theorem here. Under `CubeAxiom` with `Chordal`, for any finite type of threads:
`leftCancel_of_chordal` and `startsSquare_of_chordal` in `ChordalStep`;
`J2Local_of_start_chordal` and `J2_of_start_chordal` in `ChordalCount`, from cancellation and
start squares at every shift; `J2_of_chordal` and `I2_of_chordal` in `ChordalAll`;
`J2Local_of_chordal` and `I2Local_of_chordal` in `Fine`.

## Not claimed

* That chordality is necessary for the count: it is sufficient, not necessary (by finite search,
  not proved here).
-/

namespace Minerva.Process.Cubes

variable {Θ : Type*} [DecidableEq Θ]

/-- The pair graph at the origin: two first steps that can be taken in both orders. -/
def PairAdj (S : VSys Θ) (a b : Θ) : Prop :=
  a ≠ b ∧ S.legal (vec [a]) ∧ S.legal (vec [b]) ∧ S.legal (vec [a, b])

/-- Every cycle of length at least four in the pair graph at the origin has a chord. -/
def ChordalAt (S : VSys Θ) : Prop :=
  ∀ (n : ℕ) (c : Fin (n + 4) → Θ), Function.Injective c →
    (∀ i : Fin (n + 4), PairAdj S (c i) (c (i + 1))) →
    ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ PairAdj S (c i) (c j)

/-- The pair graph is chordal at every legal vector. -/
def Chordal (S : VSys Θ) : Prop := ∀ x, S.legal x → ChordalAt (S.shift x)

open Classical in
/-- `J2` class by class: the legal cubes at the source that begin a class have Euler
characteristic one. -/
def J2Local [Fintype Θ] (S : VSys Θ) : Prop := ∀ r : List Θ, IsRun S r → r ≠ [] →
  ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter
      (fun A => A.Nonempty ∧ StartCube S A ∧ BeginsWith S r A),
    (-1 : ℤ) ^ (A.card + 1) = 1

end Minerva.Process.Cubes

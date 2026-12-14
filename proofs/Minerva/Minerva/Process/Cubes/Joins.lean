import Minerva.Process.Cubes.Chordal

/-!
# Vector systems: least common extensions of run classes

## The question

Two classes of runs from the origin have a common extension: do they have a least one? A class
`a` lies below the class of a run `q` (`Below S a q`) when some run of the class of `q` extends
`a`. A least common extension of `a` and `b` lies above both and below every run above both.

## What the module owns

* `HasJoinsUpTo S n`, `HasJoins S`: two classes with a common extension (of length at most `n`)
  have a least one. `AtomJoinsUpTo S n`: the same for two first steps.
* `DiamondFreeAt S`: no diamond in the pair graph at the origin (two first steps with two
  adjacent common neighbours are adjacent). `DiamondFree S`: none at any legal vector, seen from
  it. With `Chordal`, every pair graph is then a block graph (chordal, with no diamond).
* `diamondFree_shift`, `diamondFree_of_card_le_three`.

## The answer

Not in general: `diamondBox` (`1100` illegal in the box `1111`) satisfies `CubeAxiom` and
`Chordal`, its pair graph at the origin is a diamond, and its first steps 0 and 1 have the common
extensions `[2, 0, 1]` and `[3, 0, 1]` and no least one (`diamondBox_not_hasJoins` in
`JoinsExhibit`). Yes under the top-filling axiom when every pair graph is a block graph
(`hasJoins_of_block` in `JoinsAtoms`), so always with three threads
(`hasJoins_of_cubeAxiom_three`), and under the forward cube axiom (`hasJoins_of_forward` in
`JoinsGrid`). Least common extensions give greatest common prefixes (`hasMeets_of_hasJoins` in
`JoinsGrid`), so there the prefixes of a class form a lattice (`hasMeets_of_block`,
`hasMeets_of_cubeAxiom_three`).

The route, by induction on the length of the common extension. With left cancellation, least
common extensions of first steps at every shift give those of classes (`hasJoinsUpTo_succ`,
`hasJoins_of_atoms` in `JoinsGrid`). Under block pair graphs two reduced walks with the same ends
are equal (`walk_unique` in `JoinsAtoms`), so every common extension of two first steps begins
with every letter of the reduced walk between them, and their least common extension is built
along it from shorter classes (`atomJoinsUpTo_succ_of_block`).

## Not claimed

* That block pair graphs are necessary. A diamond can occur where least common extensions exist:
  the box `1111` with `1100`, `1110`, `1101` and `1111` illegal satisfies `CubeAxiom` and
  `Chordal`, its pair graph at the origin is a diamond, and no run takes both 0 and 1 (by hand,
  not proved here).
* Novelty. Under the forward cube axiom the statement is of the kind known for complemented
  presentations (word reversing); not cited.
-/

namespace Minerva.Process.Cubes

variable {Θ : Type*} [DecidableEq Θ]

/-- Two classes with a common extension of length at most `n` have a least common extension. -/
def HasJoinsUpTo (S : VSys Θ) (n : ℕ) : Prop :=
  ∀ k a b : List Θ, k.length ≤ n → IsRun S k → Below S a k → Below S b k →
    ∃ l, Below S a l ∧ Below S b l ∧ ∀ q, IsRun S q → Below S a q → Below S b q → Below S l q

/-- Two classes with a common extension have a least one. -/
def HasJoins (S : VSys Θ) : Prop :=
  ∀ k a b : List Θ, IsRun S k → Below S a k → Below S b k →
    ∃ l, Below S a l ∧ Below S b l ∧ ∀ q, IsRun S q → Below S a q → Below S b q → Below S l q

/-- Two first steps with a common extension of length at most `n` have a least one. -/
def AtomJoinsUpTo (S : VSys Θ) (n : ℕ) : Prop :=
  ∀ (k : List Θ) (a b : Θ), k.length ≤ n → IsRun S k → Below S [a] k → Below S [b] k →
    ∃ l, Below S [a] l ∧ Below S [b] l ∧
      ∀ q, IsRun S q → Below S [a] q → Below S [b] q → Below S l q

/-- No diamond in the pair graph at the origin: two first steps with two adjacent common
neighbours are adjacent. -/
def DiamondFreeAt (S : VSys Θ) : Prop :=
  ∀ a b c d : Θ, a ≠ b → PairAdj S a c → PairAdj S a d → PairAdj S b c → PairAdj S b d →
    PairAdj S c d → PairAdj S a b

/-- No diamond in the pair graph at any legal vector. With `Chordal`: every pair graph is a
block graph. -/
def DiamondFree (S : VSys Θ) : Prop := ∀ x, S.legal x → DiamondFreeAt (S.shift x)

variable (S : VSys Θ)

/-- No diamond is seen from every vector. -/
theorem diamondFree_shift (h : DiamondFree S) (x : Θ → ℕ) : DiamondFree (S.shift x) := by
  intro y hy
  rw [shift_shift]
  exact h (x + y) hy

/-- At most three threads: a diamond has four distinct letters. -/
theorem diamondFree_of_card_le_three [Fintype Θ] (h : Fintype.card Θ ≤ 3) : DiamondFree S := by
  intro x _ a b c d hab hac had hbc hbd hcd
  exfalso
  have hl : [a, b, c, d].Nodup := by
    simp [hab, hac.1, had.1, hbc.1, hbd.1, hcd.1]
  have := hl.length_le_card
  simp only [List.length_cons, List.length_nil] at this
  omega

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.diamondFree_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.diamondFree_shift

/-- info: 'Minerva.Process.Cubes.diamondFree_of_card_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.diamondFree_of_card_le_three

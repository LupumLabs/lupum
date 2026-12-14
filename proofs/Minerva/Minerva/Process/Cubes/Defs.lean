import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Lex
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Vector systems: definitions and properties of run classes

## The question

A vector system is a set of legal position vectors over a type of threads (register Q498,
Q513). Runs are words whose prefix vectors are legal; a flip exchanges two adjacent steps of
different threads between two runs; a class is a flip class of runs to a target. Which
local axioms on the legal set give: classes as linear-extension sets (`I1`), the count
recursion over legal cubes (`I2`), the local least-run test (`I3`)?

## What the module owns

* `vec`, `VSys`, `IsRun`, `Flip`, `Flips`, `Reached`, `up`, `down`, `Cube`: systems, runs, flips
  and legal cubes.
* `CubeAxiom` (the top-filling axiom: three legal squares at `x` close to a cube),
  `ForwardCube` and `InverseCube` (Droste's cube axioms), `Stable` (both).
* `Below`, `EndsWith`, `RunsTo`, `Class`, `classes`, `fiber`: classes, their order and their
  ending cubes.
* Properties of a system, each a `Prop`: `I1` (through `Before`, `DepOrder`, `LinExt`), `I2`,
  `I2Local`, `RightCancel`, `EndsSquare`, `HasMeets`, `Cone`, and `I3` (through `LeastInClass`,
  `MoveMinimal`).
* `box`, `box100`, `box110`, `fourCycle`: one-step boxes with listed illegal vectors.

## Proved in the subtree

No theorem here. From `ForwardCube` alone: the count, `I2Local_of_forward` and `I2_of_forward`
in `Count` (register Q513 (a)); right cancellation, `rightCancel_of_forward` in `Forward`; the
upward diamond, `diamond_of_forward` and `upward_diamond` in `Forward`; meets of prefix classes,
`hasMeets_of_forward` in `Count`; the least-run test, `I3_of_forward` in `Least`. `Local` proves
that `I2Local` gives `I2` (`I2_of_I2Local`) and that `Cone` with `RightCancel` gives `I2Local`
(`I2Local_of_cone`). `Exhibits` proves that `CubeAxiom` gives none of `ForwardCube`, `I1`, `I3`,
`I2`, and that `ForwardCube` does not give `I1`; `Collinear`, that `ForwardCube` does not give
`Cone`. With three threads, though, `CubeAxiom` gives `I2`: `I2_of_cubeAxiom_three` in `Three`
(register Q513 (b)), through the count at the source (`Start`). With every pair graph chordal it
gives `I2` for any number of threads (`I2_of_chordal` in `ChordalAll`, `Chordal`), and `I2Local`
(`I2Local_of_chordal` in `Fine`, by inversion over classes; with three threads
`I2Local_of_cubeAxiom_three`). Semaphore programs with at most two waiters per semaphore satisfy
`CubeAxiom` (`cubeAxiom_of_twoWaiters` in `Semaphores`). Classes and reachability factor over a
cut thread (`classes_split`, `reached_split` in `Split`). Two classes with a common extension
have a least one under `CubeAxiom` with every pair graph a block graph (`hasJoins_of_block` in
`JoinsAtoms`, `Joins`), so always with three threads (`hasJoins_of_cubeAxiom_three`), and under
`ForwardCube` (`hasJoins_of_forward` in `JoinsGrid`); not under `CubeAxiom` with `Chordal` alone
(`diamondBox_not_hasJoins` in `JoinsExhibit`). Wherever `I2` holds, a table of the count
recursion counts classes (`eulerTable_eq_classes` in `Euler`). A pair graph is chordal iff it has
a perfect elimination order (`chordalAt_iff_elimination` in `Dirac`, from Dirac's theorem). A
search that selects a source set after every selected run keeps every class of maximal runs
(`selected_of_source` in `Reduce`); stubborn sets are source sets, and closed thread sets of a
semaphore program are stubborn (`stubborn_of_closed` in `ReduceSem`). A system determined by pairs
is `Stable` and satisfies `CubeAxiom` (`stable_of_pairDetermined` in `PairSys`); every lock
program is one (`pairDetermined_lockSys` in `Process/Deadlock/LockSys`).

## Open, or not proved here

* `Stable` gives `I1` (in print: Bracho, Droste and Kuske, Theoretical Computer Science 174
  (1997), Cor. 4.9; not proved here), and its converse, `I1` gives `Stable`.
-/

namespace Minerva.Process.Cubes

open Relation

variable {Θ : Type*} [DecidableEq Θ]

/-- The position vector of a word. -/
def vec (r : List Θ) : Θ → ℕ := fun i => r.count i

/-- A vector system: a legality predicate on position vectors. -/
structure VSys (Θ : Type*) where
  legal : (Θ → ℕ) → Prop

section Defs

variable (S : VSys Θ)

/-- Every prefix vector is legal. -/
def IsRun (r : List Θ) : Prop := ∀ u ∈ r.inits, S.legal (vec u)

/-- Exchange of adjacent steps of different threads; both words are runs. -/
inductive Flip : List Θ → List Θ → Prop
  | mk (u w : List Θ) (i j : Θ) : i ≠ j → IsRun S (u ++ i :: j :: w) →
      IsRun S (u ++ j :: i :: w) → Flip (u ++ i :: j :: w) (u ++ j :: i :: w)

abbrev Flips : List Θ → List Θ → Prop := ReflTransGen (Flip S)

def Reached (x : Θ → ℕ) : Prop := ∃ r, IsRun S r ∧ vec r = x

/-- `x + 1_A`. -/
def up (x : Θ → ℕ) (A : Finset Θ) : Θ → ℕ := fun i => if i ∈ A then x i + 1 else x i

/-- `t - 1_A`. -/
def down (t : Θ → ℕ) (A : Finset Θ) : Θ → ℕ := fun i => if i ∈ A then t i - 1 else t i

/-- The cube below `t` in the directions `A` is legal. -/
def Cube (t : Θ → ℕ) (A : Finset Θ) : Prop :=
  (∀ i ∈ A, 0 < t i) ∧ ∀ B, B ⊆ A → S.legal (down t B)

/-! ## Local axioms -/

/-- The top-filling axiom (of the prompt): three legal squares at `x` close to a cube. -/
def CubeAxiom : Prop :=
  ∀ x (i j k : Θ), i ≠ j → j ≠ k → i ≠ k → S.legal (up x {i, j}) → S.legal (up x {i, k}) →
    S.legal (up x {j, k}) → S.legal (up x {i, j, k})

/-- Droste's cube axiom: no 3-cube at a reached `x` whose only illegal vertex is
`x + e a + e c`. -/
def ForwardCube : Prop :=
  ∀ x, Reached S x → ∀ a b c : Θ, a ≠ b → b ≠ c → a ≠ c →
    (∀ A ⊆ ({a, b, c} : Finset Θ), A ≠ {a, c} → S.legal (up x A)) → S.legal (up x {a, c})

/-- Droste's inverse cube axiom: no 3-cube at a reached `x` whose only illegal
vertex is `x + e b`. -/
def InverseCube : Prop :=
  ∀ x, Reached S x → ∀ a b c : Θ, a ≠ b → b ≠ c → a ≠ c →
    (∀ A ⊆ ({a, b, c} : Finset Θ), A ≠ {b} → S.legal (up x A)) → S.legal (up x {b})

def Stable : Prop := ForwardCube S ∧ InverseCube S

/-! ## Classes, their order, their ends -/

/-- Some run of the class of `q` extends `r`. -/
def Below (r q : List Θ) : Prop := ∃ v, Flips S (r ++ v) q

/-- The class of `r` ends with the legal cube `A`. -/
def EndsWith (r : List Θ) (A : Finset Θ) : Prop :=
  Cube S (vec r) A ∧ ∃ u v : List Θ, v.Nodup ∧ v.toFinset = A ∧ Flips S r (u ++ v)

def RunsTo (t : Θ → ℕ) : Type _ := {r : List Θ // IsRun S r ∧ vec r = t}

/-- Classes of runs to `t`. -/
def Class (t : Θ → ℕ) : Type _ := Quot fun a b : RunsTo S t => Flip S a.1 b.1

noncomputable def classes (t : Θ → ℕ) : ℕ := Nat.card (Class S t)

/-- The classes at `down (vec r) A` that reach the class of `r` through the cube `A`. -/
noncomputable def fiber (r : List Θ) (A : Finset Θ) : ℕ :=
  Nat.card {c : Class S (down (vec r) A) // ∃ a : RunsTo S (down (vec r) A),
    Quot.mk _ a = c ∧ ∃ v : List Θ, v.Nodup ∧ v.toFinset = A ∧ Flips S (a.1 ++ v) r}

/-! ## Properties of a system -/

/-- Event `(i, n)` is the `n`-th step of `i`, from 0; it occurs before `f` in `r`. -/
def Before (r : List Θ) (e f : Θ × ℕ) : Prop :=
  ∃ u ∈ r.inits, e.2 < u.count e.1 ∧ u.count f.1 ≤ f.2

/-- Before in every run of the class. -/
def DepOrder (r : List Θ) (e f : Θ × ℕ) : Prop := ∀ q, Flips S r q → Before q e f

/-- A word with the steps of `r` that respects the dependence order of its class. -/
def LinExt (r w : List Θ) : Prop :=
  w.Perm r ∧ ∀ e f, e.2 < r.count e.1 → f.2 < r.count f.1 → DepOrder S r e f → Before w e f

/-- I1: a class is the set of linear extensions of its dependence order. -/
def I1 : Prop := ∀ r w : List Θ, IsRun S r → (Flips S r w ↔ LinExt S r w)

open Classical in
/-- I2: the count recursion over the legal cubes below the target. -/
def I2 [Fintype Θ] : Prop := ∀ t : Θ → ℕ, t ≠ (fun _ => 0) →
  (classes S t : ℤ) =
    ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter fun A => A.Nonempty ∧ Cube S t A,
      (-1) ^ (A.card + 1) * (classes S (down t A) : ℤ)

open Classical in
/-- I2 class by class: the cubes that end a class, counted with their fibers,
have Euler characteristic one. -/
def I2Local [Fintype Θ] : Prop := ∀ r : List Θ, IsRun S r → r ≠ [] →
  ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter fun A => A.Nonempty ∧ Cube S (vec r) A,
    (-1 : ℤ) ^ (A.card + 1) * (fiber S r A : ℤ) = 1

/-- A last step cancels. -/
def RightCancel : Prop := ∀ (r q : List Θ) (i : Θ), IsRun S (r ++ [i]) → IsRun S (q ++ [i]) →
  Flips S (r ++ [i]) (q ++ [i]) → Flips S r q

/-- Two ends of a class are the two ends of a legal square of the class. -/
def EndsSquare : Prop := ∀ (r : List Θ) (i j : Θ), i ≠ j → IsRun S r →
  (∃ u, Flips S r (u ++ [i])) → (∃ u, Flips S r (u ++ [j])) →
    ∃ u, Flips S r (u ++ [i, j]) ∧ IsRun S (u ++ [j, i])

/-- Two prefixes of a class have a greatest common prefix class. -/
def HasMeets : Prop := ∀ r a b : List Θ, IsRun S r → Below S a r → Below S b r →
  ∃ m, Below S m a ∧ Below S m b ∧ ∀ n, Below S n a → Below S n b → Below S n m

/-- The ending cubes of a class form a cone: one last step joins every ending cube. -/
def Cone : Prop := ∀ r : List Θ, IsRun S r → r ≠ [] →
  ∃ i, ∀ A, EndsWith S r A → EndsWith S r (insert i A)

section Least

variable [LinearOrder Θ]

def LeastInClass (r : List Θ) : Prop := ∀ w, Flips S r w → r ≤ w

/-- No step moves left past a block, through legal vectors, to a smaller word. -/
def MoveMinimal (r : List Θ) : Prop :=
  ∀ u v (a : Θ) w, r = u ++ v ++ a :: w → a ∉ v → IsRun S (u ++ a :: v ++ w) →
    ¬ (u ++ a :: v ++ w < r)

/-- I3: the least run of a class is the move-minimal one. -/
def I3 : Prop := ∀ r : List Θ, IsRun S r → (LeastInClass S r ↔ MoveMinimal S r)

end Least

end Defs

/-! ## Exhibits -/

/-- One-step threads with the listed vectors illegal. -/
def box {K : ℕ} (illegal : List (Fin K → ℕ)) : VSys (Fin K) :=
  ⟨fun x => (∀ i, x i ≤ 1) ∧ x ∉ illegal⟩

/-- `100` illegal: `CubeAxiom` and `ForwardCube` hold, I1 fails. -/
def box100 : VSys (Fin 3) := box [![1, 0, 0]]

/-- `110` illegal: `CubeAxiom` holds, `ForwardCube` and I3 fail. -/
def box110 : VSys (Fin 3) := box [![1, 1, 0]]

/-- `1100` and `0011` illegal: `CubeAxiom` holds, I2 fails. -/
def fourCycle : VSys (Fin 4) := box [![1, 1, 0, 0], ![0, 0, 1, 1]]

end Minerva.Process.Cubes

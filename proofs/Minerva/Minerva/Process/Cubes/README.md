# Vector systems and their cube axioms

`Minerva.Process.Cubes` reads runs up to exchange in a vector system (register Q498, Q513). A
`VSys Θ` is a legality predicate on position vectors `Θ → ℕ`; a run (`IsRun`) is a word of thread
names whose every prefix has a legal vector; a `Flip` exchanges two adjacent steps of different
threads between two runs; a class is a flip class of runs to a target, and `classes S t` counts
the classes of runs to `t`. The question is which local axioms on the legal set give the count
recursion over legal cubes (`I2`), classes as linear-extension sets (`I1`) and the local
least-run test (`I3`). From Droste's forward cube axiom alone (`ForwardCube`: no 3-cube at a
reached vector whose only illegal vertex is `x + e a + e c`), `Count` proves the count and
`Least` the least-run test. With three threads and the top-filling axiom (`CubeAxiom`), `Three`
proves the count from the first steps of a class (Q513 (b)); with every pair graph chordal,
`ChordalAll` proves it for any number of threads, and `Fine` proves it class by class at the
target. Two classes with a common extension have a least one under the top-filling axiom when
every pair graph is a block graph (`JoinsAtoms`), and under the forward axiom (`JoinsGrid`), but
not in general: a box whose pair graph at the origin is a diamond has none (`JoinsExhibit`).
`Euler` says what a table of the count recursion must satisfy to count classes, and `Dirac` that
greedy elimination decides chordality. Semaphore programs with at most two waiters per semaphore
satisfy the top-filling axiom (`Semaphores`). For any system, classes and reachability factor
over a cut thread (`Split`). A search that selects a source set after every selected run keeps
every class of maximal runs, so it reaches every dead vector (`Reduce`); closed thread sets are a
static test for semaphore programs (`ReduceSem`, `ReduceExhibit`). A system whose legality is a
conjunction of conditions on one and on two threads satisfies both of Droste's cube axioms and
the top-filling axiom (`PairSys`); every lock program is one (`Process/Deadlock/LockSys`).

`SquareOrders` proves that violating a repeated or missing overlap implication yields two
adjacent-irreducible length-three paths in one flip class. `SquareOrderObstruction` proves that
every legal shift of the 28-point RQ721b table satisfies the forward cube axiom. For each
square orientation, some legal base has a length-three flip class with two distinct
adjacent-irreducible representatives. The 18 necessary implications form an inclusion-minimal
unsatisfiable Boolean formula. The increasing orientation on the full three-dimensional unit
cube gives a positive control.

## State

31 modules, 11,005 Lean lines, no `sorry`, no `native_decide`, no `set_option`. Every public theorem
is guarded in its own file (445 `#guard_msgs` blocks on `#print axioms`, and five on `#eval` in
`ReduceExhibit`). The axiom guards restrict theorem dependencies to `propext`,
`Classical.choice` and `Quot.sound`.
`Exhibits`, `Collinear`, `Semaphores`, `JoinsExhibit`, `ReduceExhibit` and
`SquareOrderObstruction` check finite cases by `decide +kernel`. `ReduceExhibit` also records
two searches by `#eval` and `#guard`.

The subtree's external imports come from Mathlib (`Defs` seven modules, `Local` four,
`ChordalCount` two, `Exhibits` one, `Collinear` one, `Forward` one, `Transpose` one, `Fine` one,
`JoinsExhibit` one). `Process/Deadlock/LockSys` imports the subtree, linking the two subjects.
The `Minerva.Process.*` glob builds the subtree independently of the `Process.lean` root. The two
square-order modules depend on `Forward` and `SquareOrders`, respectively.

## Theorems

```
theorem I2_of_forward [Fintype Θ] (h : ForwardCube S) : I2 S
theorem I2Local_of_forward [Fintype Θ] (h : ForwardCube S) : I2Local S
theorem hasMeets_of_forward (h : ForwardCube S) : HasMeets S
theorem rightCancel_of_forward (h : ForwardCube S) : RightCancel S
theorem diamond_of_forward (h : ForwardCube S) {r x : List Θ} {a b : Θ} (hab : a ≠ b)
    (hr : IsRun S r) (ha : Below S (x ++ [a]) r) (hb : Below S (x ++ [b]) r) :
    IsRun S (x ++ [a, b]) ∧ IsRun S (x ++ [b, a]) ∧ Below S (x ++ [a, b]) r
theorem I2_of_I2Local [Fintype Θ] (h : I2Local S) : I2 S
theorem I2Local_of_cone [Fintype Θ] (cone : Cone S) (cancel : RightCancel S) : I2Local S
theorem I3_of_forward [LinearOrder Θ] (h : ForwardCube S) : I3 S

theorem I2_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) : I2 S
theorem J2_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) : J2 S
theorem leftCancel_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) : LeftCancel S
theorem startsSquare_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) : StartsSquare S
theorem J2_of_start_three (S : VSys (Fin 3)) (h : CubeAxiom S)
    (cancel : ∀ x, LeftCancel (S.shift x)) (square : ∀ x, StartsSquare (S.shift x)) : J2 S
theorem J2_of_local [Fintype Θ] (cancel : ∀ x, LeftCancel (S.shift x))
    (loc : ∀ r : List Θ, IsRun S r → r ≠ [] →
      ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter
          (fun A => A.Nonempty ∧ StartCube S A ∧ ∀ i ∈ A, 0 < vec r i),
        (-1 : ℤ) ^ (A.card + 1) * (if BeginsWith S r A then 1 else 0) = 1) : J2 S
theorem I2_of_J2 [Fintype Θ] (h : ∀ x, J2 (S.shift x)) : I2 S
theorem J2_of_I2 [Fintype Θ] (h : ∀ x, I2 (S.shift x)) : J2 S

theorem I2_of_chordal (S : VSys Θ) [Fintype Θ] (cube : CubeAxiom S) (ch : Chordal S) : I2 S
theorem J2_of_chordal (S : VSys Θ) [Fintype Θ] (cube : CubeAxiom S) (ch : Chordal S) : J2 S
theorem leftCancel_of_chordal (S : VSys Θ) (cube : CubeAxiom S) (ch : Chordal S) : LeftCancel S
theorem startsSquare_of_chordal (S : VSys Θ) (cube : CubeAxiom S) (ch : Chordal S) :
    StartsSquare S
theorem chordal_shift (S : VSys Θ) (h : Chordal S) (x : Θ → ℕ) : Chordal (S.shift x)
theorem chordal_of_card_le_three (S : VSys Θ) [Fintype Θ] (h : Fintype.card Θ ≤ 3) : Chordal S
theorem J2Local_of_start_chordal (S : VSys Θ) [Fintype Θ] (cube : CubeAxiom S)
    (ch : Chordal S) (cancel : ∀ x, LeftCancel (S.shift x))
    (square : ∀ x, StartsSquare (S.shift x)) : J2Local S
theorem J2_of_start_chordal (S : VSys Θ) [Fintype Θ] (cube : CubeAxiom S)
    (ch : Chordal S) (cancel : ∀ x, LeftCancel (S.shift x))
    (square : ∀ x, StartsSquare (S.shift x)) : J2 S
theorem euler_chordal [DecidableEq α] (symm : ∀ a b, adj a b → adj b a) (irrefl : ∀ a, ¬ adj a a)
    (chordal : ∀ (n : ℕ) (c : Fin (n + 4) → α), Function.Injective c →
      (∀ i, adj (c i) (c (i + 1))) →
      ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ adj (c i) (c j))
    {V : Finset α} (hne : V.Nonempty) (hc : GConn adj V) :
    ∑ A ∈ V.powerset.filter (fun A => A.Nonempty ∧ GClique adj A),
      (-1 : ℤ) ^ (A.card + 1) = 1

theorem I2Local_of_J2Local [Fintype Θ] (cancel : ∀ x, LeftCancel (S.shift x))
    (loc : ∀ x, J2Local (S.shift x)) : I2Local S
theorem J2Local_of_chordal [Fintype Θ] (cube : CubeAxiom S) (ch : Chordal S) : J2Local S
theorem I2Local_of_chordal [Fintype Θ] (cube : CubeAxiom S) (ch : Chordal S) : I2Local S
theorem I2Local_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) : I2Local S

theorem hasJoins_of_block (S : VSys Θ) (cube : CubeAxiom S) (ch : Chordal S)
    (dia : DiamondFree S) : HasJoins S
theorem hasJoins_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) : HasJoins S
theorem hasJoins_of_forward (S : VSys Θ) (h : ForwardCube S) : HasJoins S
theorem hasJoins_of_atoms (S : VSys Θ) (cancel : ∀ x, LeftCancel (S.shift x))
    (atoms : ∀ x n, AtomJoinsUpTo (S.shift x) n) : HasJoins S
theorem atomJoinsUpTo_succ_of_block (S : VSys Θ) (cube : CubeAxiom S) (ch : Chordal S)
    (dia : DiamondFree S) (n : ℕ) (ih : ∀ x, HasJoinsUpTo (S.shift x) n) :
    AtomJoinsUpTo S (n + 1)
theorem hasMeets_of_hasJoins (S : VSys Θ) (h : HasJoins S) : HasMeets S
theorem hasMeets_of_block (S : VSys Θ) (cube : CubeAxiom S) (ch : Chordal S)
    (dia : DiamondFree S) : HasMeets S
theorem hasMeets_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) : HasMeets S
theorem diamondFree_of_card_le_three (S : VSys Θ) [Fintype Θ] (h : Fintype.card Θ ≤ 3) :
    DiamondFree S
theorem diamondBox_cubeAxiom : CubeAxiom diamondBox
theorem diamondBox_chordal : Chordal diamondBox
theorem diamondBox_not_hasJoins : ¬ HasJoins diamondBox

theorem isEulerTable_unique (S : VSys Θ) [Fintype Θ] {f g : (Θ → ℕ) → ℤ}
    (hf : IsEulerTable S f) (hg : IsEulerTable S g) : f = g
theorem eulerTable_eq_classes (S : VSys Θ) [Fintype Θ] (h : I2 S) {f : (Θ → ℕ) → ℤ}
    (hf : IsEulerTable S f) (t : Θ → ℕ) : f t = classes S t
theorem eulerTable_eq_classes_of_chordal (S : VSys Θ) [Fintype Θ] (cube : CubeAxiom S)
    (ch : Chordal S) {f : (Θ → ℕ) → ℤ} (hf : IsEulerTable S f) (t : Θ → ℕ) :
    f t = classes S t
theorem eulerTable_eq_classes_three (S : VSys (Fin 3)) (cube : CubeAxiom S)
    {f : (Fin 3 → ℕ) → ℤ} (hf : IsEulerTable S f) (t : Fin 3 → ℕ) : f t = classes S t
theorem chordalAt_of_elimination (S : VSys Θ) (rank : Θ → ℕ) (hinj : Function.Injective rank)
    (hsimp : ∀ v a b, PairAdj S v a → PairAdj S v b → rank v < rank a → rank v < rank b →
      a ≠ b → PairAdj S a b) : ChordalAt S

theorem classes_split (S : VSys Θ) (X Y : Finset Θ) (cover : ∀ i, i ∈ X ∨ i ∈ Y)
    (cut : (X ∩ Y).card ≤ 1) (h : Splits S X Y) (t : Θ → ℕ) :
    classes S t = classes (S.restrict X) (mask X t) * classes (S.restrict Y) (mask Y t)
theorem reached_split (S : VSys Θ) (X Y : Finset Θ) (cover : ∀ i, i ∈ X ∨ i ∈ Y)
    (cut : (X ∩ Y).card ≤ 1) (h : Splits S X Y) (t : Θ → ℕ) :
    Reached S t ↔ Reached (S.restrict X) (mask X t) ∧ Reached (S.restrict Y) (mask Y t)

theorem cubeAxiom_of_twoWaiters [Fintype Θ] (p : SemProgram Θ Sem) (h : p.TwoWaiters) :
    CubeAxiom p.toVSys
theorem I2_of_twoWaiters (p : SemProgram (Fin 3) Sem) (h : p.TwoWaiters) : I2 p.toVSys

theorem exists_simplicial [DecidableEq α] (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hch : ∀ (n : ℕ) (c : Fin (n + 4) → α), Function.Injective c →
      (∀ i : Fin (n + 4), R (c i) (c (i + 1))) →
        ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ R (c i) (c j))
    (V : Finset α) (hV : V.Nonempty) :
    ∃ v ∈ V, ∀ a ∈ V, ∀ b ∈ V, R v a → R v b → a ≠ b → R a b
theorem chordalAt_iff_elimination [Fintype Θ] (S : VSys Θ) :
    ChordalAt S ↔ ∃ rank : Θ → ℕ, Function.Injective rank ∧
      ∀ v a b, PairAdj S v a → PairAdj S v b → rank v < rank a → rank v < rank b → a ≠ b →
        PairAdj S a b

theorem selected_of_source (h : ∀ z, Selected S amp z → Source (S.shift (vec z)) (amp (vec z))) :
    ∀ r, Maximal S r → ∃ r', Flips S r r' ∧ Selected S amp r'
theorem source_of_selected (h : ∀ r, Maximal S r → ∃ r', Flips S r r' ∧ Selected S amp r') :
    Source S (amp (vec []))
theorem source_of_stubborn {A : Set Θ} (h : Stubborn S A) : Source S A
theorem selectedReached_iff_of_dead
    (h : ∀ z, Selected S amp z → Source (S.shift (vec z)) (amp (vec z)))
    (x : Θ → ℕ) (hd : ∀ i, ¬ S.legal (x + vec [i])) : SelectedReached S amp x ↔ Reached S x
theorem dead_unique_of_subsingleton
    (h : ∀ z, Selected S amp z → Source (S.shift (vec z)) (amp (vec z)))
    (hs : ∀ x, (amp x).Subsingleton) {x y : Θ → ℕ} (hx : Reached S x) (hy : Reached S y)
    (dx : ∀ i, ¬ S.legal (x + vec [i])) (dy : ∀ i, ¬ S.legal (y + vec [i])) : x = y
theorem SemProgram.stubborn_of_closed {x : Θ → ℕ} (hx : p.toVSys.legal x) {A : Set Θ}
    (h : p.Closed x A) : Stubborn (p.toVSys.shift x) A
theorem SemProgram.selected_of_guarded (cand : (Θ → ℕ) → Set Θ) :
    ∀ r, Maximal p.toVSys r →
      ∃ r', Flips p.toVSys r r' ∧ Selected p.toVSys (p.guarded cand) r'

theorem cubeAxiom_of_pairDetermined (h : PairDetermined S) : CubeAxiom S
theorem stable_of_pairDetermined (h : PairDetermined S) : Stable S
```

`I2 S` says that for every target `t ≠ 0`, `classes S t` is the sum, over the nonempty thread sets
`A` whose cube below `t` is legal (`Cube`), of `(-1) ^ (|A| + 1) * classes S (down t A)`.
`I2Local S` is the same count class by class: the cubes that end a class, counted with their
fibers, have Euler characteristic one. `I2_of_I2Local` is the double count; with right
cancellation every fiber is 0 or 1 (`fiber_cone`), so under `ForwardCube` the local count says
that the ending cubes of a class, the empty cube included, have alternating sum 0, proved by
induction on the length from a first step (`endSum_eq`). `HasMeets`: two prefixes of a class
have a greatest common prefix class. `flips_cancel_left` gives left cancellation and
`upward_diamond` the diamond with an equivalent second prefix. `I3 S`: for a linear order on the
threads, a run is least in its class iff no step moves left past a block, through legal vectors,
to a smaller word (`MoveMinimal`). Least implies move-minimal with no axiom (`flips_move_left`);
under `ForwardCube` the converse cancels the common prefix with a smaller run of the class and
moves the first differing letter to the front (`front_of_forward`).

Three threads under `CubeAxiom`: right cancellation fails (by finite search, not proved here:
fibers reach 4), so the count is taken at the source. `J2 S` says that for every `t ≠ 0`,
`classes S t` is the sum, over the nonempty `A` whose cube at the origin is legal (`StartCube`)
with `t` positive on `A`, of `(-1) ^ (|A| + 1)` times the classes to `down t A` seen from the top
`up 0 A`. `LeftCancel`: a first step cancels; `StartsSquare`: two first steps of a class over a
legal `e a + e b` start a square of it. With three threads `CubeAxiom` gives both, by induction on
the length over the first letters of a flip path (`phases_of_flips`). With cancellation at every
shift, the classes to `t` that begin with a legal start cube `A` are counted by the classes from
its top (`sum_beginsWith`), so `J2` follows from its class by class form (`J2_of_local`). On three
threads the start cubes that begin a class are its first letters, their legal pairs, and the
triangle when all three pairs are legal; no letter is isolated unless it is the only one, so the
alternating sum is one (`euler_three`). `I2_of_J2`: on the box below a target, `J2` at every
shift says `C * N = 1` for the matrix `N` of class counts and the signed matrix `C` of legal cubes,
so `N * C = 1`, which is `I2` at every shift.

Chordal pair graphs, any number of threads. `PairAdj S a b`: `a ≠ b` and `e a`, `e b`,
`e a + e b` are legal; `Chordal S`: at every legal vector, every cycle of at least four distinct
letters in the pair graph seen from it has a chord. A flip path from `a :: u` is read by its first
letters as a linked walk (`Linked`), shortened at the end by cancellation and squares at shorter
lengths (`reduce_walk`). In a chordal graph a reduced walk has no repeated letter and no chord
(`walk_far`), so a walk back to its first letter has one letter (cancellation) and a walk between
adjacent letters has two (the square). The start cubes that begin a class are the cliques of its
first letters (`begins_iff_pairs`), the first letters are connected in the pair graph
(`gConn_first`), and the cliques of a connected chordal graph have Euler characteristic one
(`euler_chordal`): that is `J2Local`, the class by class form of `J2`, and `J2` follows. With at
most three threads every pair graph is chordal (`chordal_of_card_le_three`), so `Three` is a case;
the pair graph of `fourCycle` at the origin is the chordless cycle `0, 2, 1, 3`, and `I2` fails
there.

The count class by class at the target. `I2Local_of_J2Local`: with cancellation at every shift,
`J2Local` at every shift gives `I2Local`, although a last step need not cancel. On the classes from
the origin to the box below a target, the matrix `Z` of prefix classes (`fineZ`) and the signed
matrix `C` of legal cubes between classes (`1 + fineD`) satisfy `C * Z = 1` (`fine_CZ`, from
`J2Local`), so `Z * C = 1`; its entry at the empty run and the target class is `I2Local`, the
classes that reach a class over a legal cube being counted by its fiber (`fine_count`).

Least common extensions. `HasJoins S`: two classes with a common extension have a least one.
`DiamondFree S`: at every legal vector, two first steps with two adjacent common neighbours in
the pair graph are adjacent; with `Chordal`, every pair graph is a block graph. With left
cancellation, least common extensions of first steps at every shift give those of classes, by
induction on the length of the common extension (`hasJoins_of_atoms`, through the grid
`hasJoinsUpTo_succ_of_prefixCancel`). Under `ForwardCube` the square of two first steps is their
least common extension and a common prefix cancels between runs, so the grid applies
(`hasJoins_of_forward`). Under block pair graphs two reduced walks with the same ends are equal
(`walk_unique`), so every common extension of two first steps begins with every letter of the
reduced walk between them, and their least common extension is built along it
(`atomJoinsUpTo_succ_of_block`). No pair graph on three threads has a diamond
(`diamondFree_of_card_le_three`). Least common extensions give greatest common prefixes
(`hasMeets_of_hasJoins`), so with three threads under `CubeAxiom` the prefixes of a class form a
lattice.

Tables of the count recursion. `IsEulerTable S f`: `f` is one at a legal origin, zero at an
illegal one, and at every other vector the alternating sum over the legal cubes below it. The
recursion has one solution, determined below a target by the legal vectors below it
(`isEulerTable_congr`); under `I2` it is the class count (`eulerTable_eq_classes`). So a program
whose table satisfies the recursion counts classes wherever `I2` holds, for instance under
`CubeAxiom` with `Chordal`, and a perfect elimination order of the pair graph at every legal
vector certifies `Chordal` (`chordalAt_of_elimination`). Conversely, by Dirac's theorem, every
nonempty set of vertices of a chordal graph has a simplicial vertex (`exists_simplicial`, by
strong induction on the set, away from a vertex not adjacent to all others), so greedy
elimination never stops early and a pair graph is chordal iff it has a perfect elimination order
(`chordalAt_iff_elimination`). No program is verified here.

Reductions. `Maximal S r`: no thread can step after the run `r`. A selection `amp` gives the
reduced runs (`Selected`), each step by a thread selected at the vector before it. `Source S A`:
every nonempty maximal run has, in its class, a run starting in `A`. If the selection after every
reduced run is a source set seen from there, every maximal run is flip-equivalent to a reduced
one (`selected_of_source`, by induction on the length), so the reduced search reaches exactly
the reached dead vectors, each at its depth; at the origin the condition is necessary
(`source_of_selected`). `Stubborn S A`: after every run of threads outside `A` some thread of
`A` can step, and no step outside `A` enables a thread of `A`; stubborn sets are source sets
(`source_of_stubborn`). The commutation clause of stubborn sets is free in a vector system. With
at most one selected thread everywhere, one dead vector at most is reached
(`dead_unique_of_subsingleton`). For semaphore programs, `SemProgram.Closed p x A` reads only the
next steps and the remaining words: a thread of `A` about to wait on `s` that can step needs no
later wait on `s` outside `A`, one that cannot needs no later signal on `s` outside `A`. Closed
sets are stubborn (`stubborn_of_closed`), so any candidate selection guarded by the test keeps
every class of maximal runs (`selected_of_guarded`).

Systems determined by pairs. `PairDetermined S`: legality is a conjunction of conditions on one
coordinate and on two. Each condition at a vertex of a cube is then read off a legal vertex of
the cube that agrees with it on those coordinates (`legal_up_of_cover`), which gives `CubeAxiom`,
`ForwardCube` and `InverseCube`, so `Stable` (`stable_of_pairDetermined`). `I1` is not derived.

Cut threads, with no cube axiom. `Splits S X Y`: a vector `x` is legal iff its parts `mask X x`
and `mask Y x` are. If `X` and `Y` cover the threads with at most one common thread, the pair of
part classes is a bijection on classes (`classPair_bijective`): runs project to runs of the parts
(`isRun_proj`), flips of a part lift to flips keeping the other part (`lift_flips`), and runs of
the parts merge between the steps of the common thread (`merge_run`).

Semaphores. `SemProgram.toVSys`: a vector is legal iff it stays inside every word and no
semaphore is below zero there. If no semaphore is waited on by three threads (`TwoWaiters`), the
top of a cube over three legal squares is a legal square plus a nonnegative effect, so
`CubeAxiom` holds; with three threads `I2` follows by `I2_of_cubeAxiom_three`.

## Exhibits

Three one-step boxes (`box`: every thread has one step, the listed vectors are illegal) satisfy
the top-filling axiom `CubeAxiom` (three legal squares at a vector close to a cube):

* `box100` (`100` illegal): `CubeAxiom` and `ForwardCube` hold, `I1` fails; `012` respects the
  empty dependence order of the class of `102` and is not a run.
* `box110` (`110` illegal): `CubeAxiom` holds, `ForwardCube` fails at the origin and `I3` fails;
  `120` is move-minimal and `021` is a smaller run of its class.
* `fourCycle` (`1100` and `0011` illegal): `CubeAxiom` holds, `I2` fails; one class at `1111`,
  eight nonempty legal cubes below it, each with one class below, signed sum `4 - 4 = 0`.

Three more exhibits:

* `collinear` in `Collinear` (four one-step threads, `0100, 0010, 1010, 0110, 0101` illegal:
  four collinear points): `ForwardCube` holds and `Cone` fails; the one class at `1111` has ending
  cubes forming a path `0-1-2-3` with no common apex, so `I2Local_of_cone` does not reach the
  forward case.
* `waiters` in `Semaphores` (wait, signal, wait on one semaphore of value one): `TwoWaiters`
  holds and `ForwardCube` fails, so `I2_of_twoWaiters` is not a case of `I2_of_forward`.
* `diamondBox` in `JoinsExhibit` (`1100` illegal in the box `1111`): `CubeAxiom` and `Chordal`
  hold, and the first steps 0 and 1 have the common extensions `[2, 0, 1]` and `[3, 0, 1]` and no
  least one, which would end at `1100`; the pair graph at the origin is a diamond, so
  `hasJoins_of_block` needs `DiamondFree`.
* `phil` and `packet` in `ReduceExhibit` (finite check, by `#eval` and `#guard`): three dining
  philosophers, 75 vectors in full and 63 with the closed selection `aloneSel`; a three-thread
  lock program of a literature report, 57 vectors and 104 edges in full, 21 and 24 with the
  report's reduction, 19 and 20 with `aloneSel`. Each search reaches the same dead vectors at the
  same depths. At the origin of `phil` no thread is closed alone (`phil_origin`, in the kernel).

## Open, or not proved here

* `Stable` (both cube axioms) gives `I1`: in print (Bracho, Droste and Kuske, Theoretical
  Computer Science 174 (1997), Cor. 4.9), not proved here; and its converse, `I1` gives `Stable`.
* A condition both necessary and sufficient for the count under `CubeAxiom`. Chordal pair graphs
  are sufficient, not necessary (by finite search, not proved here).
* Where the cube formula fails (`fourCycle`), a corrected count. Least common extensions are not
  a general route to one: they fail on `diamondBox`, which satisfies `CubeAxiom` and `Chordal`;
  they exist under block pair graphs (`hasJoins_of_block`) and under `ForwardCube`
  (`hasJoins_of_forward`).
* A condition both necessary and sufficient for least common extensions under `CubeAxiom`.
  Block pair graphs are sufficient, not necessary (by hand, in `Joins`).

## Outside Lean

Contractible components (by hand; the inputs cited). Let `X` be the union of the cubes in `[s, t]`
all of whose vertices are legal, and `P(s, t)` its space of nondecreasing paths. Under `CubeAxiom`
with `Chordal`, every path component of every `P(s, t)` with `s ≤ t` legal is contractible, so
every path space is homotopy discrete. Reflected, the cover of Raussen and Ziemiański (§2.3,
Prop. 2.6) gives an open set `U i` of `P(s, t)` for each first step `i` of a run from `s` to
`t`; for a set `A` of first steps the sets `U i`, `i ∈ A`, meet in a set `U A` that is empty
unless the start cube `A` is legal, and then equivalent to the path space from the top of `A`.
By Ziemiański's cube chains (2017) the path components are the classes, and by `LeftCancel` at
every shift the part of `U A` in the component of a class is empty unless the class begins with
`A`, and otherwise one component of the path space from the top of `A`, contractible by
induction on `t - s`. So the nerve of the pieces of the `U i` in the component of a class is its
start complex (the start cubes that begin it), which is the clique complex of its first letters
(`begins_iff_pairs`), connected (`gConn_first`) and chordal, so contractible (the proof of
Prop. 4.8 of Margolis, Saliola and Steinberg). The nonempty finite intersections of the pieces
are contractible, so the nerve theorem (Hatcher, Cor. 4G.3) makes the component equivalent to
the start complex. For three threads the deduction is a literature report's (16 November 2026);
for any number of threads it uses the chordal lemmas here. No Lean statement: Mathlib has no
directed path spaces, covers or nerve theorem; the combinatorial inputs are proved here.

The matchbox (cited; the identification by hand). The box `221` (two steps on threads 0 and 1,
one on thread 2) with `110` illegal is Fahrenberg's turned-over open box after subdivision: the
illegal floor vertex removes the four floor squares and the inner vertical squares, what remains
is the top face and the four walls, and halving the first two coordinates is an isomorphism of
directed spaces onto his box, its 12 squares subdividing his five. The two classes at `220`, of
`0011` and `1100`, are his paths `e1 e2` and `e3 e4`, which merge after the step of thread 2, his
edge `e7`, which cannot be cancelled. Dubut, Goubault and Goubault-Larrecq call it the Fahrenberg
matchbox. Exact only after subdivision: with its eight corners legal, a cube is filled here.

## Map

| Module | Lines | Guards | Content |
| --- | --- | --- | --- |
| `Defs` | 228 | 0 | `VSys`, `IsRun`, `Flip`, `Cube`; `CubeAxiom`, `ForwardCube`, `InverseCube`, `Stable`; `Class`, `classes`, `fiber`, `EndsWith`; the properties `I1`, `I2`, `I2Local`, `I3`, `RightCancel`, `EndsSquare`, `HasMeets`, `Cone`; the boxes `box100`, `box110`, `fourCycle` |
| `Local` | 549 | 31 | flips keep runs and vectors; a legal cube appends in any order (`cube_isRun`, `cube_flips`); finitely many runs; `fiber_eq_card`, `sum_fiber`, `fiber_cone`; `I2_of_I2Local`, `I2Local_of_cone` |
| `Exhibits` | 429 | 13 | Boolean checkers for legality, runs and move-minimality, checked in the kernel (`legalB_iff`, `runB_iff`, `flips_of_reach`, `cube_box_iff`); `box_cubeAxiom`; the eight exhibit theorems |
| `Collinear` | 74 | 2 | `collinear`; `collinear_forward`, `collinear_not_cone` |
| `Forward` | 623 | 32 | `VSys.shift` (the system seen from a vector); residuals `Resid`, `resid_flip`, `resid_flips`; `front_of_forward`, `flips_cancel_left`, `diamond_of_forward`, `upward_diamond`, `rightCancel_of_forward` |
| `Count` | 637 | 19 | ending cubes seen from a first step; `endSum_eq`; `I2Local_of_forward`, `I2_of_forward`; `meets_aux`, `hasMeets_of_forward` |
| `Least` | 112 | 4 | words in lexicographic order (`exists_split_of_lt`); `flips_move_left`; `I3_of_forward` |
| `Split` | 717 | 40 | `mask`, `VSys.restrict`, `Splits`; subwords `proj`, `isRun_proj`, `isRun_of_proj`, `flips_proj`; exchanges `Exch`, `exchs_of_proj`, `exchs_flips`; `lift_flips`, `merge_run`, `classPair_bijective`; `classes_split`, `reached_split` |
| `Start` | 69 | 0 | `LeftCancel`, `StartsSquare`, `StartCube`, `J2` |
| `FirstStep` | 309 | 14 | `cubeAxiom_shift`; first letters of a flip path (`flip_cons_cases`, `Phases`, `phases_of_flips`); `leftCancel_of_cubeAxiom_three`, `startsSquare_of_cubeAxiom_three` |
| `StartCount` | 723 | 40 | a legal start cube in front (`startUp`, `startUp_injective`, `sum_beginsWith`); `J2_of_local`; the start cubes that begin a class (`begins_pair_iff`, `begins_triple_iff`, `leave_first`); `euler_three`; `J2_of_start_three` |
| `Transpose` | 737 | 40 | the class matrix `matN` and the cube matrix `matC` on a box; `CN_row`, `NC_row`; `CN_one_iff`, `NC_one_iff`; `I2_of_J2`, `J2_of_I2` |
| `Three` | 36 | 2 | `J2_of_cubeAxiom_three`, `I2_of_cubeAxiom_three` |
| `Chordal` | 68 | 0 | the pair graph `PairAdj`; `ChordalAt`, `Chordal`; the class by class form of `J2`, `J2Local` |
| `ChordalStep` | 696 | 31 | `chordal_shift`, `chordal_of_card_le_three`; the graph lemma `walk_far`; linked walks of first letters (`Linked`, `Reduced`, `reduce_walk`, `walk_of_flips`); `leftCancel_of_chordal`, `startsSquare_of_chordal` |
| `ChordalCount` | 752 | 24 | cliques of a chordal graph (`gConn_nbhd`, `cliqueSum_insert`, `euler_chordal`); the start cubes that begin a class are the cliques of its first letters (`begins_iff_pairs`, `gConn_first`); `J2Local_of_start_chordal`, `J2_of_start_chordal` |
| `ChordalAll` | 39 | 2 | `J2_of_chordal`, `I2_of_chordal` |
| `Fine` | 480 | 17 | prefix classes (`below_append_iff_beginsWith`); the matrices `fineZ`, `fineD` on the classes below a target; `fine_CZ`, `fine_count`; `I2Local_of_J2Local`, `J2Local_of_chordal`, `I2Local_of_chordal`, `I2Local_of_cubeAxiom_three` |
| `Joins` | 106 | 2 | `HasJoinsUpTo`, `HasJoins`, `AtomJoinsUpTo`; `DiamondFreeAt`, `DiamondFree`; `diamondFree_shift`, `diamondFree_of_card_le_three` |
| `JoinsGrid` | 393 | 23 | the prefix order on classes and prefix cancellation (`Grid`: `below_trans`, `below_cancel_run`, `PrefixCancel`); the grid `joins_side_run`, `hasJoinsUpTo_succ_of_prefixCancel`; `hasJoinsUpTo_succ`, `hasJoins_of_atoms`; `hasMeets_of_hasJoins`; `atomJoinsUpTo_of_forward`, `hasJoins_of_forward` |
| `JoinsAtoms` | 441 | 12 | the graph lemma `walk_unique`; letters of linked walks (`linked_getD_first`, `below_of_walk_unique`); `atomJoin_step`, `atomJoinsUpTo_succ_of_block`; `hasJoins_of_block`, `hasJoins_of_cubeAxiom_three`, `hasMeets_of_block`, `hasMeets_of_cubeAxiom_three` |
| `JoinsExhibit` | 140 | 3 | `diamondBox`; `diamondBox_cubeAxiom`, `diamondBox_chordal`, `diamondBox_not_hasJoins` |
| `Euler` | 237 | 11 | `IsEulerTable`; `chord_of_elimination`, `chordalAt_of_elimination`; `classes_origin`, `isEulerTable_congr`, `isEulerTable_unique`, `isEulerTable_classes`; `eulerTable_eq_classes`, `eulerTable_eq_classes_of_chordal`, `eulerTable_eq_classes_three` |
| `Semaphores` | 195 | 6 | `SemOp`, `SemProgram`, `toVSys`, `TwoWaiters`; `value_up`, `step_nonneg`; `cubeAxiom_of_twoWaiters`, `I2_of_twoWaiters`; `waiters`, `waiters_twoWaiters`, `waiters_not_forward` |
| `Dirac` | 468 | 13 | `InnerWalk`, `IsSimplicial`; least walks (`innerWalk_least`, `adj_of_innerWalk`); `exists_simplicial`, `exists_simplicial_away`, `exists_elimination`; `chordalAt_simplicial`, `chordalAt_iff_elimination` |
| `Reduce` | 436 | 20 | `Maximal`, `Selected`, `SelectedReached`, `Source`, `Stubborn`; `selected_of_source`, `source_of_selected`, `source_of_stubborn`, `selected_of_stubborn`, `selectedReached_iff_of_dead`, `deadlockFree_iff_selected`, `stubborn_univ`; `selected_prefix_or`, `maximal_flips_of_subsingleton`, `dead_unique_of_subsingleton` |
| `ReduceSem` | 398 | 21 | `SemProgram.next`, `Later`, `Closed`, `guarded`; `value_add`, `value_le_add`, `value_add_le`, `legal_add_single`; `stubborn_of_closed`, `closed_signal`, `closed_private`, `closed_univ`, `selected_of_closed`, `selected_of_guarded` |
| `ReduceExhibit` | 224 | 9 | `aloneB`, `closed_of_aloneB`, `aloneSel`, `selected_of_aloneSel`; a breadth-first search `bfs`, `report`; `phil`, `packet`, `packetSel`; `closed_singleton_iff`, `phil_origin` |
| `PairSys` | 178 | 7 | `PairDetermined`, `pairDetermined_shift`; `legal_up_of_cover`; `cubeAxiom_of_pairDetermined`, `forwardCube_of_pairDetermined`, `inverseCube_of_pairDetermined`, `stable_of_pairDetermined` |
| `SquareOrders` | 179 | 4 | `Orientation`, `Prefers`, `LegalSquare`, `Irreducible`, `UniqueLengthThree`; `ForwardAt`, `AllLegalForward`, `allLegalForward_of_at`; `isRun_three_iff`, `irreducible_three_iff`, `overlap_implication` |
| `SquareOrderObstruction` | 332 | 8 | `obstruction`, `obstruction_forward`, `obstruction_origin_illegal`; `core`, `core_unsatisfiable`, `core_deletion_satisfiable`; `obstruction_no_unique_length_three`, `obstruction_has_two_irreducibles`; `unitCube`, `increasing`, `unit_cube_unique_length_three`, `unit_cube_normal_flip` |

## The pairwise case

A system with pairwise conflicts (`Process/Deadlock/RunClasses`, `RunCount`) is an instance in
content: its legal vectors are those whose positions are pairwise open, its runs, flips and
classes are the ones here, and its `classes_rec` is `I2` for it. No bridge theorem between the
two developments is proved yet; their declarations are separate.

Lock programs are bridged. `Process/Deadlock/LockSys` defines `lockSys P`: positions inside the
words, each prefix executable by its thread alone, held sets pairwise disjoint. It is a vector
system with no side condition on the words: at every legal vector the grid step of `Grid` is the
legal unit step, grid reachability is `Reached`, and a reachable stuck state is a reached dead
vector with an unfinished thread, so the reductions of `Reduce` decide deadlock. Legality is
determined by pairs, so `I2`, `HasJoins`, `HasMeets` and `I3` hold for every lock program
(`I2_lockSys`, `hasJoins_lockSys`, `hasMeets_lockSys`, `I3_lockSys`). For well-formed words with
no re-acquire, `lockSys P` is the semaphore program with one unit per lock, and closed sets apply
(`deadlockFree_iff_closed`).

## Sources

* M. Droste, Theoretical Computer Science 150 (1995), Prop. 5.1: the least-run test under the
  forward axiom (reported); `I3_of_forward` proves it here.
* F. Bracho, M. Droste, D. Kuske, Theoretical Computer Science 174 (1997): Cor. 4.9, `Stable`
  gives `I1`, not proved here; Prop. 2.10, right cancellation for concurrent automata (reported).
* Dehornoy et al., Foundations of Garside Theory, Prop. II.4.16 (4.17): left cancellation and
  conditional joins under a cube condition on the edge presentation that is `ForwardCube` (an
  identification by hand).
* The count from `ForwardCube` alone was not found in print (scoped search). Its antimatroid
  case: Edelman and Jamison, Geometriae Dedicata 19 (1985), Thm. 4.3.
* Moebius inversion in a finite category: Leinster, The Euler characteristic of a category,
  Documenta Mathematica 13 (2008), Definition 1.1 and the paragraph after it, p. 24 (either
  inverse identity gives the other); existence, Corollary 1.5, p. 26; the two readings of
  `Transpose`, and the inversion over classes of `Fine`. The inversion over classes was pointed
  out by a literature report (16 November 2026); the matrix form and the proof are in `Fine`.
* In print, the local hypothesis is 1-Leray future links (cited); the 1-Leray clique complexes
  are those of chordal graphs: Margolis, Saliola and Steinberg, Journal of the European
  Mathematical Society 17 (2015), Prop. 4.8, pp. 3057-3058. The count under it was not found in
  print (scoped search).
* Directed path spaces: Raussen and Ziemiański, Journal of Homotopy and Related Structures 9
  (2014), §2.3 and Prop. 2.6 (cited); Ziemiański, Applicable Algebra in Engineering,
  Communication and Computing 28 (2017), path spaces as cube chains (cited in arXiv 1605.08305v1,
  Thms. 1.7 and 1.8 there; the journal numbering reported); the nerve theorem, Hatcher, Algebraic
  Topology, Cor. 4G.3, p. 459 (cited).
* The matchbox: Fahrenberg, Directed Homology, Electronic Notes in Theoretical Computer Science
  100 (2004), §2.2 and §5.1 (cited); the name, Dubut, Goubault and Goubault-Larrecq, CSL 2016,
  LIPIcs 62, art. 9, Ex. 1(2), p. 9:5 (cited).
* Ziemiański 2016, Prop. 5.3 (numbering of arXiv 1502.04498v1): the path space of `fourCycle`
  to `1111` is a circle up to homotopy, its hypothesis checked by finite search.
* Simplicial vertices: Dirac (1961); perfect elimination orders: Fulkerson and Gross (1965). Named,
  loci not cited; proved here in `Dirac`.
* Source sets: Abdulla, Aronis, Jonsson and Sagonas, Journal of the ACM (2017), locus not cited;
  the source-set condition for deadlock-preserving reduction, in their own setting: Herbreteau,
  Larroze-Jardiné and Walukiewicz, CONCUR 2025, Proposition 3 (cited), with hardness of
  state-optimal reduction. Stubborn sets (Valmari) and persistent sets (Godefroid): named, not
  cited. `Reduce` proves the forms used here, with no claim of novelty.

Before the proofs, the lemmas of `Forward` and the statements of `Count` were tested by
exhaustive finite search over forward tables on small boxes, `I2` with three threads under
`CubeAxiom` over tables on small boxes, and `I2` with chordal pair graphs over tables with four
and five threads; those searches are research notes outside the repository.

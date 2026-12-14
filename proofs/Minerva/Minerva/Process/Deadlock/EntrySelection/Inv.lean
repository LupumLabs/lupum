import Minerva.Process.Deadlock.EntrySelection.Graph

/-!
# Entry selection: the invariant

The invariant of the written proof (`invP` of
`docs/miscellany/2026-11-15-q449-entry-selection-invariant.lean`): the counters are well formed,
the three cells are open, and the state lies in one of seven families. Only `lane` reads the flag
`sh` (through `Shifted` of `Machine`), besides the cells of plane 01.

## What the module owns

* `Wf`, `Legal`: each thread alternates its two counters within its rounds; the cells are open.
* `Near`, `On`, `Passed`: a lead within one of band `w` or on it, and the count of slots whose
  turn round has passed.
* `FamDeg`, `FamStart`, `FamLane`, `FamDetour`, `FamPhase1`, `FamPhase2`, `FamTurn`, `Fam`, `Inv`.

## Non-claims

On every graph with two and three nodes the invariant has the explorer's `invP` counts, 13,648
and 175,448 states (`check/InvCheck.lean`), and exceeds the reachable set only where two threads
play alone (`FamDeg`); with `sh = false` it has 13,653 and 175,505 states. That comparison is a
check, not a theorem; the proof needs only that the invariant contains every reachable state
(`inv_of_reach`).

Explorer names: `a' = x02`, `a = x01`, `b = x10`, `b' = x12`, `c = x21`, `c' = x20`.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) (sh : Bool)

/-- Each thread alternates its two counters and stays within its rounds. -/
def Wf (s : Cfg) : Prop :=
  0 ≤ s.x01 ∧ s.x01 ≤ s.x02 ∧ s.x02 ≤ s.x01 + 1 ∧ s.x02 ≤ R0 n es ∧
    0 ≤ s.x12 ∧ s.x12 ≤ s.x10 ∧ s.x10 ≤ s.x12 + 1 ∧ s.x10 ≤ R1 n es ∧
    0 ≤ s.x20 ∧ s.x20 ≤ s.x21 ∧ s.x21 ≤ s.x20 + 1 ∧ s.x21 ≤ R2 n es

/-- The three cells are open. -/
def Legal (s : Cfg) : Prop :=
  Open01 n es sh s.x01 s.x10 ∧ Open12 n es s.x12 s.x21 ∧ Open02 n es s.x02 s.x20

/-- Lead `d` is within one of band `w`. -/
def Near (w : ℕ) (d : ℤ) : Prop := d = g * w - 1 ∨ d = g * w ∨ d = g * w + 1

/-- Lead `d` is on band `w`. -/
def On (w : ℕ) (d : ℤ) : Prop := d = g * w ∨ d = g * w + 1

/-- Exactly the first `j` slots have their turn round at or below `c`. -/
def Passed (c : ℤ) (j : ℕ) : Prop :=
  (∀ i, i < j → Z n es i ≤ c) ∧ ∀ i, i < es.length → j ≤ i → c < Z n es i

/-- `deg`: a thread has taken at most one step or has finished. -/
def FamDeg (s : Cfg) : Prop :=
  s.x01 ≤ 0 ∨ R0 n es ≤ s.x01 ∨ s.x12 ≤ 0 ∨ R1 n es ≤ s.x12 ∨ s.x20 ≤ 0 ∨ R2 n es ≤ s.x20

/-- `start`: the corner. -/
def FamStart (s : Cfg) : Prop := s.x02 ≤ 6 ∧ s.x10 ≤ 6 ∧ s.x21 ≤ 6

/-- `lane w`: the three threads in lockstep with the token at `w`. -/
def FamLane (s : Cfg) : Prop :=
  ∃ w, w < n ∧
    ((Shifted n es sh w s.x01 ∧ s.x10 ≤ horizon n es ∧
        (s.x01 - s.x10 = g * w + 1 ∨ s.x01 - s.x10 = g * w + 2)) ∨
      (¬Shifted n es sh w s.x01 ∧ Near w (s.x01 - s.x10))) ∧
    (-1 ≤ s.x12 - s.x21 ∧ s.x12 - s.x21 ≤ 1) ∧ Near w (s.x02 - s.x20) ∧
    ∃ j, j ≤ es.length ∧ Passed n es s.x20 j ∧ Tok es j w

/-- `detour k w`: a token `w` other than the source of slot `k` passes the entry with thread 2
held back. -/
def FamDetour (s : Cfg) : Prop :=
  ∃ k, k < es.length ∧ ∃ w, w < n ∧ w ≠ U es k ∧ Tok es k w ∧
    (Near w (s.x01 - s.x10) ∨
      (s.x10 = Y n k + 1 ∧ Y n k + g * w ≤ s.x01 ∧ s.x01 ≤ Y n k + g * w + 5) ∨
      (s.x01 = Y n k + g * w + 5 ∧ (s.x10 = Y n k + 2 ∨ s.x10 = Y n k + 3))) ∧
    ((s.x20 = Y n k - 4 ∧ Y n k - 4 + g * w ≤ s.x02 ∧ s.x02 ≤ Y n k + g * w + 5) ∨
      (s.x02 = Y n k + g * w + 5 ∧ Y n k - 3 ≤ s.x20 ∧ s.x20 ≤ Y n k + 4 ∧
        (s.x21 ≤ Y n k - 3 ∨ Y n k + 2 ≤ s.x12)))

/-- `phase1 k`: thread 1 waits at the entry of slot `k`, thread 2 runs the row with thread 0. -/
def FamPhase1 (s : Cfg) : Prop :=
  ∃ k, k < es.length ∧ Tok es k (U es k) ∧ s.x12 = Y n k ∧
    ((s.x10 = Y n k ∧ On (U es k) (s.x01 - s.x10)) ∨ s.x10 = Y n k + 1) ∧
    Y n k ≤ s.x21 ∧ s.x21 ≤ Z n es k ∧ On (U es k) (s.x02 - s.x20)

/-- `phase2 k`: thread 2 waits at the turn of slot `k`, thread 1 climbs the column with
thread 0. -/
def FamPhase2 (s : Cfg) : Prop :=
  ∃ k, k < es.length ∧ Tok es k (U es k) ∧ s.x21 = Z n es k ∧
    Y n k ≤ s.x12 ∧ s.x12 ≤ Z n es k + 1 ∧ Y n k + 1 ≤ s.x10 ∧
    ((s.x10 = Y n k + 1 ∧ s.x01 ≤ Y n k + 2 + g * V es k) ∨ On (V es k) (s.x01 - s.x10)) ∧
    ((s.x20 = Z n es k ∧ Z n es k + g * U es k ≤ s.x02) ∨
      (s.x20 = Z n es k - 1 ∧ On (U es k) (s.x02 - s.x20)))

/-- `turn k w`: thread 0 turned onto the row of slot `k` from band `w` and comes back by the
ladder. -/
def FamTurn (s : Cfg) : Prop :=
  ∃ k, k < es.length ∧ ∃ w, w < n ∧ U es k ≤ w ∧ w < V es k ∧ Tok es k w ∧
    On w (s.x01 - s.x10) ∧ (-1 ≤ s.x12 - s.x21 ∧ s.x12 - s.x21 ≤ 1) ∧
    ((s.x20 = Z n es k ∧ Z n es k + g * w + 2 ≤ s.x02 ∧ s.x02 ≤ Z n es k + g * w + 5) ∨
      (s.x02 = Z n es k + g * w + 5 ∧ Z n es k + 1 ≤ s.x20 ∧ s.x20 ≤ Z n es k + 3))

/-- Some family holds. -/
def Fam (s : Cfg) : Prop :=
  FamDeg n es s ∨ FamStart s ∨ FamLane n es sh s ∨ FamDetour n es s ∨ FamPhase1 n es s ∨
    FamPhase2 n es s ∨ FamTurn n es s

/-- The invariant. -/
def Inv (s : Cfg) : Prop := Wf n es s ∧ Legal n es sh s ∧ Fam n es sh s

end Minerva.Process.Deadlock.EntrySelection

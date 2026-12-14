import Minerva.Process.Deadlock.EntrySelection.Defs

/-!
# Entry selection: the counter machine

The table as a transition system on six integer counters, with the cells in propositional form.
It is the interface between the bridge (`Table`), the soundness proof (`Inv`, `Sound`) and the
honest run (`Run`). The flag `sh` says whether the last band of plane 01 is shifted: `true` for
the table of `Table`, `false` for the unshifted table of `Unshifted`; only `Shifted` reads it.

## What the module owns

* `U`, `V`, `Y`, `Z`, `R0`, `R1`, `R2`: source, target, entry and turn round of slot `k`, and the
  last counter values of the three threads.
* `Shifted`: the shifted part of the last band of plane 01, empty when `sh = false`.
* `Band01` .. `Ladder02`, `Cell01`, `Cell12`, `Cell02`: the named shapes of the cells of each
  plane; `Open01`, `Open12`, `Open02` add the free lines (a counter at zero or at its last value).
* `Cfg`, `MStep`, `origin`, `fin`, `target`, `MReach`, `MDead`: the machine, its start, its final
  vector, the designated wait, reachability and dead configurations.
* `Tok`: node `w` is reachable from node `0` by the first `j` edges.

Counters. Thread `i` has one counter against each other thread; `xij` is the counter of thread
`i` against thread `j`. A thread steps against its first partner, then its second, in turn:
thread 0 against 2 then 1, thread 1 against 0 then 2, thread 2 against 1 then 0. So
`x01 ≤ x02 ≤ x01 + 1`, `x12 ≤ x10 ≤ x12 + 1`, `x20 ≤ x21 ≤ x20 + 1`. The cell of plane `{i, j}`
is `(xij, xji)`: plane 01 is `(x01, x10)`, plane 12 is `(x12, x21)`, plane 02 is `(x02, x20)`.

Explorer names: `a' = x02`, `a = x01`, `b = x10`, `b' = x12`, `c = x21`, `c' = x20`.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) (sh : Bool)

/-! ## Slots by index -/

/-- Source of edge `k`. -/
def U (k : ℕ) : ℕ := (es.getD k (0, 0)).1

/-- Target of edge `k`. -/
def V (k : ℕ) : ℕ := (es.getD k (0, 0)).2

/-- Entry round of slot `k`. -/
def Y (k : ℕ) : ℤ := 14 + (k : ℤ) * period n

/-- Turn round of slot `k`. -/
def Z (k : ℕ) : ℤ := Y n k + g * (V es k : ℤ) - g * (U es k : ℤ) + 1

/-- Last counter values of the three threads. -/
def R0 : ℤ := horizon n es + span n + 12
def R1 : ℤ := horizon n es + 9
def R2 : ℤ := horizon n es + 6

/-! ## Plane 01, cell `(a, b) = (x01, x10)` -/

/-- The shifted part of the last band of plane 01, from `a = horizon + span + 1` on, in the
shifted table (`sh = true`). -/
def Shifted (w : ℕ) (a : ℤ) : Prop := sh = true ∧ w + 1 = n ∧ horizon n es + span n + 1 ≤ a

/-- Band `w`, shifted by one on its shifted part. -/
def Band01 (a b : ℤ) : Prop :=
  ∃ w, w < n ∧ (w = 0 ∨ 10 ≤ b) ∧
    ((¬Shifted n es sh w a ∧ (a - b = g * w ∨ a - b = g * w + 1)) ∨
      (Shifted n es sh w a ∧ (a - b = g * w + 1 ∨ a - b = g * w + 2)))

def Row01 (a b : ℤ) : Prop :=
  ∃ k, k < es.length ∧ b = Y n k + 1 ∧ Y n k + 1 + g * U es k ≤ a ∧ a ≤ Y n k + 2 + g * V es k

def Fun01 (a b : ℤ) : Prop := 1 ≤ a ∧ a < b ∧ b ≤ 5

def Bump01 (a b : ℤ) : Prop :=
  ∃ k, k < es.length ∧ ∃ w, w < n ∧ U es k < w ∧ w < V es k ∧ a = Y n k + g * w + 5 ∧
    (b = Y n k + 2 ∨ b = Y n k + 3)

def Cell01 (a b : ℤ) : Prop := Band01 n es sh a b ∨ Row01 n es a b ∨ Fun01 a b ∨ Bump01 n es a b

/-- Not excluded: a counter at zero or at its last value is free. -/
def Open01 (a b : ℤ) : Prop := a ≤ 0 ∨ b ≤ 0 ∨ R0 n es ≤ a ∨ R1 n es ≤ b ∨ Cell01 n es sh a b

/-! ## Plane 12, cell `(b, c) = (x12, x21)` -/

def Band12 (b c : ℤ) : Prop := b - c = 0 ∨ b - c = 1

def Row12 (b c : ℤ) : Prop := ∃ k, k < es.length ∧ b = Y n k ∧ Y n k ≤ c ∧ c ≤ Z n es k

def Col12 (b c : ℤ) : Prop := ∃ k, k < es.length ∧ c = Z n es k ∧ Y n k ≤ b ∧ b ≤ Z n es k + 1

def Fun12 (b c : ℤ) : Prop := 1 ≤ b ∧ b < c ∧ c ≤ 5

def Lag12 (b c : ℤ) : Prop :=
  ∃ k, k < es.length ∧ Y n k - 4 ≤ c ∧ b ≤ Y n k + 5 ∧ 2 ≤ b - c ∧ (Y n k + 1 < b ∨ c ≤ Y n k - 3)

def Cell12 (b c : ℤ) : Prop :=
  Band12 b c ∨ Row12 n es b c ∨ Col12 n es b c ∨ Fun12 b c ∨ Lag12 n es b c

def Open12 (b c : ℤ) : Prop := b ≤ 0 ∨ c ≤ 0 ∨ R1 n es ≤ b ∨ R2 n es ≤ c ∨ Cell12 n es b c

/-! ## Plane 02, cell `(a, c) = (x02, x20)` -/

/-- Band `w` is cut at the entry of a slot whose source is not `w`. -/
def Blocked02 (w : ℕ) (a c : ℤ) : Prop :=
  ∃ k, k < es.length ∧ U es k ≠ w ∧ Y n k - 3 ≤ c ∧ a ≤ Y n k + g * w + 4 ∧ Y n k - 4 + g * w ≤ a

def Band02 (a c : ℤ) : Prop :=
  ∃ w, w < n ∧ (w = 0 ∨ 10 ≤ c) ∧ (a - c = g * w ∨ a - c = g * w + 1) ∧ ¬Blocked02 n es w a c

def Row02 (a c : ℤ) : Prop :=
  ∃ k, k < es.length ∧ c = Z n es k ∧ Z n es k + g * U es k + 1 ≤ a ∧ a ≤ Z n es k + g * V es k + 1

def Fun02 (a c : ℤ) : Prop := 1 ≤ c ∧ 2 ≤ a - c ∧ a ≤ 6

def Detour02 (a c : ℤ) : Prop :=
  ∃ k, k < es.length ∧ ∃ w, w < n ∧ U es k ≠ w ∧
    ((c = Y n k - 4 ∧ Y n k - 4 + g * w ≤ a ∧ a ≤ Y n k + g * w + 5) ∨
      (a = Y n k + g * w + 5 ∧ Y n k - 4 ≤ c ∧ c ≤ Y n k + 5))

def Ladder02 (a c : ℤ) : Prop :=
  ∃ k, k < es.length ∧ ∃ w, w < n ∧ U es k ≤ w ∧ w < V es k ∧ a = Z n es k + g * w + 5 ∧
    Z n es k + 1 ≤ c ∧ c ≤ Z n es k + 3

def Cell02 (a c : ℤ) : Prop :=
  Band02 n es a c ∨ Row02 n es a c ∨ Fun02 a c ∨ Detour02 n es a c ∨ Ladder02 n es a c

def Open02 (a c : ℤ) : Prop := a ≤ 0 ∨ c ≤ 0 ∨ R0 n es ≤ a ∨ R2 n es ≤ c ∨ Cell02 n es a c

/-! ## The machine -/

/-- The six counters. -/
@[ext]
structure Cfg where
  x02 : ℤ
  x01 : ℤ
  x10 : ℤ
  x12 : ℤ
  x21 : ℤ
  x20 : ℤ

/-- One thread advances one counter; the changed cell must be open. -/
inductive MStep : Cfg → Cfg → Prop
  | t02 (s : Cfg) : s.x02 = s.x01 → s.x01 < R0 n es → Open02 n es (s.x02 + 1) s.x20 →
      MStep s { s with x02 := s.x02 + 1 }
  | t01 (s : Cfg) : s.x02 = s.x01 + 1 → Open01 n es sh (s.x01 + 1) s.x10 →
      MStep s { s with x01 := s.x01 + 1 }
  | t10 (s : Cfg) : s.x10 = s.x12 → s.x12 < R1 n es → Open01 n es sh s.x01 (s.x10 + 1) →
      MStep s { s with x10 := s.x10 + 1 }
  | t12 (s : Cfg) : s.x10 = s.x12 + 1 → Open12 n es (s.x12 + 1) s.x21 →
      MStep s { s with x12 := s.x12 + 1 }
  | t21 (s : Cfg) : s.x21 = s.x20 → s.x20 < R2 n es → Open12 n es s.x12 (s.x21 + 1) →
      MStep s { s with x21 := s.x21 + 1 }
  | t20 (s : Cfg) : s.x21 = s.x20 + 1 → Open02 n es s.x02 (s.x20 + 1) →
      MStep s { s with x20 := s.x20 + 1 }

/-- All counters at zero. -/
def origin : Cfg := ⟨0, 0, 0, 0, 0, 0⟩

/-- All threads finished. -/
def fin : Cfg := ⟨R0 n es, R0 n es, R1 n es, R1 n es, R2 n es, R2 n es⟩

/-- The designated wait: the last band, one past the shift, at the horizon. -/
def target : Cfg :=
  ⟨horizon n es + span n + 1, horizon n es + span n + 1, horizon n es, horizon n es,
    horizon n es, horizon n es⟩

/-- Reachable from the origin. -/
def MReach (s : Cfg) : Prop := Relation.ReflTransGen (MStep n es sh) origin s

/-- Unfinished and stuck. -/
def MDead (s : Cfg) : Prop := s ≠ fin n es ∧ ∀ t, ¬MStep n es sh s t

/-- Node `w` is reachable from node `0` by the first `j` edges. -/
def Tok (j w : ℕ) : Prop := Relation.ReflTransGen (fun u v => (u, v) ∈ es.take j) 0 w

end Minerva.Process.Deadlock.EntrySelection

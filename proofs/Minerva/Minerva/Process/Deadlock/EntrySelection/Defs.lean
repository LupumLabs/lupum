import Minerva.Process.Deadlock.Exclusion

/-!
# Entry selection: the cells

The arithmetic of the entry-selection table of Q449 as Boolean functions of two counters: slots,
spacing, rounds and the legal cells of the three planes. These are the definitions of record;
`Machine` restates the cells as propositions and `Table` proves the two forms equal.

## What the module owns

* `Slot`, `g`, `span`, `period`, `slots`, `horizon`, `Slot.z`, `rounds`: slot `k` serves edge `k`
  at round `14 + k * period`; bands are `g = 12` apart.
* `legal01`, `legal12`, `legal02`: the legal cells of the planes `{0, 1}`, `{1, 2}`, `{0, 2}`.
* `Sorted`, `Reaches`: the input class (a strictly sorted list of upward edges below `n`) and the
  question (is node `n - 1` reachable from node `0`).

## Non-claims

The cells mirror `ok12`, `ok23`, `ok13` of the explorer of record
(`docs/miscellany/2026-11-15-q449-entry-selection.lean`, all four features on). The agreement was
checked cell for cell on two shifted four-node tables on 15 November 2026; it is not a theorem.
-/

namespace Minerva.Process.Deadlock.EntrySelection

/-- A slot: the edge `(u, v)` served at round `y`. -/
structure Slot where
  u : ℕ
  v : ℕ
  y : ℤ

/-- Band spacing. -/
def g : ℤ := 12

/-- Lead of the last band. -/
def span (n : ℕ) : ℤ := g * ((n - 1 : ℕ) : ℤ)

/-- Rounds between slots. -/
def period (n : ℕ) : ℤ := 2 * span n + 12

/-- One slot per edge, in list order. -/
def slots (n : ℕ) (es : List (ℕ × ℕ)) : List Slot :=
  es.zipIdx.map fun e => ⟨e.1.1, e.1.2, 14 + (e.2 : ℤ) * period n⟩

/-- The round of the target. -/
def horizon (n : ℕ) (es : List (ℕ × ℕ)) : ℤ := 18 + (es.length : ℤ) * period n

/-- The turn round of a slot. -/
def Slot.z (s : Slot) : ℤ := s.y + g * s.v - g * s.u + 1

/-- Rounds of the three threads. -/
def rounds (n : ℕ) (es : List (ℕ × ℕ)) : Fin 3 → ℕ
  | 0 => (horizon n es + span n + 12).toNat
  | 1 => (horizon n es + 9).toNat
  | 2 => (horizon n es + 6).toNat

section Cells

variable (n : ℕ) (es : List (ℕ × ℕ))

/-- Legal cells of threads 0 and 1 at counters `(a, b)`. -/
def legal01 (a b : ℤ) : Bool :=
  ((List.range n).any fun w =>
      (w = 0 ∨ 10 ≤ b) ∧
        (if w + 1 = n ∧ horizon n es + span n + 1 ≤ a
          then a - b = g * w + 1 ∨ a - b = g * w + 2
          else a - b = g * w ∨ a - b = g * w + 1)) ||
    ((slots n es).any fun s => b = s.y + 1 ∧ s.y + 1 + g * s.u ≤ a ∧ a ≤ s.y + 2 + g * s.v) ||
    decide (1 ≤ a ∧ a < b ∧ b ≤ 5) ||
    ((slots n es).any fun s => (List.range n).any fun w =>
      s.u < w ∧ w < s.v ∧ a = s.y + g * w + 5 ∧ (b = s.y + 2 ∨ b = s.y + 3))

/-- Legal cells of threads 1 and 2 at counters `(b, c)`. -/
def legal12 (b c : ℤ) : Bool :=
  decide (b - c = 0 ∨ b - c = 1) ||
    ((slots n es).any fun s => (b = s.y ∧ s.y ≤ c ∧ c ≤ s.z) ∨ (c = s.z ∧ s.y ≤ b ∧ b ≤ s.z + 1)) ||
    decide (1 ≤ b ∧ b < c ∧ c ≤ 5) ||
    ((slots n es).any fun s =>
      s.y - 4 ≤ c ∧ b ≤ s.y + 5 ∧ 2 ≤ b - c ∧ (s.y + 1 < b ∨ c ≤ s.y - 3))

/-- Legal cells of threads 0 and 2 at counters `(a, c)`. -/
def legal02 (a c : ℤ) : Bool :=
  ((List.range n).any fun w =>
      (w = 0 ∨ 10 ≤ c) ∧ (a - c = g * w ∨ a - c = g * w + 1) ∧
        ¬(slots n es).any fun s =>
          s.u ≠ w ∧ s.y - 3 ≤ c ∧ a ≤ s.y + g * w + 4 ∧ s.y - 4 + g * w ≤ a) ||
    ((slots n es).any fun s => c = s.z ∧ s.z + g * s.u + 1 ≤ a ∧ a ≤ s.z + g * s.v + 1) ||
    decide (1 ≤ c ∧ 2 ≤ a - c ∧ a ≤ 6) ||
    ((slots n es).any fun s => (List.range n).any fun w => s.u ≠ w ∧
      ((c = s.y - 4 ∧ s.y - 4 + g * w ≤ a ∧ a ≤ s.y + g * w + 5) ∨
        (a = s.y + g * w + 5 ∧ s.y - 4 ≤ c ∧ c ≤ s.y + 5))) ||
    ((slots n es).any fun s => (List.range n).any fun w => s.u ≤ w ∧ w < s.v ∧
      a = s.z + g * w + 5 ∧ s.z + 1 ≤ c ∧ c ≤ s.z + 3)

/-- The edge list is strictly sorted, every edge goes up, and every node is below `n`. -/
def Sorted : Prop :=
  es.Pairwise (fun e f => e.1 < f.1 ∨ e.1 = f.1 ∧ e.2 < f.2) ∧ ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n

/-- The last node is reachable from node `0`. -/
def Reaches : Prop :=
  Relation.ReflTransGen (fun u v => (u, v) ∈ es) 0 (n - 1)

end Cells

end Minerva.Process.Deadlock.EntrySelection

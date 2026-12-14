import Minerva.Process.Deadlock.EntrySelection.Table

/-!
# Entry selection: the spacing cannot be lowered to ten

## The question

The bands of the entry-selection table are `g = 12` apart (`Defs`). Can the spacing be lowered
while `deadEnd_iff_reaches` stays true?

Not to `10`. With the spacing as a parameter, the table at `g = 12` is `table`
(`tableG_twelve`), and at `g = 10` the sorted graph on three nodes with the single edge `(1, 2)`
reaches a dead end although node `2` is not reachable from node `0` (`spacing_ten_fails`).

## What the module owns

* `spanG`, `periodG`, `slotsG`, `horizonG`, `Slot.zG`, `roundsG`, `legal01G`, `legal12G`,
  `legal02G`, `excludedG`, `wordG`, `tableG`: the definitions of `Defs` and `Table` with the
  spacing `g` free. Each is the text of the original with `g` a parameter; the other constants
  stay, and two long lines of the cells are wrapped.
* `tableG_twelve`: at spacing `12` the parametric table is `table`.
* `spacing_ten_sorted`, `spacing_ten_unreachable`, `spacing_ten_deadEnd`, `spacing_ten_fails`:
  the edge list `[(1, 2)]` on three nodes is sorted, node `2` is not reachable, the table at
  spacing `10` reaches a dead end, so the equivalence of `deadEnd_iff_reaches` fails there.

## Proof

`tableG_twelve` is `rfl`. The dead end is the vector `(43, 39, 25)`, reached by a run of 107
steps, `(001122)^10 (0011)^9 00100222022` in the threads of `Fin 3` (the packet writes them from
`1`: `(112233)^10 (1122)^9 11211333133`). A Boolean replay (`replay`) checks each step against
a Boolean form of `CEnabled` and is sound for `CReach`; a Boolean form of `DeadEnd` is sound
likewise. The kernel evaluates both (`decide +kernel`, about a second each). Node `2` is
unreachable because no edge leaves node `0`.

Where the run goes wrong (by evaluation, not a theorem): at step 97 thread 0 moves in plane 02
from `(a, c) = (19, 10)`, the end of the detour row of band `0` at slot `(1, 2)`, to `(20, 10)`.
At spacing `10` that cell has lead `g` and lies on band `1`; at spacings `11` and `12` it is
excluded and the same run stops there.

## Non-claims

Nothing is claimed for spacing `11`, where finite checks pass and no proof exists (register
Q471), nor for any spacing other than `10` and `12`; the main theorem is not reproved for other
spacings. These are model theorems over the coarse semantics of `Exclusion`. They make no claim
about a Rust source program or the explorer.

## Citations

Register O158, 15 November 2026. The run and the vector are packet
(`traces/uniform_g10_family_n3.trace`, `checks/independent/g10_failures/`); the run was replayed
by evaluation against `tableG 10 3 [(1, 2)]` itself before the kernel check.
-/

namespace Minerva.Process.Deadlock.EntrySelection

open Exclusion

/-! ## The table at spacing `g` -/

section Spacing

variable (g : ℤ)

/-- Lead of the last band. -/
def spanG (n : ℕ) : ℤ := g * ((n - 1 : ℕ) : ℤ)

/-- Rounds between slots. -/
def periodG (n : ℕ) : ℤ := 2 * spanG g n + 12

/-- One slot per edge, in list order. -/
def slotsG (n : ℕ) (es : List (ℕ × ℕ)) : List Slot :=
  es.zipIdx.map fun e => ⟨e.1.1, e.1.2, 14 + (e.2 : ℤ) * periodG g n⟩

/-- The round of the target. -/
def horizonG (n : ℕ) (es : List (ℕ × ℕ)) : ℤ := 18 + (es.length : ℤ) * periodG g n

/-- The turn round of a slot. -/
def Slot.zG (s : Slot) : ℤ := s.y + g * s.v - g * s.u + 1

/-- Rounds of the three threads. -/
def roundsG (n : ℕ) (es : List (ℕ × ℕ)) : Fin 3 → ℕ
  | 0 => (horizonG g n es + spanG g n + 12).toNat
  | 1 => (horizonG g n es + 9).toNat
  | 2 => (horizonG g n es + 6).toNat

section Cells

variable (n : ℕ) (es : List (ℕ × ℕ))

/-- Legal cells of threads 0 and 1 at counters `(a, b)`. -/
def legal01G (a b : ℤ) : Bool :=
  ((List.range n).any fun w =>
      (w = 0 ∨ 10 ≤ b) ∧
        (if w + 1 = n ∧ horizonG g n es + spanG g n + 1 ≤ a
          then a - b = g * w + 1 ∨ a - b = g * w + 2
          else a - b = g * w ∨ a - b = g * w + 1)) ||
    ((slotsG g n es).any fun s => b = s.y + 1 ∧ s.y + 1 + g * s.u ≤ a ∧ a ≤ s.y + 2 + g * s.v) ||
    decide (1 ≤ a ∧ a < b ∧ b ≤ 5) ||
    ((slotsG g n es).any fun s => (List.range n).any fun w =>
      s.u < w ∧ w < s.v ∧ a = s.y + g * w + 5 ∧ (b = s.y + 2 ∨ b = s.y + 3))

/-- Legal cells of threads 1 and 2 at counters `(b, c)`. -/
def legal12G (b c : ℤ) : Bool :=
  decide (b - c = 0 ∨ b - c = 1) ||
    ((slotsG g n es).any fun s =>
      (b = s.y ∧ s.y ≤ c ∧ c ≤ s.zG g) ∨ (c = s.zG g ∧ s.y ≤ b ∧ b ≤ s.zG g + 1)) ||
    decide (1 ≤ b ∧ b < c ∧ c ≤ 5) ||
    ((slotsG g n es).any fun s =>
      s.y - 4 ≤ c ∧ b ≤ s.y + 5 ∧ 2 ≤ b - c ∧ (s.y + 1 < b ∨ c ≤ s.y - 3))

/-- Legal cells of threads 0 and 2 at counters `(a, c)`. -/
def legal02G (a c : ℤ) : Bool :=
  ((List.range n).any fun w =>
      (w = 0 ∨ 10 ≤ c) ∧ (a - c = g * w ∨ a - c = g * w + 1) ∧
        ¬(slotsG g n es).any fun s =>
          s.u ≠ w ∧ s.y - 3 ≤ c ∧ a ≤ s.y + g * w + 4 ∧ s.y - 4 + g * w ≤ a) ||
    ((slotsG g n es).any fun s =>
      c = s.zG g ∧ s.zG g + g * s.u + 1 ≤ a ∧ a ≤ s.zG g + g * s.v + 1) ||
    decide (1 ≤ c ∧ 2 ≤ a - c ∧ a ≤ 6) ||
    ((slotsG g n es).any fun s => (List.range n).any fun w => s.u ≠ w ∧
      ((c = s.y - 4 ∧ s.y - 4 + g * w ≤ a ∧ a ≤ s.y + g * w + 5) ∨
        (a = s.y + g * w + 5 ∧ s.y - 4 ≤ c ∧ c ≤ s.y + 5))) ||
    ((slotsG g n es).any fun s => (List.range n).any fun w => s.u ≤ w ∧ w < s.v ∧
      a = s.zG g + g * w + 5 ∧ s.zG g + 1 ≤ c ∧ c ≤ s.zG g + 3)

end Cells

variable (n : ℕ) (es : List (ℕ × ℕ))

/-- Excluded pairs, the smaller thread first; counters at zero or at the last round are free. -/
def excludedG (i j : Fin 3) (p q : ℕ) : Prop :=
  0 < p ∧ p < roundsG g n es i ∧ 0 < q ∧ q < roundsG g n es j ∧
    match i, j with
    | 0, 1 => legal01G g n es p q = false
    | 1, 2 => legal12G g n es p q = false
    | 0, 2 => legal02G g n es p q = false
    | _, _ => False

instance (i j : Fin 3) (p q : ℕ) : Decidable (excludedG g n es i j p q) := by
  unfold excludedG
  split <;> infer_instance

/-- The words: thread 0 steps against 2 then 1, thread 1 against 0 then 2, thread 2 against 1
then 0, `rounds` times each. -/
def wordG (i : Fin 3) : List (Fin 3) :=
  (List.replicate (roundsG g n es i) (match i with
    | 0 => [2, 1]
    | 1 => [0, 2]
    | 2 => [1, 0])).flatten

/-- A letter is counted once per copy of the pair. -/
private theorem count_rep {α : Type*} [DecidableEq α] (c : α) (l : List α) (m : ℕ) :
    ((List.replicate m l).flatten).count c = m * l.count c := by
  rw [List.count_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]

/-- A thread meets each partner once per round. -/
private theorem count_wordG (i j : Fin 3) :
    (wordG g n es i).count j = if i = j then 0 else roundsG g n es i := by
  fin_cases i <;> fin_cases j <;> simp [wordG, count_rep]

/-- Only the pairs `01`, `12`, `02` are excluded. -/
private theorem lt_of_excludedG {i j : Fin 3} {p q : ℕ} (h : excludedG g n es i j p q) :
    i < j := by
  unfold excludedG at h
  fin_cases i <;> fin_cases j <;> simp_all

/-- The entry-selection table. -/
def tableG : Maze (Fin 3) where
  steps := wordG g n es
  bad i j p q := if i < j then excludedG g n es i j p q else excludedG g n es j i q p
  decBad _ _ _ _ := by infer_instance
  irrefl := by
    intro i
    exact List.count_eq_zero.1 (by rw [count_wordG, if_pos rfl])
  symm := by
    intro i j p q
    show (if i < j then _ else _) ↔ (if j < i then _ else _)
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_pos h, if_neg (not_lt_of_gt h)]
    · rw [if_neg (lt_irrefl i), if_neg (lt_irrefl i)]
      exact iff_of_false (fun h => lt_irrefl _ (lt_of_excludedG g n es h))
        (fun h => lt_irrefl _ (lt_of_excludedG g n es h))
    · rw [if_neg (not_lt_of_gt h), if_pos h]
  zero_free := by
    intro i j q h
    change if i < j then excludedG g n es i j 0 q else excludedG g n es j i q 0 at h
    split_ifs at h <;> obtain ⟨h1, h2, h3, h4, -⟩ := h <;> omega
  last_free := by
    intro i j q h
    change if i < j then excludedG g n es i j ((wordG g n es i).count j) q
      else excludedG g n es j i q ((wordG g n es i).count j) at h
    rw [count_wordG] at h
    split_ifs at h <;> obtain ⟨h1, h2, h3, h4, -⟩ := h <;> omega

end Spacing

variable (n : ℕ) (es : List (ℕ × ℕ))

/-- At spacing `12` the parametric table is the table. -/
theorem tableG_twelve : tableG 12 n es = table n es := rfl

/-! ## Replaying a run -/

/-- Thread `i` can step at `k`, as a Boolean. -/
private def enabledB (M : Maze (Fin 3)) (k : Fin 3 → ℕ) (i : Fin 3) : Bool :=
  match (M.steps i)[k i]? with
  | some j => !decide (M.bad i j (val M i j (k i) + 1) (val M j i (k j)))
  | none => false

private theorem enabledB_iff {M : Maze (Fin 3)} {k : Fin 3 → ℕ} {i : Fin 3} :
    enabledB M k i = true ↔ CEnabled M k i := by
  unfold enabledB CEnabled
  cases h : (M.steps i)[k i]? with
  | none => simp
  | some j => simp

/-- A position vector of three threads. -/
private def vec : ℕ × ℕ × ℕ → Fin 3 → ℕ
  | (a, _, _), 0 => a
  | (_, b, _), 1 => b
  | (_, _, c), 2 => c

/-- One step of thread `i`. -/
private def bump : Fin 3 → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, (a, b, c) => (a + 1, b, c)
  | 1, (a, b, c) => (a, b + 1, c)
  | 2, (a, b, c) => (a, b, c + 1)

private theorem vec_bump (i : Fin 3) (t : ℕ × ℕ × ℕ) :
    vec (bump i t) = Function.update (vec t) i (vec t i + 1) := by
  obtain ⟨a, b, c⟩ := t
  funext j
  fin_cases i <;> fin_cases j <;> rfl

private theorem vec_zero : vec (0, 0, 0) = fun _ => 0 := by
  funext i
  fin_cases i <;> rfl

/-- The vector after a run, if every step of the run is enabled. -/
private def replay (M : Maze (Fin 3)) : ℕ × ℕ × ℕ → List (Fin 3) → Option (ℕ × ℕ × ℕ)
  | t, [] => some t
  | t, i :: is => if enabledB M (vec t) i then replay M (bump i t) is else none

private theorem replay_sound {M : Maze (Fin 3)} (is : List (Fin 3)) :
    ∀ {t t' : ℕ × ℕ × ℕ}, CReach M (vec t) → replay M t is = some t' → CReach M (vec t') := by
  induction is with
  | nil =>
    intro t t' h e
    cases Option.some.inj e
    exact h
  | cons i is ih =>
    intro t t' h e
    unfold replay at e
    split_ifs at e with he
    exact ih (h.tail ⟨i, enabledB_iff.1 he, vec_bump i t⟩) e

/-- Some thread is unfinished and no thread can step, as a Boolean. -/
private def deadB (M : Maze (Fin 3)) (k : Fin 3 → ℕ) : Bool :=
  (decide (k 0 < (M.steps 0).length) || decide (k 1 < (M.steps 1).length) ||
      decide (k 2 < (M.steps 2).length)) &&
    !enabledB M k 0 && !enabledB M k 1 && !enabledB M k 2

private theorem deadEnd_of_deadB {M : Maze (Fin 3)} {k : Fin 3 → ℕ} (h : deadB M k = true) :
    DeadEnd M k := by
  simp only [deadB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hu, h0⟩, h1⟩, h2⟩ := h
  refine ⟨?_, fun i hi => ?_⟩
  · rcases hu with (hu | hu) | hu
    · exact ⟨0, hu⟩
    · exact ⟨1, hu⟩
    · exact ⟨2, hu⟩
  · have := enabledB_iff.2 hi
    fin_cases i <;> simp_all

/-! ## Spacing ten -/

/-- The run of the packet, `(112233)^10 (1122)^9 11211333133` in its 1-indexed threads. -/
private def run : List (Fin 3) :=
  (List.replicate 10 [0, 0, 1, 1, 2, 2]).flatten ++ (List.replicate 9 [0, 0, 1, 1]).flatten ++
    [0, 0, 1, 0, 0, 2, 2, 2, 0, 2, 2]

private theorem replay_run :
    replay (tableG 10 3 [(1, 2)]) (0, 0, 0) run = some (43, 39, 25) := by
  decide +kernel

private theorem deadB_end : deadB (tableG 10 3 [(1, 2)]) (vec (43, 39, 25)) = true := by
  decide +kernel

/-- The single edge `(1, 2)` on three nodes is a sorted edge list. -/
theorem spacing_ten_sorted : Sorted 3 [(1, 2)] := by
  unfold Sorted
  decide

/-- No edge leaves node `0`, so node `2` is not reachable. -/
theorem spacing_ten_unreachable : ¬Reaches 3 [(1, 2)] := by
  have stay : ∀ b, Relation.ReflTransGen (fun u v => (u, v) ∈ [((1 : ℕ), (2 : ℕ))]) 0 b →
      b = 0 := by
    intro b hb
    induction hb with
    | refl => rfl
    | tail _ hst ih =>
      subst ih
      simp at hst
  intro h
  exact absurd (stay _ h) (by decide)

/-- At spacing `10` the table reaches a dead end on the graph `[(1, 2)]`. -/
theorem spacing_ten_deadEnd :
    ∃ k, CReach (tableG 10 3 [(1, 2)]) k ∧ DeadEnd (tableG 10 3 [(1, 2)]) k := by
  refine ⟨vec (43, 39, 25), replay_sound run ?_ replay_run, deadEnd_of_deadB deadB_end⟩
  rw [vec_zero]
  exact Relation.ReflTransGen.refl

/-- At spacing `10` the equivalence of `deadEnd_iff_reaches` fails. -/
theorem spacing_ten_fails :
    ¬((∃ k, CReach (tableG 10 3 [(1, 2)]) k ∧ DeadEnd (tableG 10 3 [(1, 2)]) k) ↔
      Reaches 3 [(1, 2)]) :=
  fun h => spacing_ten_unreachable (h.1 spacing_ten_deadEnd)

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.tableG_twelve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.tableG_twelve

/-- info: 'Minerva.Process.Deadlock.EntrySelection.spacing_ten_sorted' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.spacing_ten_sorted

/-- info: 'Minerva.Process.Deadlock.EntrySelection.spacing_ten_unreachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.spacing_ten_unreachable

/-- info: 'Minerva.Process.Deadlock.EntrySelection.spacing_ten_deadEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.spacing_ten_deadEnd

/-- info: 'Minerva.Process.Deadlock.EntrySelection.spacing_ten_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.spacing_ten_fails

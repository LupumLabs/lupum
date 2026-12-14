import Minerva.Experiments.RunKoszul.AdmissionTrade
import Minerva.Experiments.RunKoszul.ResourceProfile

/-!
# A table with two resources and no two-row obstruction

The admitted and refused permutations of (0, 1, 2) form a three-row trade.
Every two-row choice fails to give such a trade. Two monotone resources
realize the entire table.
-/

namespace Minerva.Experiments.RunKoszul.AdmissionTrade.Examples

open ResourceCredit

abbrev Cell := Fin 3 × Fin 3 × Fin 3

def admittedRing : List Cell := [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
def refusedRing : List Cell := [(0, 2, 1), (1, 0, 2), (2, 1, 0)]

def accepts (p : Cell) : Prop :=
  p.1.val + p.2.1.val + p.2.2.val < 3 ∨ p = (1, 1, 1) ∨ p ∈ admittedRing

instance (p : Cell) : Decidable (accepts p) := by
  unfold accepts
  infer_instance

theorem requires_multiple_resources : ¬ ScalarAdmission accepts :=
  check_sound (admitted := admittedRing) (refused := refusedRing) (by decide)

private def xLoad : Fin 3 → Load
  | 0 => (0, 0)
  | 1 => (4, 2)
  | 2 => (5, 6)

private def yLoad : Fin 3 → Load
  | 0 => (0, 0)
  | 1 => (3, 4)
  | 2 => (5, 7)

private def zLoad : Fin 3 → Load
  | 0 => (0, 0)
  | 1 => (2, 3)
  | 2 => (7, 5)

theorem two_resources_suffice (x y z : Fin 3) :
    accepts (x, y, z) ↔ xLoad x + yLoad y + zLoad z ≤ ((10, 9) : Load) :=
  (by decide : ∀ x y z : Fin 3,
    accepts (x, y, z) ↔ xLoad x + yLoad y + zLoad z ≤ ((10, 9) : Load)) x y z

theorem profiles_monotone (i j : Fin 3) (ordered : i ≤ j) :
    xLoad i ≤ xLoad j ∧ yLoad i ≤ yLoad j ∧ zLoad i ≤ zLoad j :=
  (by decide : ∀ i j : Fin 3, i ≤ j →
    xLoad i ≤ xLoad j ∧ yLoad i ≤ yLoad j ∧ zLoad i ≤ zLoad j) i j ordered

private def rows : List Cell :=
  (List.finRange 3).flatMap fun x =>
    (List.finRange 3).flatMap fun y =>
      (List.finRange 3).map fun z => (x, y, z)

private theorem mem_rows (p : Cell) : p ∈ rows := by
  obtain ⟨x, y, z⟩ := p
  simp [rows]

private def countDigit (coordinate : Fin 3) : Nat := 3 ^ coordinate.val

private def pairKey (p q : Cell) : Nat × Nat × Nat :=
  ⟨countDigit p.1 + countDigit q.1,
    countDigit p.2.1 + countDigit q.2.1,
    countDigit p.2.2 + countDigit q.2.2⟩

private theorem matches_key {a b u v : Cell} (matched : Matches [a, b] [u, v]) :
    pairKey a b = pairKey u v := by
  have first := (matched.1.map countDigit).sum_eq
  have second := (matched.2.1.map countDigit).sum_eq
  have third := (matched.2.2.map countDigit).sum_eq
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at first second third
  simp only [pairKey, first, second, third]

private def keys (rows : List Cell) : List (Nat × Nat × Nat) :=
  rows.flatMap fun p => rows.map (pairKey p)

private theorem key_mem {rows : List Cell} {a b : Cell}
    (left : a ∈ rows) (right : b ∈ rows) : pairKey a b ∈ keys rows :=
  List.mem_flatMap.mpr ⟨a, left, List.mem_map.mpr ⟨b, right, rfl⟩⟩

private def accepted : List Cell := rows.filter fun p => decide (accepts p)
private def refused : List Cell := rows.filter fun p => decide (¬ accepts p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem keys_checked :
    (keys accepted).all (fun key => !decide (key ∈ keys refused)) = true := by
  decide

theorem no_two_row_trade {a b u v : Cell}
    (ha : accepts a) (hb : accepts b) (hu : ¬ accepts u) (hv : ¬ accepts v) :
    ¬ Matches [a, b] [u, v] := by
  have first : pairKey a b ∈ keys accepted := key_mem (rows := accepted)
    (by simp [accepted, mem_rows, ha]) (by simp [accepted, mem_rows, hb])
  have last : pairKey u v ∈ keys refused := key_mem (rows := refused)
    (by simp [refused, mem_rows, hu]) (by simp [refused, mem_rows, hv])
  have absent : pairKey a b ∉ keys refused := by
    simpa using List.all_eq_true.mp keys_checked _ first
  intro matched
  exact absent ((matches_key matched).symm ▸ last)

/--
info: 'Minerva.Experiments.RunKoszul.AdmissionTrade.Examples.requires_multiple_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms requires_multiple_resources

/-- info: 'Minerva.Experiments.RunKoszul.AdmissionTrade.Examples.two_resources_suffice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms two_resources_suffice

/--
info: 'Minerva.Experiments.RunKoszul.AdmissionTrade.Examples.no_two_row_trade' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms no_two_row_trade

end Minerva.Experiments.RunKoszul.AdmissionTrade.Examples

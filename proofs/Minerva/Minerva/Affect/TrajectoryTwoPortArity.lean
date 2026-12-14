import Minerva.Affect.TrajectoryTwoPortSymbols
import Minerva.Affect.TrajectoryRowLocal

/-!
# Row-local arity at the two-entry corner

This module instantiates `Minerva.Affect.TrajectoryRowLocal` at the 400-row corner of
`Minerva.Affect.TrajectoryTwoPortSymbols`. The rows are `Interp`, the columns are the 25 trees,
and the answer of a tree at a row is its bare exit: `ev t z = forget (eval t z)`.

* `Fintype Interp` and `Fintype Tree` from the enumerations `allInterps` and `allTrees`
  (`card_interp`, `card_tree`).
* `cf_iff_kwise`: CF at the bound `k` is `k`-wise realizability. CF reads lists, which can repeat
  rows; `KWise` reads finite sets. `realizes_iff`: a column of `ev` is a tree family.
* `corner_arity`: the arity `a` is 3. The upper bound is `cf_three_corner_iff`; the peek family
  `collapsed` (`cf_two_admits_peek`) is 2-wise realizable and is not a column.
* `corner_core6_isCore`: the six rows `core6` with the labels `coreLabel` are a core.
  `corner_restrict_core6`: on the subdomain `core6` the arity is 6. `corner_H_lower`: `6 ≤ H`.
* `corner_core_le_eight`: each core has at most 8 rows (`core_length_le_eight`).
  `corner_H_upper`: `H ≤ 8`. `corner_bounds`: `a = 3` and `6 ≤ H ≤ 8`.

Non-claims. `H = 6` is not mechanized: the trace that excludes cores of 7 and 8 rows is
finite evidence, and this module only gives its premise `H ≤ 8`. The answer is the bare exit; the
answer that keeps the prefix at an abnormal exit is not instantiated. No capture model, no
legality relation, one root class.
-/

namespace Minerva.Affect.TrajectoryTwoPortArity

open Minerva.Affect.TrajectoryTwoPort
open Minerva.Affect.TrajectoryTwoPortRelation
open Minerva.Affect.TrajectoryTwoPortSymbols
open Minerva.Affect.TrajectoryRowLocal

/-- The rows of the corner, from the enumeration `allInterps`. -/
instance fintypeInterp : Fintype Interp := Fintype.ofList allInterps mem_allInterps

/-- The trees of the corner, from the enumeration `allTrees`. -/
instance fintypeTree : Fintype Tree := Fintype.ofList allTrees mem_allTrees

/-- The corner has 400 rows. -/
theorem card_interp : Fintype.card Interp = 400 := by
  show allInterps.toFinset.card = 400
  rw [List.toFinset_card_of_nodup allInterps_nodup, allInterps_length]

/-- The corner has 25 trees. -/
theorem card_tree : Fintype.card Tree = 25 := by
  show allTrees.toFinset.card = 25
  rw [List.toFinset_card_of_nodup allTrees_nodup, allTrees_length]

/-- The answer matrix of the corner: the bare exit of each tree at each row. -/
def ev (t : Tree) (z : Interp) : Exit := forget (eval t z)

/-- CF at the bound `k` is `k`-wise realizability (`rel_real`). -/
theorem cf_iff_kwise (k : ℕ) (c : Interp → Exit) : CF k c ↔ KWise ev k c := by
  constructor
  · intro hc F hF
    obtain ⟨t, -, ht⟩ := (rel_real F.toList c).mp
      (hc F.toList (by rw [Finset.length_toList]; exact hF))
    exact ⟨t, fun z hz => (ht z (Finset.mem_toList.mpr hz)).symm⟩
  · intro hk F hF
    obtain ⟨t, ht⟩ := hk F.toFinset ((List.toFinset_card_le F).trans hF)
    exact (rel_real F c).mpr ⟨t, mem_allTrees t, fun z hz => (ht z (List.mem_toFinset.mpr hz)).symm⟩

/-- A column of `ev` is a tree family. -/
theorem realizes_iff (c : Interp → Exit) :
    (∃ t, ev t = c) ↔ ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) :=
  ⟨fun ⟨t, ht⟩ => ⟨t, fun Φ => (congrFun ht Φ).symm⟩,
    fun ⟨t, ht⟩ => ⟨t, funext fun Φ => (ht Φ).symm⟩⟩

/-- the arity of the corner is 3. -/
theorem corner_arity : arity ev = 3 := by
  apply le_antisymm
  · exact (arity_le_iff 3).mpr fun c hc =>
      (realizes_iff c).mpr ((cf_three_corner_iff c).mp ((cf_iff_kwise 3 c).mpr hc))
  · exact Nat.succ_le_of_lt ((lt_arity_iff 2).mpr ⟨collapsed,
      (cf_iff_kwise 2 _).mp cf_two_admits_peek.1.1,
      fun h => cf_two_admits_peek.1.2 ((realizes_iff _).mp h)⟩)

/-- The core rows as a finite set have six members. -/
theorem core6_card : core6.toFinset.card = 6 := by
  rw [List.toFinset_card_of_nodup core6_nodup, core6_length]

/-- the six rows `core6` with the labels `coreLabel` are a core. -/
theorem corner_core6_isCore : IsCore ev core6.toFinset coreLabel := by
  refine ⟨fun ⟨t, ht⟩ => core6_not_real ⟨t, mem_allTrees t, fun z hz =>
    (ht z (List.mem_toFinset.mpr hz)).symm⟩, fun y hy => ?_⟩
  obtain ⟨t, -, ht⟩ := core6_delete y (List.mem_toFinset.mp hy)
  refine ⟨t, fun z hz => (ht z ?_).symm⟩
  obtain ⟨hne, hz'⟩ := Finset.mem_erase.mp hz
  exact mem_erase_ne hne (List.mem_toFinset.mp hz')

/-- On the subdomain `core6` the arity is 6. -/
theorem corner_restrict_core6 : arity (restrict ev core6.toFinset) = 6 :=
  (arity_restrict_core corner_core6_isCore).trans core6_card

/-- the hereditary number of the corner is at least 6. -/
theorem corner_H_lower : 6 ≤ H ev :=
  core6_card ▸ core_le_H corner_core6_isCore

/-- each core of the corner has at most 8 rows. -/
theorem corner_core_le_eight {Y : Finset Interp} {c : Interp → Exit} (h : IsCore ev Y c) :
    Y.card ≤ 8 := by
  rw [← Finset.length_toList]
  refine core_length_le_eight (Finset.nodup_toList Y)
    (fun ⟨t, _, ht⟩ => h.1 ⟨t, fun z hz => (ht z (Finset.mem_toList.mpr hz)).symm⟩)
    fun y hy => ?_
  obtain ⟨t, ht⟩ := h.2 y (Finset.mem_toList.mp hy)
  refine ⟨t, mem_allTrees t, fun z hz => (ht z ?_).symm⟩
  obtain ⟨hne, hz'⟩ := ((Finset.nodup_toList Y).mem_erase_iff).mp hz
  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_toList.mp hz'⟩

/-- the hereditary number of the corner is at most 8. -/
theorem corner_H_upper : H ev ≤ 8 :=
  H_le_of_cores fun _ _ h => corner_core_le_eight h

/-- and at the corner: `a = 3` and `6 ≤ H ≤ 8`. -/
theorem corner_bounds : arity ev = 3 ∧ 6 ≤ H ev ∧ H ev ≤ 8 :=
  ⟨corner_arity, corner_H_lower, corner_H_upper⟩

end Minerva.Affect.TrajectoryTwoPortArity

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.TrajectoryTwoPortArity.card_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortArity.card_interp

/-- info: 'Minerva.Affect.TrajectoryTwoPortArity.card_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortArity.card_tree

/-- info: 'Minerva.Affect.TrajectoryTwoPortArity.cf_iff_kwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortArity.cf_iff_kwise

/-- info: 'Minerva.Affect.TrajectoryTwoPortArity.realizes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortArity.realizes_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortArity.corner_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortArity.corner_arity

/-- info: 'Minerva.Affect.TrajectoryTwoPortArity.core6_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortArity.core6_card

/-- info: 'Minerva.Affect.TrajectoryTwoPortArity.corner_core6_isCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortArity.corner_core6_isCore

/-- info: 'Minerva.Affect.TrajectoryTwoPortArity.corner_restrict_core6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortArity.corner_restrict_core6

/-- info: 'Minerva.Affect.TrajectoryTwoPortArity.corner_H_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortArity.corner_H_lower

/-- info: 'Minerva.Affect.TrajectoryTwoPortArity.corner_core_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortArity.corner_core_le_eight

/-- info: 'Minerva.Affect.TrajectoryTwoPortArity.corner_H_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortArity.corner_H_upper

/-- info: 'Minerva.Affect.TrajectoryTwoPortArity.corner_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortArity.corner_bounds

import Lupum.Order.LegalMergeOneBit
import Lupum.Order.LegalMergeRank
import Mathlib.Data.Fintype.Powerset

/-!
# The five-test obstruction

Tests 0, 1, 2 join the root 0 to tags 1, 2, 3, respectively. Tests 3 and
4 connect tags 1 and 2 to tag 4. The root votes (r,r,s) and tag 3 has just
one label. The remaining tags have independent votes on their two tests.
-/

namespace Lupum.Order.LegalMerge.Five

-- An infinite private alphabet would make Nat.card report zero.
example (_T : Table Unit Unit (fun _ => ℕ)) : True := by
  fail_if_success
    let _ : Prop := _T.Feasible (fun _ => 0)
  trivial

abbrev Index := Fin 5

def pick (e : Index) (b : Bool) : Index :=
  if b then (if e < 3 then e + 1 else 4) else (if e < 3 then 0 else e - 2)

def budget (v : Index) : ℕ := if v = 3 then 1 else 2

def table : Table Index Index (fun _ => Bool × Bool) where
  roster e := {pick e false, pick e true}
  nonempty e := ⟨pick e true, by simp⟩
  antichain := by decide
  vote v x e := if e = 2 ∨ (v = 1 ∧ e = 3) ∨ e = 4 then x.2 else x.1

/-- Test 2 cannot be sent to tag 3. Sending it to the root forces the
other four choices around the cycle until the root also needs test 1. -/
theorem infeasible : ¬ table.Feasible budget := by
  have ends : table.Endpoints pick := by unfold Table.Endpoints; decide
  apply (table.infeasible_iff_paths budget pick ends (by decide) (by decide)).mpr
  refine ⟨2, ?_, Relation.ReflTransGen.single ?_⟩
  · refine Relation.ReflTransGen.head (b := (0, true)) ?_
      (.head (b := (3, true)) ?_ (.head (b := (4, false)) ?_
      (.head (b := (1, false)) ?_ (.single ?_))))
    all_goals simp only [Implies, Table.Conflict, Table.Compatible]; decide
  · simp only [Implies, Table.Conflict, Table.Compatible]
    decide

/-- Locally affordable alternatives. The root can select either the repeated
pair or the third column. Tag 3 cannot afford its sole test. -/
def block (v : Index) (b : Bool) : Finset Index :=
  if v = 0 then if b then {2} else {0, 1}
  else if v = 1 then if b then {3} else {0}
  else if v = 2 then if b then {4} else {1}
  else if v = 3 then ∅
  else if b then {4} else {3}

def choice (F : Finset Index) (v : Index) : Finset Index :=
  let left := block v false ∩ F
  let right := block v true ∩ F
  if left.card < right.card then right else left

private theorem counts : ∀ F : Finset Index, F.card ≤ ∑ v, (choice F v).card := by
  decide

private theorem valid (v : Index) (b : Bool) :
    (∀ e ∈ block v b, v ∈ table.roster e) ∧
    table.projectionSize v (block v b) ≤ budget v := by
  have lo : ∀ v, 1 ≤ budget v := by decide
  have hi : ∀ v, budget v ≤ 2 := by decide
  rw [table.projection_iff_compatible v _ (lo v) (hi v)]
  unfold Table.Compatible
  revert v b
  decide

/-- The root's affordable pair cannot augment its affordable singleton. -/
theorem nonexchange :
    table.projectionSize 0 {2} ≤ budget 0 ∧
    table.projectionSize 0 {0, 1} ≤ budget 0 ∧
    ∀ e ∈ ({0, 1} : Finset Index), ¬ table.projectionSize 0 {e, 2} ≤ budget 0 := by
  refine ⟨(valid 0 true).2, (valid 0 false).2, ?_⟩
  simp only [table.projection_iff_compatible 0 _ (show 1 ≤ budget 0 by decide)
    (show budget 0 ≤ 2 by decide), Table.Compatible]
  decide

/-- All 32 inequalities pass. For each subset the larger intersection
with the two alternatives gives an explicit lower bound on each rank. -/
theorem all_counts (F : Finset Index) :
    F.card ≤ ∑ v, table.localRank v (budget v) F := by
  refine (counts F).trans (Finset.sum_le_sum fun v _ => ?_)
  have witness : ∃ b, choice F v = block v b ∩ F := by
    unfold choice
    dsimp only
    split
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨b, hb⟩ := witness
  rw [hb]
  exact table.card_le_localRank Finset.inter_subset_right
    (fun e he => (valid v b).1 e (Finset.inter_subset_left he))
    ((table.projectionSize_mono v Finset.inter_subset_left).trans (valid v b).2)

end Lupum.Order.LegalMerge.Five

/-- info: 'Lupum.Order.LegalMerge.Five.infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Five.infeasible

/-- info: 'Lupum.Order.LegalMerge.Five.nonexchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Five.nonexchange

/-- info: 'Lupum.Order.LegalMerge.Five.all_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Five.all_counts

import MinervaOrder.RankedDemand

/-!
# Frozen fibres do not link

Each component has all-seed least closure with its imports fixed. Their exact
unit actions on the shared height-two carrier nevertheless fork. The changing
import revokes a release obligation; no full-carrier barrier was supplied.
-/

namespace MinervaOrder.FrozenImport

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure MinervaOrder.RankedDemand

/-- The driver reaches two; a zero import releases the latch except at driver value one. -/
def xy (z : ℕ) : Net ![1, 2] := fun s =>
  ⟨![max (s.1 0) (if s.1 1 ≠ 1 ∧ z = 0 then 1 else 0), 2], by
    intro i
    fin_cases i <;> simp
    have hx : s.1 0 ≤ 1 := s.2 0
    split_ifs <;> omega⟩

def xyDemand (z : ℕ) : Net ![1, 2] := fun _ =>
  ⟨![if z = 0 then 1 else 0, 2], by intro i; fin_cases i <;> simp; split_ifs <;> omega⟩

theorem xy_certificate (z : ℕ) : Certificate (xy z) (xyDemand z) ![1, 0] where
  inflationary s i := by
    fin_cases i <;> simp [xy]
    exact s.2 1
  support s i he := by
    fin_cases i
    · simp [Enabled, xy, Deficit, xyDemand] at he ⊢
      split_ifs at he ⊢ <;> omega
    · exact he
  descent s i hd hn := by
    fin_cases i
    · refine ⟨1, by decide, ?_⟩
      simp [Deficit, xyDemand, Enabled, xy] at hd hn ⊢
      split_ifs at hd hn <;> omega
    · exact False.elim (hn hd)

theorem xy_leastClosure (z : ℕ) (s : Box ![1, 2]) : LeastClosure (unit (xy z)) s :=
  (xy_certificate z).leastClosure (fun _ _ _ => le_rfl) s

/-- The second component observes a fixed driver and raises its own Boolean coordinate. -/
def latch (y : ℕ) : Net (fun _ : Fin 1 => 1) := fun s =>
  ⟨fun i => max (s.1 i) (if 1 ≤ y then 1 else 0), fun i => by
    change max (s.1 i) (if 1 ≤ y then 1 else 0) ≤ 1
    have hs : s.1 i ≤ 1 := s.2 i
    split_ifs <;> omega⟩

theorem latch_leastClosure (y : ℕ) (s : Box (fun _ : Fin 1 => 1)) :
    LeastClosure (unit (latch y)) s := by
  apply UnitEnvelope.leastClosure_of_crossEnabled
  intro x j i hj hji _
  exact False.elim (hji (Subsingleton.elim j i))

def projectXY (s : Box ![1, 2, 1]) : Box ![1, 2] :=
  ⟨![s.1 0, s.1 1], by intro i; fin_cases i; exact s.2 0; exact s.2 1⟩

def projectZ (s : Box ![1, 2, 1]) : Box (fun _ : Fin 1 => 1) :=
  ⟨fun _ => s.1 2, fun _ => s.2 2⟩

/-- Coordinate ownership preserves these component denotations exactly. -/
def linked : Net ![1, 2, 1] := fun s =>
  ⟨![(xy (s.1 2) (projectXY s)).1 0, (xy (s.1 2) (projectXY s)).1 1,
      (latch (s.1 1) (projectZ s)).1 0], by
    intro i
    fin_cases i
    · exact (xy (s.1 2) (projectXY s)).2 0
    · exact (xy (s.1 2) (projectXY s)).2 1
    · exact (latch (s.1 1) (projectZ s)).2 0⟩

theorem linked_xy (s : Box ![1, 2, 1]) :
    projectXY (linked s) = xy (s.1 2) (projectXY s) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem linked_z (s : Box ![1, 2, 1]) :
    projectZ (linked s) = latch (s.1 1) (projectZ s) := by
  apply Subtype.ext
  funext i
  fin_cases i
  rfl

/-- A selected component step uses the import at that step's input state. -/
theorem linked_unit_xy (s : Box ![1, 2, 1]) (i : Fin 2) :
    projectXY (unit linked i.castSucc s) = unit (xy (s.1 2)) i (projectXY s) := by
  have heq : Enabled linked s i.castSucc ↔ Enabled (xy (s.1 2)) (projectXY s) i := by
    fin_cases i <;> rfl
  by_cases he : Enabled linked s i.castSucc
  · rw [unit_of_enabled he, unit_of_enabled (heq.mp he)]
    apply Subtype.ext
    funext j
    fin_cases i <;> fin_cases j <;>
      simp [projectXY, fire, SignedEnvelope.raise, SignedFeedback.raise]
  · rw [unit_of_not_enabled he, unit_of_not_enabled (fun hx => he (heq.mpr hx))]

theorem linked_unit_z (s : Box ![1, 2, 1]) :
    projectZ (unit linked 2 s) = unit (latch (s.1 1)) 0 (projectZ s) := by
  have heq : Enabled linked s 2 ↔ Enabled (latch (s.1 1)) (projectZ s) 0 := Iff.rfl
  by_cases he : Enabled linked s 2
  · rw [unit_of_enabled he, unit_of_enabled (heq.mp he)]
    apply Subtype.ext
    funext j
    fin_cases j
    simp [projectZ, fire, SignedEnvelope.raise, SignedFeedback.raise]
  · rw [unit_of_not_enabled he, unit_of_not_enabled (fun hx => he (heq.mpr hx))]

theorem linked_inflationary : Inflationary linked := by
  intro s i
  fin_cases i
  · exact (xy_certificate (s.1 2)).inflationary (projectXY s) 0
  · exact (xy_certificate (s.1 2)).inflationary (projectXY s) 1
  · exact le_max_left _ _

def seed : Box ![1, 2, 1] := ⟨![0, 0, 0], by decide⟩
def early : Box ![1, 2, 1] := ⟨![1, 2, 1], by decide⟩
def revoked : Box ![1, 2, 1] := ⟨![0, 2, 1], by decide⟩

theorem linked_fork : Fork linked seed := by
  refine ⟨early, revoked, ⟨[0, 1, 1, 2], ?_⟩, ⟨[1, 2, 1], ?_⟩, ?_, ?_, ?_⟩ <;> decide

theorem linked_not_barrier : ¬Barrier (unit linked) := by
  intro hb
  have hu := hb seed revoked (by decide) (by decide) 0 0
  exact (by decide : ¬(unit linked 0 seed).1 0 ≤ revoked.1 0) hu

/-- The fibre's effective demand is antitone in the import that linking activates. -/
theorem effective_demand_not_monotone : ¬Monotone (fun s : Box ![1, 2, 1] =>
    (xyDemand (s.1 2) (projectXY s)).1 0) := by
  let z : Box ![1, 2, 1] := ⟨![0, 0, 1], by decide⟩
  intro hm
  exact (by decide : ¬(xyDemand (seed.1 2) (projectXY seed)).1 0 ≤
    (xyDemand (z.1 2) (projectXY z)).1 0) (hm (show seed ≤ z by decide))

end MinervaOrder.FrozenImport

/-- info: 'MinervaOrder.FrozenImport.xy_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrozenImport.xy_certificate

/-- info: 'MinervaOrder.FrozenImport.xy_leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrozenImport.xy_leastClosure

/-- info: 'MinervaOrder.FrozenImport.latch_leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrozenImport.latch_leastClosure

/-- info: 'MinervaOrder.FrozenImport.linked_xy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrozenImport.linked_xy

/-- info: 'MinervaOrder.FrozenImport.linked_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrozenImport.linked_z

/-- info: 'MinervaOrder.FrozenImport.linked_unit_xy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrozenImport.linked_unit_xy

/-- info: 'MinervaOrder.FrozenImport.linked_unit_z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrozenImport.linked_unit_z

/-- info: 'MinervaOrder.FrozenImport.linked_inflationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrozenImport.linked_inflationary

/-- info: 'MinervaOrder.FrozenImport.linked_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrozenImport.linked_fork

/-- info: 'MinervaOrder.FrozenImport.linked_not_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrozenImport.linked_not_barrier

/-- info: 'MinervaOrder.FrozenImport.effective_demand_not_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrozenImport.effective_demand_not_monotone

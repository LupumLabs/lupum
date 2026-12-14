import MinervaOrder.ThresholdProgram

/-!
# Threshold path projection and lifting

Concrete unit steps project to a stutter or an abstract unit step. A changing
abstract action lifts from the supplied concrete state by a positive number of
repetitions of that same action, ending at the next boundary. These are actual
unit words; no target-jump semantics enter the lifting theorem.
-/

namespace MinervaOrder.Threshold

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure

variable {ι : Type*} [DecidableEq ι] {h : ι → ℕ}

/-- Replace one lawful coordinate, retaining every other concrete value. -/
def put (x : Box h) (i : ι) (v : ℕ) (hv : v ≤ h i) : Box h :=
  ⟨Function.update x.1 i v, fun j => by
    by_cases hj : j = i
    · subst j; simpa using hv
    · simpa [Function.update_of_ne hj] using x.2 j⟩

@[simp] theorem put_self (x : Box h) (i : ι) (v : ℕ) (hv : v ≤ h i) :
    (put x i v hv).1 i = v := Function.update_self _ _ _

@[simp] theorem put_other (x : Box h) {i j : ι} (v : ℕ) (hv : v ≤ h i) (hj : j ≠ i) :
    (put x i v hv).1 j = x.1 j := Function.update_of_ne hj _ _

@[simp] theorem put_same (x : Box h) (i : ι) : put x i (x.1 i) (x.2 i) = x := by
  apply Subtype.ext
  exact Function.update_eq_self _ _

namespace Program

/-- Repeating one action is justified at every source value of the interval. -/
theorem repeat_eq_put (P : Program h) (x : Box h) (i : ι) (n : ℕ)
    (hb : x.1 i + n ≤ h i)
    (hg : ∀ v, ∀ hv : v ≤ h i, x.1 i ≤ v → v < x.1 i + n →
      (P.guard i).eval (put x i v hv).1 = true) :
    stepWord (unit P.net) (List.replicate n i) x = put x i (x.1 i + n) hb := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb' : x.1 i + n ≤ h i := by omega
    have ih' := ih hb' (fun v hv hlo hhi => hg v hv hlo (by omega))
    rw [List.replicate_succ', stepWord_append, ih']
    simp only [stepWord_cons, stepWord_nil]
    have hen : Enabled P.net (put x i (x.1 i + n) hb') i :=
      (P.enabled_iff _ _).mpr ⟨hg _ hb' (by omega) (by omega), by simp; omega⟩
    rw [unit_of_enabled hen]
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst j; simp [fire, Nat.add_assoc]
    · simp [fire, hj]

variable [Fintype ι]

/-- The source interval of a boundary block is wholly within one cell vector. -/
theorem project_put_before (P : Program h) (x : Box h) (i : ι)
    (hx : x.1 i < h i) {v : ℕ} (hv : v ≤ h i) (hlo : x.1 i ≤ v)
    (hhi : v < (P.partition i).next (x.1 i) hx) :
    P.project (put x i v hv) = P.project x := by
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst j
    simpa only [project, put_self] using (P.partition i).index_before_next hx hlo hhi
  · change (P.partition j).index ((put x i v hv).1 j) = _
    rw [put_other _ _ _ hj]
    rfl

/-- An enabled action reaches the next boundary by exactly the claimed unit word. -/
theorem boundary_word (P : Program h) (x : Box h) (i : ι) (hen : Enabled P.net x i) :
    let b := (P.partition i).next (x.1 i) hen.lt_height
    stepWord (unit P.net) (List.replicate (b - x.1 i) i) x =
      put x i b ((P.partition i).next_le_cap hen.lt_height) := by
  dsimp only
  have hb := (P.partition i).next_le_cap hen.lt_height
  have hlt := (P.partition i).lt_next hen.lt_height
  have hsum : x.1 i + ((P.partition i).next (x.1 i) hen.lt_height - x.1 i) =
      (P.partition i).next (x.1 i) hen.lt_height := by omega
  have hr := P.repeat_eq_put x i _ (hsum ▸ hb) (by
    intro v hv hlo hhi
    rw [hsum] at hhi
    rw [P.guard_const (P.project_put_before x i hen.lt_height hv hlo hhi) i]
    exact (P.enabled_iff x i).mp hen |>.1)
  simpa only [hsum] using hr

/-- Every boundary block has a positive repetition count. -/
theorem boundary_count_positive (P : Program h) (x : Box h) (i : ι)
    (hen : Enabled P.net x i) :
    0 < (P.partition i).next (x.1 i) hen.lt_height - x.1 i :=
  Nat.sub_pos_of_lt ((P.partition i).lt_next hen.lt_height)

/-- Every skipped source in a boundary block enables the selected unit action. -/
theorem boundary_source_enabled (P : Program h) (x : Box h) (i : ι)
    (hen : Enabled P.net x i) {v : ℕ} (hv : v ≤ h i) (hlo : x.1 i ≤ v)
    (hhi : v < (P.partition i).next (x.1 i) hen.lt_height) :
    Enabled P.net (put x i v hv) i := by
  apply (P.enabled_iff _ _).mpr
  constructor
  · rw [P.guard_const (P.project_put_before x i hen.lt_height hv hlo hhi) i]
    exact (P.enabled_iff x i).mp hen |>.1
  · simp only [put_self]
    exact hhi.trans_le ((P.partition i).next_le_cap hen.lt_height)

/-- The lifted endpoint projects to the selected abstract unit successor. -/
theorem project_boundary (P : Program h) (x : Box h) (i : ι) (hen : Enabled P.net x i) :
    P.project (put x i ((P.partition i).next (x.1 i) hen.lt_height)
      ((P.partition i).next_le_cap hen.lt_height)) =
      unit P.quotient.net i (P.project x) := by
  rw [unit_of_enabled ((P.enabled_project x i).mpr hen)]
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst j
    simpa only [project, put_self, fire, raise_apply_self] using
      (P.partition i).index_next hen.lt_height
  · simp only [project, put_other _ _ _ hj, fire, raise_apply_ne _ _ hj]

/-- Each selected quotient action lifts from this exact concrete source. -/
theorem lift_action (P : Program h) (x : Box h) (i : ι) :
    ∃ y, Reachable (unit P.net) x y ∧ P.project y = unit P.quotient.net i (P.project x) := by
  by_cases hen : Enabled P.net x i
  · refine ⟨_, ⟨_, P.boundary_word x i hen⟩, P.project_boundary x i hen⟩
  · refine ⟨x, Reachable.refl _ _, ?_⟩
    exact (unit_of_not_enabled (fun ha => hen ((P.enabled_project x i).mp ha))).symm

/-- A concrete unit step projects to a stutter or the corresponding unit action. -/
theorem project_action (P : Program h) (x : Box h) (i : ι) :
    P.project (unit P.net i x) = P.project x ∨
      P.project (unit P.net i x) = unit P.quotient.net i (P.project x) := by
  by_cases hen : Enabled P.net x i
  · rw [unit_of_enabled hen]
    obtain hs | hs := (P.partition i).index_succ (x.1 i)
    · left
      apply Subtype.ext
      funext j
      by_cases hj : j = i
      · subst j; simpa only [project, fire, raise_apply_self] using hs
      · simp only [project, fire, raise_apply_ne _ _ hj]
    · right
      rw [unit_of_enabled ((P.enabled_project x i).mpr hen)]
      apply Subtype.ext
      funext j
      by_cases hj : j = i
      · subst j; simpa only [project, fire, raise_apply_self] using hs
      · simp only [project, fire, raise_apply_ne _ _ hj]
  · exact Or.inl (congrArg P.project (unit_of_not_enabled hen))

/-- Finite concrete paths project after omitting all within-cell stutters. -/
theorem project_reachable (P : Program h) {x y : Box h}
    (hr : Reachable (unit P.net) x y) :
    Reachable (unit P.quotient.net) (P.project x) (P.project y) := by
  obtain ⟨w, rfl⟩ := hr
  induction w generalizing x with
  | nil => exact Reachable.refl _ _
  | cons i w ih =>
    have hs : Reachable (unit P.quotient.net) (P.project x) (P.project (unit P.net i x)) := by
      obtain hs | hs := P.project_action x i
      · rw [hs]; exact Reachable.refl _ _
      · rw [hs]; exact (Reachable.refl _ _).step i
    exact SignedEnvelope.Reachable.trans' hs ih

/-- Abstract paths lift while retaining the original seed's within-cell values. -/
theorem lift_reachable (P : Program h) {x : Box h} {a : Box P.height}
    (hr : Reachable (unit P.quotient.net) (P.project x) a) :
    ∃ y, Reachable (unit P.net) x y ∧ P.project y = a := by
  obtain ⟨w, rfl⟩ := hr
  induction w generalizing x with
  | nil => exact ⟨x, Reachable.refl _ _, rfl⟩
  | cons i w ih =>
    obtain ⟨y, hy, hp⟩ := P.lift_action x i
    obtain ⟨z, hz, hq⟩ := ih (x := y)
    exact ⟨z, SignedEnvelope.Reachable.trans' hy hz, by simpa only [stepWord_cons, ← hp] using hq⟩

end Program
end MinervaOrder.Threshold

/-- info: 'MinervaOrder.Threshold.put_self' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.put_self

/-- info: 'MinervaOrder.Threshold.put_other' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.put_other

/-- info: 'MinervaOrder.Threshold.put_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.put_same

/-- info: 'MinervaOrder.Threshold.Program.repeat_eq_put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.repeat_eq_put

/-- info: 'MinervaOrder.Threshold.Program.project_put_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.project_put_before

/-- info: 'MinervaOrder.Threshold.Program.boundary_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.boundary_word

/-- info: 'MinervaOrder.Threshold.Program.boundary_count_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.boundary_count_positive

/-- info: 'MinervaOrder.Threshold.Program.boundary_source_enabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.boundary_source_enabled

/-- info: 'MinervaOrder.Threshold.Program.project_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.project_boundary

/-- info: 'MinervaOrder.Threshold.Program.lift_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.lift_action

/-- info: 'MinervaOrder.Threshold.Program.project_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.project_action

/-- info: 'MinervaOrder.Threshold.Program.project_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.project_reachable

/-- info: 'MinervaOrder.Threshold.Program.lift_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.lift_reachable

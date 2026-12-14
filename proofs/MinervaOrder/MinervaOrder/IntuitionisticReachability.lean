import MinervaOrder.IntuitionisticPresentation

/-!
# Exact finite reachability

Each pivot closes composition through one world while preserving previously
closed pivots. The final relation is transitive and contains exactly recorded
paths. Distinct cyclic worlds require no quotient or path-length argument.
-/

namespace MinervaOrder.Intuitionistic.Finite.Reachability

variable {n : ℕ}

def pivot (access : Fin n → Fin n → Bool) (via source target : Fin n) : Bool :=
  access source target || (access source via && access via target)

def ClosedAt (access : Fin n → Fin n → Bool) (via : Fin n) : Prop :=
  ∀ source target, access source via = true → access via target = true →
    access source target = true

theorem pivot_extends (access : Fin n → Fin n → Bool) (via source target : Fin n)
    (edge : access source target = true) : pivot access via source target = true := by
  simp [pivot, edge]

theorem pivot_row (access : Fin n → Fin n → Bool) (via target : Fin n) :
    pivot access via via target = access via target := by
  cases value : access via target <;> simp [pivot, value]

theorem pivot_column (access : Fin n → Fin n → Bool) (via source : Fin n) :
    pivot access via source via = access source via := by
  cases value : access source via <;> simp [pivot, value]

theorem pivot_closed (access : Fin n → Fin n → Bool) (via : Fin n) :
    ClosedAt (pivot access via) via := by
  intro source target first second
  rw [pivot_column] at first
  rw [pivot_row] at second
  simp [pivot, first, second]

theorem pivot_preserves (access : Fin n → Fin n → Bool) (via previous : Fin n)
    (closed : ClosedAt access previous) : ClosedAt (pivot access via) previous := by
  intro source target first second
  simp only [pivot, Bool.or_eq_true, Bool.and_eq_true] at first second ⊢
  rcases first with first | ⟨left, middle⟩ <;>
    rcases second with second | ⟨middle', right⟩
  · exact Or.inl (closed source target first second)
  · exact Or.inr ⟨closed source via first middle', right⟩
  · exact Or.inr ⟨left, closed via target middle second⟩
  · exact Or.inr ⟨left, right⟩

def sweep (access : Fin n → Fin n → Bool) (via : Fin n) (cursor : ℕ)
    (source target : Fin n) : Bool :=
  if source.val * n + target.val < cursor then pivot access via source target
  else access source target

theorem sweep_pivot_row (access : Fin n → Fin n → Bool) (via target : Fin n)
    (cursor : ℕ) : sweep access via cursor via target = access via target := by
  simp [sweep, pivot_row]

theorem sweep_pivot_column (access : Fin n → Fin n → Bool) (via source : Fin n)
    (cursor : ℕ) : sweep access via cursor source via = access source via := by
  simp [sweep, pivot_column]

theorem sweep_cell (access : Fin n → Fin n → Bool) (via source target : Fin n) :
    pivot (sweep access via (source.val * n + target.val)) via source target =
      pivot access via source target := by
  rw [pivot, sweep_pivot_column, sweep_pivot_row]
  simp [sweep, pivot]

theorem index_injective (source target otherSource otherTarget : Fin n)
    (same : source.val * n + target.val = otherSource.val * n + otherTarget.val) :
    source = otherSource ∧ target = otherTarget := by
  have hs : source.val = otherSource.val := by
    by_contra different
    rcases lt_or_gt_of_ne different with before | after
    · have order := Nat.mul_le_mul_right n (show source.val + 1 ≤ otherSource.val by omega)
      have := target.isLt
      simp only [Nat.add_mul, Nat.one_mul] at order
      omega
    · have order := Nat.mul_le_mul_right n (show otherSource.val + 1 ≤ source.val by omega)
      have := otherTarget.isLt
      simp only [Nat.add_mul, Nat.one_mul] at order
      omega
  exact ⟨Fin.ext hs, Fin.ext (by rw [hs] at same; omega)⟩

theorem sweep_update (access : Fin n → Fin n → Bool) (via source target : Fin n) :
    (fun a b => if a = source ∧ b = target then
      pivot (sweep access via (source.val * n + target.val)) via source target
      else sweep access via (source.val * n + target.val) a b) =
        sweep access via (source.val * n + target.val + 1) := by
  funext a b
  rw [sweep_cell]
  by_cases same : a = source ∧ b = target
  · rcases same with ⟨rfl, rfl⟩
    simp [sweep]
  · have different : a.val * n + b.val ≠ source.val * n + target.val :=
      fun h => same (index_injective _ _ _ _ h)
    simp only [same, ite_false, sweep]
    have threshold : a.val * n + b.val < source.val * n + target.val + 1 ↔
        a.val * n + b.val < source.val * n + target.val := by omega
    simp only [threshold]

theorem sweep_zero (access : Fin n → Fin n → Bool) (via : Fin n) :
    sweep access via 0 = access := by
  funext a b
  simp [sweep]

theorem sweep_complete (access : Fin n → Fin n → Bool) (via : Fin n) :
    sweep access via (n * n) = pivot access via := by
  funext a b
  have row := Nat.mul_le_mul_right n (show a.val + 1 ≤ n by have := a.isLt; omega)
  have bound : a.val * n + b.val < n * n := by
    have := b.isLt
    simp only [Nat.add_mul, Nat.one_mul] at row
    omega
  simp [sweep, bound]

def stage (edges : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → Bool
  | 0 => fun source target => decide (source = target) || edges source target
  | k + 1 => if h : k < n then pivot (stage edges k) ⟨k, h⟩ else stage edges k

theorem stage_refl (edges : Fin n → Fin n → Bool) (k : ℕ) (world : Fin n) :
    stage edges k world world = true := by
  induction k with
  | zero => simp [stage]
  | succ k ih =>
    unfold stage
    split
    · exact pivot_extends _ _ _ _ ih
    · exact ih

theorem stage_edges (edges : Fin n → Fin n → Bool) (k : ℕ) (source target : Fin n)
    (edge : edges source target = true) : stage edges k source target = true := by
  induction k with
  | zero => simp [stage, edge]
  | succ k ih =>
    unfold stage
    split
    · exact pivot_extends _ _ _ _ ih
    · exact ih

theorem stage_closed (edges : Fin n → Fin n → Bool) (k : ℕ) (via : Fin n)
    (processed : via.val < k) : ClosedAt (stage edges k) via := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold stage
    split
    · rename_i within
      by_cases same : via.val = k
      · have equal : via = ⟨k, within⟩ := Fin.ext same
        subst via
        exact pivot_closed _ _
      · exact pivot_preserves _ _ _ (ih (by omega))
    · exact ih (by have := via.isLt; omega)

theorem stage_sound (edges : Fin n → Fin n → Bool) (k : ℕ) (source target : Fin n) :
    stage edges k source target = true →
      Relation.ReflTransGen (fun a b => edges a b = true) source target := by
  induction k generalizing source target with
  | zero =>
    simp only [stage, Bool.or_eq_true, decide_eq_true_eq]
    rintro (rfl | edge)
    · exact .refl
    · exact .single edge
  | succ k ih =>
    unfold stage
    split
    · simp only [pivot, Bool.or_eq_true, Bool.and_eq_true]
      rintro (edge | ⟨first, second⟩)
      · exact ih _ _ edge
      · exact (ih _ _ first).trans (ih _ _ second)
    · exact ih _ _

theorem stage_exact (edges : Fin n → Fin n → Bool) (source target : Fin n) :
    stage edges n source target = true ↔
      Relation.ReflTransGen (fun a b => edges a b = true) source target := by
  constructor
  · exact stage_sound _ _ _ _
  · intro path
    induction path with
    | refl => exact stage_refl _ _ _
    | @tail middle target path edge ih =>
      exact stage_closed edges n middle middle.isLt source target ih
        (stage_edges edges n middle target edge)

def edges (rows : Fin n → Row n) (source target : Fin n) : Bool :=
  decide (some target ∈ (rows source).slots)

def frame (rows : Fin n → Row n) : Frame n where
  access := stage (edges rows) n
  refl := stage_refl _ _
  trans := fun {source via target} => stage_closed _ n via via.isLt source target

theorem access_iff_reach (rows : Fin n → Row n) (source target : Fin n) :
    (frame rows).access source target = true ↔ (rowSystem rows).Reach source target := by
  rw [frame, stage_exact]
  unfold Spine.LTS.Reach
  have same : (fun a b => edges rows a b = true) = (rowSystem rows).Move := by
    funext a b
    simp [edges, rowSystem, Spine.LTS.Move]
  rw [same]

def presentation (rows : Fin n → Row n) : Presentation (frame rows) where
  rows := rows
  access_iff_reach := access_iff_reach rows

end MinervaOrder.Intuitionistic.Finite.Reachability

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.pivot_extends' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.pivot_extends

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.pivot_row' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.pivot_row

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.pivot_column' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.pivot_column

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.pivot_closed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.pivot_closed

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.pivot_preserves' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.pivot_preserves

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.sweep_pivot_row' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.sweep_pivot_row

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.sweep_pivot_column' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.sweep_pivot_column

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.sweep_cell' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.sweep_cell

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.index_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.index_injective

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.sweep_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.sweep_update

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.sweep_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.sweep_zero

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.sweep_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.sweep_complete

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.stage_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.stage_refl

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.stage_edges' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.stage_edges

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.stage_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.stage_closed

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.stage_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.stage_sound

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.stage_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.stage_exact

/-- info: 'MinervaOrder.Intuitionistic.Finite.Reachability.access_iff_reach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Reachability.access_iff_reach

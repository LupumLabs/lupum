import Mathlib.Algebra.Order.Group.Int

/-!
# Joint credit evidence for an ordered helper

Each prefix pairs its running peak with its final load. Coverage preserves
joint threshold answers and composes under sequential concatenation.
-/

namespace Minerva.Experiments.RunKoszul.HelperCreditFront

abbrev Charge := Int × Int

def atMost (x y : Charge) : Prop := x.1 ≤ y.1 ∧ x.2 ≤ y.2

instance (x y : Charge) : Decidable (atMost x y) := by
  unfold atMost
  infer_instance

def plus (x y : Charge) : Charge := (x.1 + y.1, x.2 + y.2)

def peakJoin (x y : Charge) : Charge := (max x.1 y.1, max x.2 y.2)

structure Point where
  peak : Charge
  load : Charge
  deriving DecidableEq

namespace Point

def origin : Point := ⟨(0, 0), (0, 0)⟩

def advance (point : Point) (charge : Charge) : Point :=
  let load := plus point.load charge
  ⟨peakJoin point.peak load, load⟩

def shift (base relative : Point) : Point :=
  ⟨peakJoin base.peak (plus base.load relative.peak), plus base.load relative.load⟩

def Below (x y : Point) : Prop := atMost x.peak y.peak ∧ atMost x.load y.load

instance (x y : Point) : Decidable (x.Below y) := by
  unfold Below
  infer_instance

theorem Below.trans {x y z : Point} (xy : x.Below y) (yz : y.Below z) : x.Below z :=
  ⟨⟨xy.1.1.trans yz.1.1, xy.1.2.trans yz.1.2⟩, ⟨xy.2.1.trans yz.2.1, xy.2.2.trans yz.2.2⟩⟩

theorem Below.shift (base : Point) {x y : Point} (below : x.Below y) :
    (base.shift x).Below (base.shift y) := by
  rcases below with ⟨⟨px, py⟩, ⟨lx, ly⟩⟩
  exact ⟨⟨max_le_max le_rfl (Int.add_le_add_left px _), max_le_max le_rfl (Int.add_le_add_left py _)⟩,
    ⟨Int.add_le_add_left lx _, Int.add_le_add_left ly _⟩⟩

private theorem shift_peak (floor offset peak load charge : Int) :
    max floor (offset + max peak (load + charge)) =
      max (max floor (offset + peak)) ((offset + load) + charge) := by
  rw [add_max, max_assoc, Int.add_assoc offset load charge]

private theorem shift_advance (base point : Point) (charge : Charge) :
    base.shift (point.advance charge) = (base.shift point).advance charge := by
  exact congrArg₂ Point.mk (Prod.ext (shift_peak _ _ _ _ _) (shift_peak _ _ _ _ _))
    (Prod.ext (Int.add_assoc _ _ _).symm (Int.add_assoc _ _ _).symm)

private theorem shift_origin (base : Point) (valid : atMost base.load base.peak) :
    base.shift origin = base := by
  rcases base with ⟨⟨px, py⟩, ⟨lx, ly⟩⟩
  change lx ≤ px ∧ ly ≤ py at valid
  simp [shift, origin, peakJoin, plus, max_eq_left valid.1, max_eq_left valid.2]

private theorem foldl_shift (base point : Point) (helper : List Charge) :
    helper.foldl advance (base.shift point) = base.shift (helper.foldl advance point) := by
  induction helper generalizing point with
  | nil => rfl
  | cons charge tail ih => simpa only [List.foldl_cons, ← shift_advance] using ih (point.advance charge)

def traceFrom (point : Point) : List Charge → List Point
  | [] => [point]
  | charge :: tail => point :: traceFrom (point.advance charge) tail

private theorem mem_traceFrom_start (point : Point) (helper : List Charge) :
    point ∈ point.traceFrom helper := by
  cases helper <;> simp [traceFrom]

private theorem foldl_mem_traceFrom (point : Point) (helper : List Charge) :
    helper.foldl advance point ∈ point.traceFrom helper := by
  induction helper generalizing point with
  | nil => simp [traceFrom]
  | cons charge tail ih => exact List.mem_cons_of_mem _ (ih (point.advance charge))

private theorem mem_traceFrom_append (initial point : Point) (left right : List Charge) :
    point ∈ initial.traceFrom (left ++ right) ↔
      point ∈ initial.traceFrom left ∨ point ∈ (left.foldl advance initial).traceFrom right := by
  induction left generalizing initial with
  | nil =>
    change point ∈ initial.traceFrom right ↔ point ∈ [initial] ∨ point ∈ initial.traceFrom right
    refine ⟨Or.inr, ?_⟩
    rintro (first | later)
    · obtain rfl := List.mem_singleton.mp first
      exact mem_traceFrom_start point right
    · exact later
  | cons charge tail ih =>
    simp only [List.cons_append, traceFrom, List.mem_cons, List.foldl_cons, ih, or_assoc]

private theorem traceFrom_shift (base point : Point) (helper : List Charge) :
    (base.shift point).traceFrom helper = (point.traceFrom helper).map base.shift := by
  induction helper generalizing point with
  | nil => rfl
  | cons charge tail ih => simp only [traceFrom, List.map_cons, ← shift_advance, ih]

private theorem traceFrom_prefix (point : Point) (helper : List Charge) {index : Nat}
    (inside : index ≤ helper.length) :
    (point.traceFrom helper)[index]? = some ((helper.take index).foldl advance point) := by
  induction helper generalizing point index with
  | nil =>
    have : index = 0 := Nat.eq_zero_of_le_zero inside
    subst index
    rfl
  | cons charge tail ih =>
    cases index with
    | zero => rfl
    | succ index =>
      have bound : index ≤ tail.length := Nat.le_of_succ_le_succ inside
      simpa only [traceFrom, List.getElem?_cons_succ, List.take_succ_cons, List.foldl_cons] using
        ih (point.advance charge) bound

theorem load_le_peak (initial : Point) (helper : List Charge) (valid : atMost initial.load initial.peak)
    {point : Point} (present : point ∈ initial.traceFrom helper) : atMost point.load point.peak := by
  induction helper generalizing initial with
  | nil =>
    obtain rfl : point = initial := List.mem_singleton.mp present
    exact valid
  | cons charge tail ih =>
    rcases List.mem_cons.mp present with same | later
    · subst point
      exact valid
    · exact ih (initial.advance charge) ⟨le_max_right _ _, le_max_right _ _⟩ later

end Point

def profile (helper : List Charge) : List Point := Point.origin.traceFrom helper

def finish (helper : List Charge) : Point := helper.foldl Point.advance Point.origin

@[simp] theorem profile_length (helper : List Charge) : (profile helper).length = helper.length + 1 := by
  change (Point.origin.traceFrom helper).length = _
  generalize Point.origin = point
  induction helper generalizing point with
  | nil => rfl
  | cons head tail ih => simp only [Point.traceFrom, List.length_cons, ih]

theorem profile_prefix (helper : List Charge) {index : Nat} (inside : index ≤ helper.length) :
    (profile helper)[index]? = some (finish (helper.take index)) :=
  Point.traceFrom_prefix Point.origin helper inside

private theorem finish_shift_origin (helper : List Charge) :
    (finish helper).shift Point.origin = finish helper :=
  Point.shift_origin _ (Point.load_le_peak Point.origin helper (by decide) (Point.foldl_mem_traceFrom _ _))

theorem finish_append (left right : List Charge) :
    finish (left ++ right) = (finish left).shift (finish right) := by
  change (left ++ right).foldl Point.advance Point.origin = _
  rw [List.foldl_append]
  have shifted := Point.foldl_shift (finish left) Point.origin right
  rw [finish_shift_origin] at shifted
  exact shifted

def Hits (points : List Point) (activationLimit loadLimit : Charge) : Prop :=
  ∃ point ∈ points, point.Below ⟨activationLimit, loadLimit⟩

def Witness (helper : List Charge) (activationLimit loadLimit : Charge) : Prop :=
  Hits (profile helper) activationLimit loadLimit

def checkWitness (helper : List Charge) (activationLimit loadLimit : Charge) : Bool :=
  (profile helper).any fun point => decide (point.Below ⟨activationLimit, loadLimit⟩)

theorem checkWitness_iff (helper : List Charge) (activationLimit loadLimit : Charge) :
    checkWitness helper activationLimit loadLimit = true ↔ Witness helper activationLimit loadLimit := by
  simp [checkWitness, Witness, Hits]

def checkIndex (helper : List Charge) (index : Nat) (activationLimit loadLimit : Charge) : Bool :=
  (profile helper)[index]?.any fun point => decide (point.Below ⟨activationLimit, loadLimit⟩)

theorem checkIndex_iff (helper : List Charge) (index : Nat) (activationLimit loadLimit : Charge) :
    checkIndex helper index activationLimit loadLimit = true ↔
      ∃ point, (profile helper)[index]? = some point ∧ point.Below ⟨activationLimit, loadLimit⟩ := by
  simp [checkIndex, Option.any_eq_true]

theorem index_witness_iff (helper : List Charge) (activationLimit loadLimit : Charge) :
    (∃ index, checkIndex helper index activationLimit loadLimit = true) ↔ Witness helper activationLimit loadLimit := by
  constructor
  · rintro ⟨index, checked⟩
    obtain ⟨point, same, below⟩ := (checkIndex_iff helper index activationLimit loadLimit).mp checked
    exact ⟨point, List.mem_iff_getElem?.mpr ⟨index, same⟩, below⟩
  · rintro ⟨point, present, below⟩
    obtain ⟨index, same⟩ := List.mem_iff_getElem?.mp present
    exact ⟨index, (checkIndex_iff helper index activationLimit loadLimit).mpr ⟨point, same, below⟩⟩

theorem mem_profile_append (left right : List Charge) (point : Point) :
    point ∈ profile (left ++ right) ↔
      point ∈ profile left ∨ ∃ relative ∈ profile right, (finish left).shift relative = point := by
  have shifted := Point.traceFrom_shift (finish left) Point.origin right
  rw [finish_shift_origin] at shifted
  change point ∈ Point.origin.traceFrom (left ++ right) ↔ _
  rw [Point.mem_traceFrom_append]
  change point ∈ profile left ∨ point ∈ (finish left).traceFrom right ↔ _
  rw [shifted, List.mem_map]
  rfl

/-- A summary keeps witnessed points and covers every source point from below. -/
structure Coverage (source kept : List Point) : Prop where
  retained : ∀ point ∈ kept, point ∈ source
  covers : ∀ point ∈ source, ∃ other ∈ kept, other.Below point

def checkCoverage (source kept : List Point) : Bool :=
  (kept.all fun point => decide (point ∈ source)) &&
    (source.all fun point => kept.any fun other => decide (other.Below point))

theorem checkCoverage_iff (source kept : List Point) :
    checkCoverage source kept = true ↔ Coverage source kept := by
  simp only [checkCoverage, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨retained, covers⟩ => ⟨retained, covers⟩, fun coverage => ⟨coverage.retained, coverage.covers⟩⟩

theorem Coverage.hits_iff {source kept : List Point} (coverage : Coverage source kept)
    (activationLimit loadLimit : Charge) :
    Hits source activationLimit loadLimit ↔ Hits kept activationLimit loadLimit := by
  constructor
  · rintro ⟨point, present, below⟩
    obtain ⟨other, retained, dominates⟩ := coverage.covers point present
    exact ⟨other, retained, dominates.trans below⟩
  · rintro ⟨point, present, below⟩
    exact ⟨point, coverage.retained point present, below⟩

theorem Coverage.concat {left right : List Charge} {lhs rhs : List Point}
    (first : Coverage (profile left) lhs) (second : Coverage (profile right) rhs) :
    Coverage (profile (left ++ right)) (lhs ++ rhs.map (finish left).shift) where
  retained point present := by
    apply (mem_profile_append left right point).mpr
    rcases List.mem_append.mp present with h | h
    · exact .inl (first.retained _ h)
    · obtain ⟨relative, retained, rfl⟩ := List.mem_map.mp h
      exact .inr ⟨relative, second.retained _ retained, rfl⟩
  covers point present := by
    rcases (mem_profile_append left right point).mp present with h | ⟨relative, h, rfl⟩
    · obtain ⟨other, retained, below⟩ := first.covers _ h
      exact ⟨other, List.mem_append_left _ retained, below⟩
    · obtain ⟨other, retained, below⟩ := second.covers _ h
      exact ⟨(finish left).shift other, List.mem_append_right _ (List.mem_map_of_mem retained),
        below.shift (finish left)⟩

/-- info: 'Minerva.Experiments.RunKoszul.HelperCreditFront.profile_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms profile_prefix

/-- info: 'Minerva.Experiments.RunKoszul.HelperCreditFront.finish_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms finish_append

/-- info: 'Minerva.Experiments.RunKoszul.HelperCreditFront.checkWitness_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkWitness_iff

/-- info: 'Minerva.Experiments.RunKoszul.HelperCreditFront.checkIndex_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkIndex_iff

/-- info: 'Minerva.Experiments.RunKoszul.HelperCreditFront.index_witness_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms index_witness_iff

/-- info: 'Minerva.Experiments.RunKoszul.HelperCreditFront.mem_profile_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mem_profile_append

/-- info: 'Minerva.Experiments.RunKoszul.HelperCreditFront.checkCoverage_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkCoverage_iff

/-- info: 'Minerva.Experiments.RunKoszul.HelperCreditFront.Coverage.hits_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Coverage.hits_iff

/-- info: 'Minerva.Experiments.RunKoszul.HelperCreditFront.Coverage.concat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Coverage.concat

end Minerva.Experiments.RunKoszul.HelperCreditFront

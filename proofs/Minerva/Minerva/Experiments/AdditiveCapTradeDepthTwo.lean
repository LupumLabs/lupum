import Minerva.Experiments.AdditiveCapCertificates
import Mathlib.Tactic.FinCases

/-!
# The depth-two trade

The complete height table, the integer separator, the counted trade, and the
cap for the reduced assignment are pinned separately. The assignment consists
of the trade's eighteen refused cells. Its reduction omits one of those cells
while keeping the same admission table.
-/

namespace Minerva.Experiments.AdditiveCapCertificates.DepthTwo

abbrev Point := Cell 16 17 16

private def heights : Vector (Vector Nat 17) 16 :=
  #v[#v[16, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 6],
     #v[16, 15, 14, 14, 13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 5, 1],
     #v[16, 15, 14, 14, 13, 12, 12, 12, 10, 10, 10, 10, 10, 10, 5, 2, 1],
     #v[16, 15, 14, 14, 13, 12, 12, 11, 10, 10, 10, 8, 8, 6, 3, 2, 1],
     #v[16, 15, 14, 14, 13, 12, 12, 11, 10, 10, 9, 8, 7, 4, 3, 1, 1],
     #v[16, 15, 14, 14, 13, 12, 12, 11, 10, 9, 8, 8, 6, 3, 3, 1, 1],
     #v[16, 15, 14, 14, 13, 12, 11, 10, 10, 9, 8, 8, 5, 3, 2, 1, 1],
     #v[15, 14, 14, 14, 13, 12, 11, 10, 10, 9, 8, 8, 4, 3, 2, 1, 0],
     #v[15, 14, 14, 13, 12, 12, 11, 10, 10, 9, 8, 8, 3, 3, 2, 1, 0],
     #v[15, 14, 14, 13, 12, 12, 11, 10, 10, 9, 8, 6, 3, 3, 2, 1, 0],
     #v[15, 14, 14, 13, 12, 12, 11, 10, 7, 3, 3, 3, 2, 2, 2, 1, 0],
     #v[15, 14, 14, 13, 12, 12, 11, 10, 5, 3, 3, 3, 2, 2, 2, 1, 0],
     #v[15, 14, 14, 13, 12, 7, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0],
     #v[15, 14, 14, 12, 12, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0],
     #v[14, 14, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
     #v[14, 14, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]]

/-- The heights fix all 4,352 labels independently of both profiles. -/
def table : Table 16 17 16 := fun p => decide (p.2.2.val < (heights.get p.1).get p.2.1)

def separator : Cap 16 17 16 :=
  ⟨(#v[-35184372080641, -137438822402, -536862721, -2096642, 32, 512, 8192, 131072,
       2097184, 2097666, 536871424, 536879105, 137438953504, 137439084546,
       35184372097025, 35184372219904]).get,
   (#v[-598134325387265, -562949953298432, -35184372088834, -2336462340066,
       -2199023386592, -137438953476, -9126813185, -8589942272, -536870914,
       -35652066, -33554912, -2097156, 0, 2097152, 536870912, 137438953472,
       35184372088832]).get,
   (#v[-35184372219904, -137438953504, -536871424, -2097184, -131070, -8191, -510,
       -28, 33554400, 35651554, 8589934080, 9126804993, 2199023255520,
       2336462208994, 562949953290240, 598134325379073]).get,
   0⟩

def primitive : Trade 16 17 16 where
  admitted :=
    [⟨(0, 16, 5), 2⟩, ⟨(1, 15, 4), 1⟩, ⟨(2, 7, 11), 2⟩, ⟨(3, 10, 9), 1⟩,
     ⟨(4, 13, 3), 1⟩, ⟨(5, 14, 2), 2⟩, ⟨(6, 0, 15), 2⟩, ⟨(6, 1, 14), 2⟩,
     ⟨(7, 3, 13), 1⟩, ⟨(7, 4, 12), 1⟩, ⟨(8, 11, 7), 1⟩, ⟨(9, 9, 8), 1⟩,
     ⟨(10, 8, 6), 2⟩, ⟨(11, 6, 10), 2⟩, ⟨(12, 12, 1), 1⟩, ⟨(13, 5, 4), 1⟩,
     ⟨(14, 2, 5), 2⟩, ⟨(15, 12, 0), 2⟩]
  refused :=
    [⟨(0, 1, 15), 2⟩, ⟨(1, 4, 13), 1⟩, ⟨(2, 14, 5), 2⟩, ⟨(3, 13, 6), 1⟩,
     ⟨(4, 15, 1), 1⟩, ⟨(5, 9, 9), 1⟩, ⟨(5, 10, 8), 1⟩, ⟨(6, 6, 11), 2⟩,
     ⟨(6, 7, 10), 2⟩, ⟨(7, 16, 0), 2⟩, ⟨(8, 12, 3), 1⟩, ⟨(9, 11, 6), 1⟩,
     ⟨(10, 12, 2), 2⟩, ⟨(11, 8, 5), 2⟩, ⟨(12, 5, 7), 1⟩, ⟨(13, 3, 12), 1⟩,
     ⟨(14, 0, 14), 2⟩, ⟨(15, 2, 4), 2⟩]

def reducedCap : Cap 16 17 16 :=
  ⟨(#v[0, 1145, 1435, 1505, 1530, 1540, 1546, 1558, 1567, 1571, 1649, 1653,
       1948, 1975, 3096, 3096]).get,
   (#v[0, 1548, 2668, 3086, 3501, 3814, 3932, 4041, 4113, 4156, 4189, 4193,
       4224, 4259, 4331, 4644, 5764]).get,
   (#v[0, 1148, 1449, 1531, 1531, 1556, 1558, 1560, 1593, 1626, 1735, 1844,
       2261, 2676, 4226, 5774]).get,
   7320⟩

private def slice (x : Fin 16) : List Point :=
  (List.finRange 17).flatMap fun y =>
    (List.finRange 16).map fun z => (x, y, z)

private theorem mem_slice (p : Point) : p ∈ slice p.1 := by
  rcases p with ⟨x, y, z⟩
  exact List.mem_flatMap.mpr ⟨y, List.mem_finRange y, List.mem_map.mpr ⟨z, List.mem_finRange z, rfl⟩⟩

theorem primitive_valid : primitive.Valid table := (primitive.check_iff table).mp (by decide)

theorem primitive_metrics :
    Trade.total primitive.admitted = 27 ∧ Trade.total primitive.refused = 27 ∧
    primitive.admitted.length = 18 ∧ primitive.refused.length = 18 ∧
    ((primitive.admitted ++ primitive.refused).map TradeEntry.count).foldl max 0 = 2 ∧
    ((primitive.admitted ++ primitive.refused).map TradeEntry.count).foldl Nat.gcd 0 = 1 := by
  decide

private abbrev PointCheck (p : Point) : Prop :=
  (table p = true →
    separator.load p ≤ separator.threshold ∧
      (separator.load p = separator.threshold → p ∈ primitive.admitted.map TradeEntry.cell) ∧
      reducedCap.load p ≤ reducedCap.threshold) ∧
  (table p = false →
    separator.threshold ≤ separator.load p ∧
      (separator.load p = separator.threshold → p ∈ primitive.refused.map TradeEntry.cell))

private def checkPoint (p : Point) : Bool :=
  let load := separator.load p
  let untied := load != separator.threshold
  if table p then
    decide (load ≤ separator.threshold) &&
      ((untied || (primitive.admitted.map TradeEntry.cell).contains p) &&
        decide (reducedCap.load p ≤ reducedCap.threshold))
  else
    decide (separator.threshold ≤ load) &&
      (untied || (primitive.refused.map TradeEntry.cell).contains p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem slice_check (x : Fin 16) :
    (slice x).all checkPoint = true := by
  fin_cases x <;> decide +kernel

private theorem point_checked (p : Point) : PointCheck p := by
  have tested := List.all_eq_true.mp (slice_check p.1) p (mem_slice p)
  constructor
  · intro ha
    have h := tested
    simp only [checkPoint, ha, if_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, fun tie => by simpa [tie, List.contains_iff_mem] using h.2.1, h.2.2⟩
  · intro hr
    have h := tested
    simp only [checkPoint, hr, Bool.false_eq_true, if_false, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact ⟨h.1, fun tie => by simpa [tie, List.contains_iff_mem] using h.2⟩

/-- The separator has the weak signs on every admitted and refused cell. -/
theorem separator_signs (p : Point) :
    (table p = true → separator.load p ≤ separator.threshold) ∧
      (table p = false → separator.threshold ≤ separator.load p) :=
  ⟨fun h => ((point_checked p).1 h).1, fun h => ((point_checked p).2 h).1⟩

private theorem listed_ties :
    (primitive.admitted ++ primitive.refused).all
      (fun e => decide (separator.load e.cell = separator.threshold)) = true := by
  decide +kernel

/-- The trade lists every tied admission and every tied refusal. -/
theorem equality_face (p : Point) :
    (p ∈ primitive.admitted.map TradeEntry.cell ↔
      table p = true ∧ separator.load p = separator.threshold) ∧
    (p ∈ primitive.refused.map TradeEntry.cell ↔
      table p = false ∧ separator.load p = separator.threshold) := by
  have ties := fun e he => of_decide_eq_true (List.all_eq_true.mp listed_ties e he)
  constructor
  · constructor
    · intro m
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp m
      exact ⟨(primitive_valid.admitted.2.2 e he).2, ties e (List.mem_append_left _ he)⟩
    · rintro ⟨h, tie⟩
      exact ((point_checked p).1 h).2.1 tie
  · constructor
    · intro m
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp m
      exact ⟨primitive_valid.refusedLabel e he, ties e (List.mem_append_right _ he)⟩
    · rintro ⟨h, tie⟩
      exact ((point_checked p).2 h).2 tie

/-- Every trade on the whole table uses only the listed cells on its respective side. -/
theorem trade_uses_equality_face {t : Trade 16 17 16} (valid : t.Valid table) :
    (∀ e ∈ t.admitted, e.cell ∈ primitive.admitted.map TradeEntry.cell) ∧
      ∀ e ∈ t.refused, e.cell ∈ primitive.refused.map TradeEntry.cell := by
  have ties := valid.on_weak_face (cap := separator) (assigned := fun p => table p = false)
    (fun p => (separator_signs p).1) (fun p => (separator_signs p).2) valid.refusedLabel
  exact ⟨fun e he => (equality_face e.cell).1.mpr ⟨(valid.admitted.2.2 e he).2, ties.1 e he⟩,
    fun e he => (equality_face e.cell).2.mpr ⟨valid.refusedLabel e he, ties.2 e he⟩⟩

def face : List Point :=
  primitive.admitted.map TradeEntry.cell ++ primitive.refused.map TradeEntry.cell

inductive Row where
  | x : Fin 16 → Row
  | y : Fin 17 → Row
  | z : Fin 16 → Row

private def Row.contains (r : Row) (p : Point) : Bool :=
  match r with
  | .x i => p.1 == i
  | .y i => p.2.1 == i
  | .z i => p.2.2 == i

def rowCells (r : Row) : List Point := face.filter r.contains

def anchor : Point := (1, 15, 4)

/-- Beginning with the anchor, each row has exactly one cell still to be determined. -/
private def pivots : List (Row × Point) :=
  [(.x 1, (1, 4, 13)), (.y 4, (7, 4, 12)), (.y 15, (4, 15, 1)),
   (.x 4, (4, 13, 3)), (.y 13, (3, 13, 6)), (.x 3, (3, 10, 9)),
   (.y 10, (5, 10, 8)), (.z 1, (12, 12, 1)), (.x 12, (12, 5, 7)),
   (.y 5, (13, 5, 4)), (.x 13, (13, 3, 12)), (.y 3, (7, 3, 13)),
   (.x 7, (7, 16, 0)), (.y 16, (0, 16, 5)), (.x 0, (0, 1, 15)),
   (.y 1, (6, 1, 14)), (.z 0, (15, 12, 0)), (.x 15, (15, 2, 4)),
   (.y 2, (14, 2, 5)), (.x 14, (14, 0, 14)), (.y 0, (6, 0, 15)),
   (.z 3, (8, 12, 3)), (.x 8, (8, 11, 7)), (.y 11, (9, 11, 6)),
   (.x 9, (9, 9, 8)), (.y 9, (5, 9, 9)), (.x 5, (5, 14, 2)),
   (.y 12, (10, 12, 2)), (.x 10, (10, 8, 6)), (.y 8, (11, 8, 5)),
   (.x 11, (11, 6, 10)), (.y 6, (6, 6, 11)), (.x 6, (6, 7, 10)),
   (.y 7, (2, 7, 11)), (.x 2, (2, 14, 5))]

private def checkPivots (known : List Point) : List (Row × Point) → Bool
  | [] => face.all known.contains
  | (r, p) :: rest =>
    ((rowCells r).contains p && ((rowCells r).erase p).all known.contains) &&
      (!known.contains p && checkPivots (p :: known) rest)

set_option maxRecDepth 4096 in
private theorem pivot_check : checkPivots [anchor] pivots = true := by decide +kernel

private theorem checkPivots_sound {R : Type*} [AddCommMonoid R] (w : Point → R)
    (balanced : ∀ r, ((rowCells r).map w).sum = 0) (known : List Point)
    (zeros : ∀ p ∈ known, w p = 0) (steps : List (Row × Point))
    (checked : checkPivots known steps = true) : ∀ p ∈ face, w p = 0 := by
  induction steps generalizing known with
  | nil =>
    intro p hp
    exact zeros p (List.contains_iff_mem.mp (List.all_eq_true.mp checked p hp))
  | cons step rest ih =>
    rcases step with ⟨r, p⟩
    simp only [checkPivots, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at checked
    have hperm := (List.perm_cons_erase checked.1.1).map w
    have hrest : (((rowCells r).erase p).map w).sum = 0 := by
      rw [List.map_congr_left (fun q hq => zeros q (checked.1.2 q hq))]
      exact List.sum_map_zero
    have hp : w p = 0 := by
      simpa [hrest, balanced r] using hperm.sum_eq.symm
    apply ih (p :: known) _ checked.2.2
    intro q hq
    rcases List.mem_cons.mp hq with rfl | old
    · exact hp
    · exact zeros q old

/-- The signed equality-face equations determine all weights from the anchor weight. -/
theorem equality_face_kernel_zero {R : Type*} [AddCommMonoid R] (w : Point → R)
    (balanced : ∀ r, ((rowCells r).map w).sum = 0) (anchor_zero : w anchor = 0) :
    ∀ p ∈ face, w p = 0 :=
  checkPivots_sound w balanced [anchor] (by simpa) pivots pivot_check

set_option maxRecDepth 4096 in
private theorem wrong_pivot_rejected :
    checkPivots [anchor] ((.x 0, (1, 4, 13)) :: pivots.tail) = false := by
  decide

private def countAt (side : List (TradeEntry 16 17 16)) (p : Point) : Int :=
  (side.map fun e => if e.cell = p then (e.count : Int) else 0).sum

private def weight (t : Trade 16 17 16) (p : Point) : Int :=
  countAt t.admitted p - countAt t.refused p

private theorem sum_at_cell (cells : List Point) (distinct : cells.Nodup) (p : Point)
    (count : Int) :
    (cells.map fun q => if p = q then count else 0).sum = if p ∈ cells then count else 0 := by
  induction cells with
  | nil => simp
  | cons q rest ih =>
    obtain ⟨fresh, restDistinct⟩ := List.nodup_cons.mp distinct
    by_cases same : p = q
    · subst p
      simp [ih restDistinct, fresh]
    · simp [ih restDistinct, same]

private theorem sum_side (cells : List Point) (distinct : cells.Nodup)
    (side : List (TradeEntry 16 17 16)) :
    (cells.map (countAt side)).sum =
      (side.map fun e => if e.cell ∈ cells then (e.count : Int) else 0).sum := by
  induction side with
  | nil => exact List.sum_map_zero
  | cons e rest ih =>
    change (cells.map (fun p =>
      (if e.cell = p then (e.count : Int) else 0) + countAt rest p)).sum = _
    rw [List.sum_map_add, sum_at_cell cells distinct, ih]
    rfl

private theorem sum_nat_cast {α : Type*} (items : List α) (f : α → Nat) :
    (items.map fun e => (f e : Int)).sum = ((items.map f).sum : Int) := by
  induction items with
  | nil => rfl
  | cons e rest ih => simp [ih, Int.natCast_add]

private theorem count_row {levels : Nat} (coordinate : Point → Fin levels) (i : Fin levels)
    (cells : List Point) (distinct : cells.Nodup) (side : List (TradeEntry 16 17 16))
    (support : ∀ e ∈ side, e.cell ∈ cells) :
    ((cells.filter fun p => coordinate p == i).map (countAt side)).sum =
      (Trade.marginal coordinate side i : Int) := by
  rw [sum_side _ (distinct.filter _), Trade.marginal, ← sum_nat_cast]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  by_cases h : coordinate e.cell = i <;> simp [h, support e he]

private theorem sum_sub (cells : List Point) (f g : Point → Int) :
    (cells.map fun p => f p - g p).sum = (cells.map f).sum - (cells.map g).sum := by
  induction cells with
  | nil => simp
  | cons p rest ih => simp [ih, sub_add_sub_comm]

private theorem sum_scaled (cells : List Point) (k : Int) (f : Point → Int) :
    (cells.map fun p => k * f p).sum = k * (cells.map f).sum := by
  induction cells with
  | nil => simp
  | cons p rest ih => simp [ih, Int.mul_add]

private theorem face_distinct : face.Nodup := by decide +kernel

private theorem weight_balanced {t : Trade 16 17 16} (valid : t.Valid table) (r : Row) :
    ((rowCells r).map (weight t)).sum = 0 := by
  have h := trade_uses_equality_face valid
  have ha : ∀ e ∈ t.admitted, e.cell ∈ face := fun e he => List.mem_append_left _ (h.1 e he)
  have hr : ∀ e ∈ t.refused, e.cell ∈ face := fun e he => List.mem_append_right _ (h.2 e he)
  unfold weight
  rw [sum_sub]
  cases r with
  | x i =>
    have coordinate : (Row.x i).contains = fun p => p.1 == i := rfl
    simp only [rowCells, coordinate, count_row Prod.fst i _ face_distinct _ ha,
      count_row Prod.fst i _ face_distinct _ hr, valid.xMarginals, sub_self]
  | y i =>
    have coordinate : (Row.y i).contains = fun p => p.2.1 == i := rfl
    simp only [rowCells, coordinate, count_row (·.2.1) i _ face_distinct _ ha,
      count_row (·.2.1) i _ face_distinct _ hr, valid.yMarginals, sub_self]
  | z i =>
    have coordinate : (Row.z i).contains = fun p => p.2.2 == i := rfl
    simp only [rowCells, coordinate, count_row (·.2.2) i _ face_distinct _ ha,
      count_row (·.2.2) i _ face_distinct _ hr, valid.zMarginals, sub_self]

private theorem admitted_weight_sum {t : Trade 16 17 16} (valid : t.Valid table) :
    ((primitive.admitted.map TradeEntry.cell).map (weight t)).sum =
      (Trade.total t.admitted : Int) := by
  have distinct := primitive_valid.admitted.2.1
  unfold weight
  rw [sum_sub, sum_side _ distinct, sum_side _ distinct]
  have admits := (trade_uses_equality_face valid).1
  have refuses (e) (he : e ∈ t.refused) : e.cell ∉ primitive.admitted.map TradeEntry.cell := by
    intro hp
    have label := ((equality_face e.cell).1.mp hp).1
    simp [valid.refusedLabel e he] at label
  rw [List.map_congr_left (fun e he => if_pos (admits e he)),
      List.map_congr_left (fun e he => if_neg (refuses e he)), List.sum_map_zero,
      sub_zero, sum_nat_cast]
  rfl

private theorem trade_face_weights {t : Trade 16 17 16} (valid : t.Valid table) :
    ∀ p ∈ face, weight t p = weight t anchor * weight primitive p := by
  have anchor_value : weight primitive anchor = 1 := by decide +kernel
  let difference : Point → Int := fun p => weight t p - weight t anchor * weight primitive p
  have balanced (r : Row) : ((rowCells r).map difference).sum = 0 := by
    dsimp [difference]
    rw [sum_sub, sum_scaled, weight_balanced valid, weight_balanced primitive_valid]
    simp
  have at_anchor : difference anchor = 0 := by simp [difference, anchor_value]
  exact fun p hp => sub_eq_zero.mp (equality_face_kernel_zero difference balanced at_anchor p hp)

/-- Every valid compressed trade has length at least twenty-seven, and the written one attains it. -/
theorem minimum_trade_length :
    (∃ t : Trade 16 17 16, t.Valid table ∧ Trade.total t.admitted = 27) ∧
      ∀ t : Trade 16 17 16, t.Valid table → 27 ≤ Trade.total t.admitted := by
  refine ⟨⟨primitive, primitive_valid, primitive_metrics.1⟩, ?_⟩
  intro t valid
  have h := List.map_congr_left
    (fun p hp => trade_face_weights valid p (List.mem_append_left _ hp))
  have total := congrArg List.sum h
  rw [sum_scaled, admitted_weight_sum valid, admitted_weight_sum primitive_valid,
    primitive_metrics.1] at total
  obtain ⟨e, rest, he⟩ := List.exists_cons_of_ne_nil valid.admitted.1
  have positive := (valid.admitted.2.2 e (by simp [he])).1
  have totalPositive : 0 < Trade.total t.admitted := by
    rw [he]
    simp [Trade.total]
    omega
  omega

def essential : List Point := primitive.refused.map TradeEntry.cell

def omitted : Point := (15, 2, 4)

def reducedAssignment : List Point := essential.erase omitted

private theorem reduced_cap_gap :
    reducedAssignment.all (fun p => decide (reducedCap.threshold + 2 ≤ reducedCap.load p)) =
      true := by
  decide

/-- The given cap accepts the original admissions and rejects the seventeen retained refusals. -/
theorem reduced_cap_correct :
    reducedCap.ProfilesMonotone ∧
      (∀ p, table p = true → reducedCap.Accepts p) ∧
      ∀ p ∈ reducedAssignment, reducedCap.threshold + 2 ≤ reducedCap.load p :=
  ⟨reducedCap.checkMonotone_iff.mp (by decide),
    fun p h => ((point_checked p).1 h).2.2,
    fun p hp => of_decide_eq_true (List.all_eq_true.mp reduced_cap_gap p hp)⟩

/-- Restoring the deleted refusal restores the obstruction to any single cap. -/
theorem essential_cannot_all_be_rejected {cap : Cap 16 17 16}
    (h : ∀ p, table p = true → cap.Accepts p) : ¬ ∀ p ∈ essential, cap.Rejects p := by
  intro rejects
  exact primitive_valid.excludes_cap h fun e he => rejects e.cell (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem omitted_cell_control :
    essential.length = 18 ∧ reducedAssignment.length = 17 ∧
    omitted ∈ essential ∧ omitted ∉ reducedAssignment ∧
    table omitted = false ∧ reducedCap.load omitted = 7295 ∧
    reducedCap.load omitted ≤ reducedCap.threshold := by
  decide

/-- Moving one occurrence between two admitted cells keeps the total and breaks a marginal. -/
theorem changed_multiplicities_rejected :
    ({ primitive with admitted := ⟨(0, 16, 5), 1⟩ :: ⟨(1, 15, 4), 2⟩ ::
        primitive.admitted.drop 2 }).check table = false := by
  decide

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.DepthTwo.primitive_valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms primitive_valid

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.DepthTwo.equality_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_face

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.DepthTwo.equality_face_kernel_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_face_kernel_zero

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.DepthTwo.minimum_trade_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minimum_trade_length

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.DepthTwo.reduced_cap_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reduced_cap_correct

end Minerva.Experiments.AdditiveCapCertificates.DepthTwo

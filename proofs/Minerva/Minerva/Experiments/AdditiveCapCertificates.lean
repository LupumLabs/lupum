import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Order.Fin.Basic

/-!
# Exact additive cap certificates on three ordered axes

The grid and the profiles are indexed by the declared axis lengths. A table
assigns a label to every cell. An upper certificate supplies a list of caps
and is checked against every label. A local lower certificate supplies two
lists of distinct cells with positive multiplicities and equal axis marginals.
-/

namespace Minerva.Experiments.AdditiveCapCertificates

/-- A cell with three bounded, zero-based coordinates in their given order. -/
abbrev Cell (nx ny nz : Nat) := Fin nx × Fin ny × Fin nz

/-- The whole grid's admission labels, with true denoting admission. -/
abbrev Table (nx ny nz : Nat) := Cell nx ny nz → Bool

variable {nx ny nz levels : Nat}

/-- An integer profile for each axis and a common threshold. -/
structure Cap (nx ny nz : Nat) where
  x : Fin nx → Int
  y : Fin ny → Int
  z : Fin nz → Int
  threshold : Int

namespace Cap

/-- The exact additive load at a cell. -/
def load (cap : Cap nx ny nz) (p : Cell nx ny nz) : Int :=
  cap.x p.1 + cap.y p.2.1 + cap.z p.2.2

def Accepts (cap : Cap nx ny nz) (p : Cell nx ny nz) : Prop :=
  cap.load p ≤ cap.threshold

def Rejects (cap : Cap nx ny nz) (p : Cell nx ny nz) : Prop :=
  cap.threshold < cap.load p

def ProfilesMonotone (cap : Cap nx ny nz) : Prop :=
  Monotone cap.x ∧ Monotone cap.y ∧ Monotone cap.z

private def checkProfile : {n : Nat} → (Fin n → Int) → Bool
  | 0, _ => true
  | n + 1, profile => (List.finRange n).all fun i => decide (profile i.castSucc ≤ profile i.succ)

@[simp] private theorem checkProfile_iff (profile : Fin levels → Int) :
    checkProfile profile = true ↔ Monotone profile := by
  cases levels with
  | zero =>
    simp only [checkProfile, true_iff]
    intro i
    exact Fin.elim0 i
  | succ n =>
    simp [checkProfile, Fin.monotone_iff_le_succ, List.mem_finRange]

/-- Check the adjacent profile values on each axis. -/
def checkMonotone (cap : Cap nx ny nz) : Bool :=
  checkProfile cap.x && checkProfile cap.y && checkProfile cap.z

@[simp] theorem checkMonotone_iff (cap : Cap nx ny nz) :
    cap.checkMonotone = true ↔ cap.ProfilesMonotone := by
  simp [checkMonotone, ProfilesMonotone, and_assoc]

theorem load_monotone {cap : Cap nx ny nz} (profiles : cap.ProfilesMonotone) :
    Monotone cap.load := by
  intro p q h
  exact add_le_add (add_le_add (profiles.1 h.1) (profiles.2.1 h.2.1)) (profiles.2.2 h.2.2)

end Cap

/-- Every cap is monotone and a cell is admitted exactly when every cap accepts it. -/
def Realizes (table : Table nx ny nz) (caps : List (Cap nx ny nz)) : Prop :=
  (∀ cap ∈ caps, cap.ProfilesMonotone) ∧
    ∀ p, table p = true ↔ ∀ cap ∈ caps, cap.Accepts p

private def allCells (test : Cell nx ny nz → Bool) : Bool :=
  (List.finRange nx).all fun x =>
    (List.finRange ny).all fun y =>
      (List.finRange nz).all fun z => test (x, y, z)

@[simp] private theorem allCells_iff (test : Cell nx ny nz → Bool) :
    allCells test = true ↔ ∀ p, test p = true := by
  simp [allCells, List.mem_finRange, Prod.forall]

/-- Compare the supplied table with the conjunction of cap admission tests at every cell. -/
def checkCover (table : Table nx ny nz) (caps : List (Cap nx ny nz)) : Bool :=
  caps.all Cap.checkMonotone &&
    allCells (fun p => table p == caps.all (fun cap => decide (cap.load p ≤ cap.threshold)))

/-- The finite replay decides exact realization by monotone caps. -/
theorem checkCover_iff (table : Table nx ny nz) (caps : List (Cap nx ny nz)) :
    checkCover table caps = true ↔ Realizes table caps := by
  simp only [checkCover, Realizes, Bool.and_eq_true, List.all_eq_true, Cap.checkMonotone_iff,
    allCells_iff, beq_iff_eq]
  refine and_congr Iff.rfl (forall_congr' fun p => ?_)
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, decide_eq_true_eq, Cap.Accepts]

/-- An exact cover by monotone caps certifies downward closure of the supplied labels. -/
theorem Realizes.downwardClosed {table : Table nx ny nz} {caps : List (Cap nx ny nz)}
    (cover : Realizes table caps) {p q : Cell nx ny nz} (below : p ≤ q)
    (admitted : table q = true) : table p = true :=
  (cover.2 p).mpr fun cap member =>
    le_trans (Cap.load_monotone (cover.1 cap member) below) ((cover.2 q).mp admitted cap member)

/-- One cell in a compressed trade and its multiplicity. -/
structure TradeEntry (nx ny nz : Nat) where
  cell : Cell nx ny nz
  count : Nat

structure Trade (nx ny nz : Nat) where
  admitted : List (TradeEntry nx ny nz)
  refused : List (TradeEntry nx ny nz)

namespace Trade

/-- Multiplicities in one coordinate bucket. -/
def marginal (coordinate : Cell nx ny nz → Fin levels)
    (side : List (TradeEntry nx ny nz)) (level : Fin levels) : Nat :=
  (side.map fun entry => if coordinate entry.cell = level then entry.count else 0).sum

/-- The number of occurrences represented by the compressed side. -/
def total (side : List (TradeEntry nx ny nz)) : Nat :=
  (side.map TradeEntry.count).sum

def SideValid (table : Table nx ny nz) (label : Bool) (side : List (TradeEntry nx ny nz)) : Prop :=
  side ≠ [] ∧ (side.map TradeEntry.cell).Nodup ∧
    ∀ entry ∈ side, 0 < entry.count ∧ table entry.cell = label

/-- The semantic conditions checked on a pair of compressed trade sides. -/
structure Valid (trade : Trade nx ny nz) (table : Table nx ny nz) : Prop where
  admitted : SideValid table true trade.admitted
  refused : SideValid table false trade.refused
  sameTotal : total trade.admitted = total trade.refused
  xMarginals : ∀ i, marginal Prod.fst trade.admitted i = marginal Prod.fst trade.refused i
  yMarginals : ∀ j, marginal (·.2.1) trade.admitted j = marginal (·.2.1) trade.refused j
  zMarginals : ∀ k, marginal (·.2.2) trade.admitted k = marginal (·.2.2) trade.refused k

private def checkSide (table : Table nx ny nz) (label : Bool)
    (side : List (TradeEntry nx ny nz)) : Bool :=
  !side.isEmpty && decide (side.map TradeEntry.cell).Nodup &&
    side.all (fun entry => decide (0 < entry.count) && table entry.cell == label)

@[simp] private theorem checkSide_iff (table : Table nx ny nz) (label : Bool)
    (side : List (TradeEntry nx ny nz)) :
    checkSide table label side = true ↔ SideValid table label side := by
  simp [checkSide, SideValid, and_assoc]

private def addToBucket (coordinate : Cell nx ny nz → Fin levels)
    (counts : Vector Nat levels) (entry : TradeEntry nx ny nz) : Vector Nat levels :=
  let i := coordinate entry.cell
  counts.set i.val (counts[i.val] + entry.count) i.isLt

private theorem addToBucket_get (coordinate : Cell nx ny nz → Fin levels)
    (counts : Vector Nat levels) (entry : TradeEntry nx ny nz) (i : Fin levels) :
    (addToBucket coordinate counts entry)[i.val] =
      counts[i.val] + (if coordinate entry.cell = i then entry.count else 0) := by
  simp only [addToBucket, Vector.getElem_set, Fin.ext_iff]
  split <;> simp_all

private theorem foldBuckets_get (coordinate : Cell nx ny nz → Fin levels)
    (side : List (TradeEntry nx ny nz)) (counts : Vector Nat levels) (i : Fin levels) :
    (side.foldl (addToBucket coordinate) counts)[i.val] =
      counts[i.val] + marginal coordinate side i := by
  induction side generalizing counts with
  | nil => simp [marginal]
  | cons entry rest ih =>
    rw [List.foldl_cons, ih, addToBucket_get]
    simp [marginal, Nat.add_assoc]

private def checkMarginals (coordinate : Cell nx ny nz → Fin levels)
    (admitted refused : List (TradeEntry nx ny nz)) : Bool :=
  let a := admitted.foldl (addToBucket coordinate) (Vector.replicate levels 0)
  let b := refused.foldl (addToBucket coordinate) (Vector.replicate levels 0)
  (List.finRange levels).all fun i => decide (a[i.val] = b[i.val])

@[simp] private theorem checkMarginals_iff (coordinate : Cell nx ny nz → Fin levels)
    (admitted refused : List (TradeEntry nx ny nz)) :
    checkMarginals coordinate admitted refused = true ↔
      ∀ i, marginal coordinate admitted i = marginal coordinate refused i := by
  simp [checkMarginals, List.mem_finRange, foldBuckets_get]

/-- Replay the side, label, total, and axis bucket checks on the written entries. -/
def check (trade : Trade nx ny nz) (table : Table nx ny nz) : Bool :=
  checkSide table true trade.admitted &&
  checkSide table false trade.refused &&
  decide (total trade.admitted = total trade.refused) &&
  checkMarginals Prod.fst trade.admitted trade.refused &&
  checkMarginals (·.2.1) trade.admitted trade.refused &&
  checkMarginals (·.2.2) trade.admitted trade.refused

/-- Replay succeeds exactly for valid compressed trades. -/
theorem check_iff (trade : Trade nx ny nz) (table : Table nx ny nz) :
    trade.check table = true ↔ trade.Valid table := by
  simp only [check, Bool.and_eq_true, checkSide_iff, decide_eq_true_eq, checkMarginals_iff, and_assoc]
  exact
    ⟨fun ⟨a, r, t, x, y, z⟩ => ⟨a, r, t, x, y, z⟩,
      fun h => ⟨h.admitted, h.refused, h.sameTotal, h.xMarginals, h.yMarginals, h.zMarginals⟩⟩

private def weightedSum (side : List (TradeEntry nx ny nz)) (f : Cell nx ny nz → Int) : Int :=
  (side.map fun entry => (entry.count : Int) * f entry.cell).sum

private theorem weightedSum_add (side : List (TradeEntry nx ny nz)) (f g : Cell nx ny nz → Int) :
    weightedSum side (fun p => f p + g p) = weightedSum side f + weightedSum side g := by
  induction side with
  | nil => rfl
  | cons entry rest ih =>
    simp only [weightedSum, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    omega

private theorem weightedSum_const (side : List (TradeEntry nx ny nz)) (t : Int) :
    weightedSum side (fun _ => t) = (total side : Int) * t := by
  induction side with
  | nil => simp [weightedSum, total]
  | cons entry rest ih =>
    simp only [weightedSum, total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.natCast_add, Int.add_mul]

private theorem weightedSum_axis (coordinate : Cell nx ny nz → Fin levels)
    (side : List (TradeEntry nx ny nz)) (profile : Fin levels → Int) :
    weightedSum side (fun p => profile (coordinate p)) =
      ∑ i, (marginal coordinate side i : Int) * profile i := by
  induction side with
  | nil => simp [weightedSum, marginal]
  | cons entry rest ih =>
    let bucket := fun i => if coordinate entry.cell = i then entry.count else 0
    have head :
        (∑ i, (bucket i : Int) * profile i) = (entry.count : Int) * profile (coordinate entry.cell) := by
      rw [Finset.sum_eq_single (coordinate entry.cell)]
      · simp [bucket]
      · intro i _ hi
        simp [bucket, Ne.symm hi]
      · simp
    simp only [weightedSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, ← head, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [marginal, bucket, Int.natCast_add, Int.add_mul]

private theorem weightedSum_of_marginals {coordinate : Cell nx ny nz → Fin levels}
    {admitted refused : List (TradeEntry nx ny nz)} (profile : Fin levels → Int)
    (equalMarginals : ∀ i, marginal coordinate admitted i = marginal coordinate refused i) :
    weightedSum admitted (fun p => profile (coordinate p)) =
      weightedSum refused (fun p => profile (coordinate p)) := by
  simp only [weightedSum_axis, equalMarginals]

private theorem weightedSum_nonpos (side : List (TradeEntry nx ny nz)) (f : Cell nx ny nz → Int)
    (nonpos : ∀ entry ∈ side, f entry.cell ≤ 0) : weightedSum side f ≤ 0 := by
  induction side with
  | nil => simp [weightedSum]
  | cons entry rest ih =>
    have head := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg entry.count)
      (nonpos entry List.mem_cons_self)
    simp only [weightedSum, List.map_cons, List.sum_cons]
    exact add_nonpos head (ih fun e he => nonpos e (List.mem_cons_of_mem _ he))

private theorem weightedSum_nonneg (side : List (TradeEntry nx ny nz)) (f : Cell nx ny nz → Int)
    (nonneg : ∀ entry ∈ side, 0 ≤ f entry.cell) : 0 ≤ weightedSum side f := by
  induction side with
  | nil => simp [weightedSum]
  | cons entry rest ih =>
    have head := Int.mul_nonneg (Int.natCast_nonneg entry.count) (nonneg entry List.mem_cons_self)
    simp only [weightedSum, List.map_cons, List.sum_cons]
    exact add_nonneg head (ih fun e he => nonneg e (List.mem_cons_of_mem _ he))

variable {trade : Trade nx ny nz} {table : Table nx ny nz}

private theorem Valid.weightedSum_gap (valid : trade.Valid table) (cap : Cap nx ny nz) :
    weightedSum trade.admitted (fun p => cap.load p - cap.threshold) =
      weightedSum trade.refused (fun p => cap.load p - cap.threshold) := by
  have x := weightedSum_of_marginals cap.x valid.xMarginals
  have y := weightedSum_of_marginals cap.y valid.yMarginals
  have z := weightedSum_of_marginals cap.z valid.zMarginals
  simp only [Cap.load, sub_eq_add_neg, weightedSum_add, weightedSum_const, valid.sameTotal, x, y, z]

private theorem eq_on_side_of_weightedSum_eq (side : List (TradeEntry nx ny nz))
    (f g : Cell nx ny nz → Int) (positive : ∀ e ∈ side, 0 < e.count)
    (ordered : ∀ e ∈ side, f e.cell ≤ g e.cell) (equal : weightedSum side f = weightedSum side g) :
    ∀ e ∈ side, f e.cell = g e.cell := by
  intro e he
  by_contra ne
  have strict := Int.mul_lt_mul_of_pos_left (lt_of_le_of_ne (ordered e he) ne)
    (Int.natCast_pos.mpr (positive e he))
  have strictSum : weightedSum side f < weightedSum side g :=
    List.sum_lt_sum (l := side) (fun a => (a.count : Int) * f a.cell)
      (fun a => (a.count : Int) * g a.cell)
      (fun a ha => Int.mul_le_mul_of_nonneg_left (ordered a ha) (Int.natCast_nonneg _))
      ⟨e, he, strict⟩
  exact strictSum.ne equal

/-- A verified refused entry has a false table label. -/
theorem Valid.refusedLabel (valid : trade.Valid table) (entry : TradeEntry nx ny nz)
    (member : entry ∈ trade.refused) : table entry.cell = false :=
  (valid.refused.2.2 entry member).2

/-- A weak separator forces every entry of a valid trade on the assigned domain to tie.
The sign assumptions cover every admission and every assigned refusal. -/
theorem Valid.on_weak_face (valid : trade.Valid table) {cap : Cap nx ny nz}
    {assigned : Cell nx ny nz → Prop}
    (admitSign : ∀ p, table p = true → cap.load p ≤ cap.threshold)
    (refuseSign : ∀ p, assigned p → cap.threshold ≤ cap.load p)
    (allowed : ∀ e ∈ trade.refused, assigned e.cell) :
    (∀ e ∈ trade.admitted, cap.load e.cell = cap.threshold) ∧
      (∀ e ∈ trade.refused, cap.load e.cell = cap.threshold) := by
  let gap := fun p => cap.load p - cap.threshold
  have below : ∀ e ∈ trade.admitted, gap e.cell ≤ 0 := fun e he =>
    Int.sub_nonpos_of_le (admitSign e.cell (valid.admitted.2.2 e he).2)
  have above : ∀ e ∈ trade.refused, 0 ≤ gap e.cell := fun e he =>
    Int.sub_nonneg_of_le (refuseSign e.cell (allowed e he))
  have balanced : weightedSum trade.admitted gap = weightedSum trade.refused gap :=
    valid.weightedSum_gap cap
  have zero := le_antisymm (weightedSum_nonpos _ _ below)
    (balanced ▸ weightedSum_nonneg _ _ above)
  have admitted := eq_on_side_of_weightedSum_eq trade.admitted gap (fun _ => 0)
    (fun e he => (valid.admitted.2.2 e he).1) below (by
      simpa only [weightedSum_const, Int.mul_zero] using zero)
  have refused := eq_on_side_of_weightedSum_eq trade.refused (fun _ => 0) gap
    (fun e he => (valid.refused.2.2 e he).1) above (by
      simpa only [weightedSum_const, Int.mul_zero] using (zero.symm.trans balanced))
  exact ⟨fun e he => Int.sub_eq_zero.mp (admitted e he),
    fun e he => Int.sub_eq_zero.mp (refused e he).symm⟩

/-- A cap that accepts all admissions cannot reject a verified trade's entire refused support. -/
theorem Valid.excludes_cap (valid : trade.Valid table) {cap : Cap nx ny nz}
    (acceptsAll : ∀ p, table p = true → cap.Accepts p) :
    ¬ ∀ entry ∈ trade.refused, cap.Rejects entry.cell := by
  intro rejects
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ valid.refused.1
  have ties := valid.on_weak_face (assigned := cap.Rejects) acceptsAll (fun _ h => h.le) rejects
  exact (ne_of_gt (rejects e he)) (ties.2 e he)

end Trade

/-- The indexed cells with a false label in the supplied table. -/
abbrev Refusal (table : Table nx ny nz) := {p : Cell nx ny nz // table p = false}

variable {table : Table nx ny nz} {caps : List (Cap nx ny nz)}

/-- Color each refusal by the first cap index that strictly rejects it. -/
def Realizes.refusalIndex (cover : Realizes table caps) (p : Refusal table) : Fin caps.length := by
  let rejects := fun cap : Cap nx ny nz => decide (cap.threshold < cap.load p.val)
  refine ⟨caps.findIdx rejects, Nat.lt_of_le_of_ne List.findIdx_le_length ?_⟩
  intro eqLength
  have accepts : ∀ cap ∈ caps, rejects cap = false := List.findIdx_eq_length.mp eqLength
  have admitted := (cover.2 p.val).mpr fun cap member => by
    simpa [rejects, Cap.Accepts] using accepts cap member
  simp [p.property] at admitted

/-- The cap named by a refusal's color rejects that cell. -/
theorem Realizes.refusalIndex_rejects (cover : Realizes table caps) (p : Refusal table) :
    (caps.get (cover.refusalIndex p)).Rejects p.val := by
  unfold Cap.Rejects
  exact of_decide_eq_true (List.findIdx_getElem (w := (cover.refusalIndex p).isLt))

/-- A cover colors the refusals without making any verified trade support monochromatic. -/
theorem Realizes.not_monochromatic (cover : Realizes table caps) {trade : Trade nx ny nz}
    (valid : trade.Valid table) (color : Fin caps.length) :
    ¬ ∀ entry (member : entry ∈ trade.refused),
      cover.refusalIndex ⟨entry.cell, valid.refusedLabel entry member⟩ = color := by
  intro sameColor
  refine valid.excludes_cap (cap := caps.get color)
    (fun p admitted => (cover.2 p).mp admitted _ (List.get_mem caps color)) ?_
  intro entry member
  have rejects := cover.refusalIndex_rejects ⟨entry.cell, valid.refusedLabel entry member⟩
  rwa [sameColor entry member] at rejects

/-- One verified trade forces every exact cover to have at least two caps. -/
theorem Trade.Valid.two_le_cover_length {trade : Trade nx ny nz} (valid : trade.Valid table)
    (cover : Realizes table caps) : 2 ≤ caps.length := by
  obtain ⟨entry, member⟩ := List.exists_mem_of_ne_nil _ valid.refused.1
  let color := cover.refusalIndex ⟨entry.cell, valid.refusedLabel entry member⟩
  by_contra smaller
  apply cover.not_monochromatic valid color
  intro e he
  apply Fin.ext
  have first := color.isLt
  have second := (cover.refusalIndex ⟨e.cell, valid.refusedLabel e he⟩).isLt
  omega

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Cap.checkMonotone_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cap.checkMonotone_iff

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Cap.load_monotone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cap.load_monotone

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.checkCover' does not depend on any axioms
-/
#guard_msgs in
#print axioms checkCover

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.checkCover_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkCover_iff

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Realizes.downwardClosed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Realizes.downwardClosed

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Trade.check' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Trade.check

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Trade.check_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Trade.check_iff

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Trade.Valid.on_weak_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Trade.Valid.on_weak_face

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Trade.Valid.excludes_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Trade.Valid.excludes_cap

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Realizes.refusalIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Realizes.refusalIndex

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Realizes.refusalIndex_rejects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Realizes.refusalIndex_rejects

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Realizes.not_monochromatic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Realizes.not_monochromatic

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Trade.Valid.two_le_cover_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Trade.Valid.two_le_cover_length


end Minerva.Experiments.AdditiveCapCertificates

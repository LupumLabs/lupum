import DependentPayload.TransformBuffers
import DependentPayload.Materialization

namespace DependentPayload.Transform

open Aeneas Aeneas.Std dependent_payload

def clauseEnds : ℕ → List (List Std.Usize) → List ℕ
  | _, [] => []
  | start, clause :: rest => (start + clause.length) :: clauseEnds (start + clause.length) rest

def regionCost (clauses : List (List Std.Usize)) : ℕ := clauses.length + clauses.flatten.length

def spend (cost : ℕ) (s : State) : State := { s with remaining := s.remaining - cost }

def regionResult (clauses : List (List Std.Usize)) (s : State) : State :=
  { s with
    ends := overwrite s.ends s.clauses (clauseEnds s.usedAtoms clauses)
    atoms := overwrite s.atoms s.usedAtoms clauses.flatten
    clauses := s.clauses + clauses.length
    usedAtoms := s.usedAtoms + clauses.flatten.length
    remaining := s.remaining - regionCost clauses }

theorem clauseEnds_length (start : ℕ) (clauses : List (List Std.Usize)) :
    (clauseEnds start clauses).length = clauses.length := by
  induction clauses generalizing start with
  | nil => rfl
  | cons clause rest ih => simp only [clauseEnds, List.length_cons, ih]

theorem clauseEnds_append (start : ℕ) (left right : List (List Std.Usize)) :
    clauseEnds start (left ++ right) =
      clauseEnds start left ++ clauseEnds (start + left.flatten.length) right := by
  induction left generalizing start with
  | nil => simp [clauseEnds]
  | cons clause rest ih => simp [clauseEnds, ih, Nat.add_assoc]

theorem regionCost_append (left right : List (List Std.Usize)) :
    regionCost (left ++ right) = regionCost left + regionCost right := by
  simp [regionCost, List.flatten_append]
  omega

theorem regionResult_nil (s : State) : regionResult [] s = s := by
  simp [regionResult, clauseEnds, regionCost, overwrite_nil]

theorem regionResult_append (left right : List (List Std.Usize)) (s : State)
    (endsSpace : s.clauses + left.length ≤ s.ends.length)
    (atomSpace : s.usedAtoms + left.flatten.length ≤ s.atoms.length) :
    regionResult right (regionResult left s) = regionResult (left ++ right) s := by
  simp only [regionResult, List.length_append, List.flatten_append, regionCost_append]
  rw [← clauseEnds_length s.usedAtoms left] at endsSpace
  rw [show s.clauses + left.length = s.clauses + (clauseEnds s.usedAtoms left).length by rw [clauseEnds_length]]
  rw [overwrite_append s.ends _ _ _ endsSpace,
    overwrite_append s.atoms _ _ _ atomSpace, ← clauseEnds_append]
  simp [clauseEnds_length, Nat.add_assoc, Nat.sub_sub]

theorem regionResult_spend (clauses : List (List Std.Usize)) (cost : ℕ) (s : State) :
    regionResult clauses (spend cost s) = spend cost (regionResult clauses s) := by
  simp only [regionResult, spend, Nat.sub_sub]
  congr 1
  omega

theorem spend_spend (first second : ℕ) (s : State) :
    spend second (spend first s) = spend (first + second) s := by
  simp [spend, Nat.sub_sub]

theorem charge_complete (s : State) (work : 1 ≤ s.remaining) :
    chargeModel s = (.Ok (), spend 1 s) := by
  simp [chargeModel, show s.remaining ≠ 0 by omega, spend]

theorem emit_complete (left right : List Std.Usize) (s : State)
    (endsSpace : s.clauses < s.ends.length)
    (atomSpace : s.usedAtoms + left.length + right.length ≤ s.atoms.length)
    (work : 1 + left.length + right.length ≤ s.remaining) :
    emitModel left right s = (.Ok (), regionResult [left ++ right] s) := by
  have leftSpace : s.usedAtoms + left.length ≤ s.atoms.length := by omega
  rw [emitModel, charge_complete s (by omega)]
  simp only [next, spend, endsSpace, ite_true]
  erw [copy_complete left (spend 1 s) leftSpace (by dsimp [spend]; omega)]
  erw [copy_complete right (copyResult left (spend 1 s)) (by
    simp only [copyResult, spend, overwrite_length _ _ _ leftSpace]
    exact atomSpace) (by dsimp [copyResult, spend]; omega)]
  simp only [copyResult, spend, regionResult, clauseEnds, regionCost,
    List.length_singleton, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append]
  rw [overwrite_append _ _ _ _ leftSpace]
  have singletonEnd : overwrite s.ends s.clauses [s.usedAtoms + left.length + right.length] =
      s.ends.set s.clauses (s.usedAtoms + left.length + right.length) := by
    rw [← overwrite_cons _ _ _ [] endsSpace, overwrite_nil]
  simp only [Nat.add_assoc] at singletonEnd ⊢
  rw [singletonEnd]
  simp [Nat.sub_sub, Nat.add_assoc]

theorem regionResult_ends_length (clauses : List (List Std.Usize)) (s : State)
    (space : s.clauses + clauses.length ≤ s.ends.length) :
    (regionResult clauses s).ends.length = s.ends.length :=
  overwrite_length _ _ _ (by simpa only [clauseEnds_length] using space)

theorem regionResult_atoms_length (clauses : List (List Std.Usize)) (s : State)
    (space : s.usedAtoms + clauses.flatten.length ≤ s.atoms.length) :
    (regionResult clauses s).atoms.length = s.atoms.length := overwrite_length _ _ _ space

theorem regionCost_cons (clause : List Std.Usize) (rest : List (List Std.Usize)) :
    regionCost (clause :: rest) = 1 + clause.length + regionCost rest := by
  simp [regionCost]
  omega

theorem lower_complete (clauses : List Clause) (s : State)
    (endsSpace : s.clauses + clauses.length ≤ s.ends.length)
    (atomSpace : s.usedAtoms + (Materialization.contents clauses).flatten.length ≤ s.atoms.length)
    (work : regionCost (Materialization.contents clauses) ≤ s.remaining) :
    lowerModel clauses s = (.Ok (), regionResult (Materialization.contents clauses) s) := by
  induction clauses generalizing s with
  | nil => simp [lowerModel, Materialization.contents, regionResult_nil]
  | cons clause rest ih =>
    change s.usedAtoms + (clause.atoms.val :: Materialization.contents rest).flatten.length ≤ _ at atomSpace
    change regionCost (clause.atoms.val :: Materialization.contents rest) ≤ _ at work
    simp only [List.length_cons] at endsSpace
    simp only [List.flatten_cons, List.length_append] at atomSpace
    rw [regionCost_cons] at work
    have es : s.clauses + [clause.atoms.val].length ≤ s.ends.length := by simp; omega
    have ats : s.usedAtoms + [clause.atoms.val].flatten.length ≤ s.atoms.length := by simp; omega
    rw [lowerModel, emit_complete _ [] s (by omega) (by simp; omega) (by simp; omega)]
    simp only [List.append_nil, next]
    rw [ih _ (by rw [regionResult_ends_length _ _ es]; dsimp [regionResult]; omega)
      (by rw [regionResult_atoms_length _ _ ats]; dsimp [regionResult]; simp only [List.append_nil]; omega)
      (by dsimp [regionResult]; simp only [regionCost_cons, show regionCost [] = 0 by rfl, Nat.add_zero]; omega)]
    rw [regionResult_append _ _ _ es ats]
    rfl

theorem rowLoop_complete (left : List Std.Usize) (right : List Clause) (s : State)
    (endsSpace : s.clauses + right.length ≤ s.ends.length)
    (atomSpace : s.usedAtoms + (right.map (fun c => left ++ c.atoms.val)).flatten.length ≤ s.atoms.length)
    (work : regionCost (right.map (fun c => left ++ c.atoms.val)) ≤ s.remaining) :
    rowLoopModel left right s =
      (.Ok (), regionResult (right.map (fun c => left ++ c.atoms.val)) s) := by
  induction right generalizing s with
  | nil => simp [rowLoopModel, regionResult_nil]
  | cons clause rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at endsSpace atomSpace
    simp only [List.map_cons, regionCost_cons, List.length_append] at work
    have es : s.clauses + [left ++ clause.atoms.val].length ≤ s.ends.length := by simp; omega
    have ats : s.usedAtoms + [left ++ clause.atoms.val].flatten.length ≤ s.atoms.length := by simp; omega
    rw [rowLoopModel, emit_complete left _ s (by omega) (by omega) (by omega)]
    simp only [next]
    rw [ih _ (by rw [regionResult_ends_length _ _ es]; dsimp [regionResult]; omega)
      (by rw [regionResult_atoms_length _ _ ats]; dsimp [regionResult]; simp only [List.append_nil, List.length_append]; omega)
      (by dsimp [regionResult]; simp only [regionCost_cons, show regionCost [] = 0 by rfl, List.length_append, Nat.add_zero]; omega)]
    rw [regionResult_append _ _ _ es ats]
    rfl

theorem row_complete (left : List Std.Usize) (right : List Clause) (s : State)
    (endsSpace : s.clauses + right.length ≤ s.ends.length)
    (atomSpace : s.usedAtoms + (right.map (fun c => left ++ c.atoms.val)).flatten.length ≤ s.atoms.length)
    (work : 1 + regionCost (right.map (fun c => left ++ c.atoms.val)) ≤ s.remaining) :
    rowModel left right s =
      (.Ok (), spend 1 (regionResult (right.map (fun c => left ++ c.atoms.val)) s)) := by
  rw [rowModel, charge_complete _ (by omega)]
  change rowLoopModel left right (spend 1 s) = _
  rw [rowLoop_complete left right (spend 1 s) endsSpace atomSpace (by dsimp [spend]; omega),
    regionResult_spend]

theorem product_cons (clause : Clause) (rest right : List Clause) :
    Materialization.product (Materialization.contents (clause :: rest)) (Materialization.contents right) =
      right.map (fun c => clause.atoms.val ++ c.atoms.val) ++
        Materialization.product (Materialization.contents rest) (Materialization.contents right) := by
  simp [Materialization.product, Materialization.contents, List.map_map]

theorem product_complete (left right : List Clause) (s : State)
    (endsSpace : s.clauses +
      (Materialization.product (Materialization.contents left) (Materialization.contents right)).length ≤ s.ends.length)
    (atomSpace : s.usedAtoms +
      (Materialization.product (Materialization.contents left) (Materialization.contents right)).flatten.length ≤ s.atoms.length)
    (work : left.length +
      regionCost (Materialization.product (Materialization.contents left) (Materialization.contents right)) ≤ s.remaining) :
    productModel right left s = (.Ok (), spend left.length
      (regionResult (Materialization.product (Materialization.contents left) (Materialization.contents right)) s)) := by
  induction left generalizing s with
  | nil => simp [productModel, Materialization.product, Materialization.contents, regionResult_nil, spend]
  | cons clause rest ih =>
    rw [product_cons] at endsSpace atomSpace work ⊢
    simp only [List.length_append, List.length_map, List.flatten_append, regionCost_append,
      List.length_cons] at endsSpace atomSpace work
    have es : s.clauses + (right.map (fun c => clause.atoms.val ++ c.atoms.val)).length ≤ s.ends.length := by
      simp only [List.length_map]; omega
    have ats : s.usedAtoms + (right.map (fun c => clause.atoms.val ++ c.atoms.val)).flatten.length ≤ s.atoms.length := by omega
    rw [productModel, row_complete _ _ s (by simpa only [List.length_map] using es) ats (by omega)]
    change productModel right rest (spend 1 (regionResult _ s)) = _
    rw [ih _ (by
      change (regionResult _ s).clauses + _ ≤ (regionResult _ s).ends.length
      rw [regionResult_ends_length _ _ es]
      dsimp [regionResult]; simp only [List.length_map]; omega)
      (by
        change (regionResult _ s).usedAtoms + _ ≤ (regionResult _ s).atoms.length
        rw [regionResult_atoms_length _ _ ats]
        dsimp [regionResult]; omega)
      (by dsimp [spend, regionResult]; omega)]
    rw [regionResult_spend, regionResult_append _ _ _ es ats, spend_spend]
    congr 2
    simp only [List.length_cons]
    omega

def flipResult (source : List Bool) (s : State) : State :=
  { s with
    bits := overwrite s.bits s.usedBits (source.map Bool.not)
    usedBits := s.usedBits + source.length
    remaining := s.remaining - source.length }

theorem flip_complete (source : List Bool) (s : State)
    (space : s.usedBits + source.length ≤ s.bits.length) (work : source.length ≤ s.remaining) :
    flipModel source s = (.Ok (), flipResult source s) := by
  induction source generalizing s with
  | nil => simp [flipModel, flipResult, overwrite_nil]
  | cons bit rest ih =>
    have hz : s.remaining ≠ 0 := by simp only [List.length_cons] at work; omega
    have inside : s.usedBits < s.bits.length := by simp only [List.length_cons] at space; omega
    simp only [flipModel, chargeModel, hz, ite_false, next, inside, ite_true]
    rw [ih _ (by simp; simp only [List.length_cons] at space; omega)
      (by simp only [List.length_cons] at work; dsimp; omega)]
    simp only [flipResult, List.length_cons, List.map_cons]
    rw [overwrite_cons s.bits s.usedBits (!bit) (rest.map Bool.not) inside]
    simp only [Nat.sub_sub]
    congr 2 <;> omega

theorem flipResult_spend (bits : List Bool) (cost : ℕ) (s : State) :
    flipResult bits (spend cost s) = spend cost (flipResult bits s) := by
  simp only [flipResult, spend, Nat.sub_sub]
  congr 1
  omega

def transformCost (source : Record) : ℕ :=
  2 + source.index.extension.clauses.val.length +
    regionCost (Materialization.output source.index source.payload) + source.payload.bits.val.length

def fillResult (source : Record) (s : State) : State :=
  spend (2 + source.index.extension.clauses.val.length)
    (flipResult source.payload.bits.val (regionResult (Materialization.output source.index source.payload) s))

private theorem next_ok (s : State) (k : State → Outcome) : next (.Ok (), s) k = k s := rfl

theorem fill_complete (source : Record) (s : State)
    (endsSpace : s.clauses + (Materialization.output source.index source.payload).length ≤ s.ends.length)
    (atomSpace : s.usedAtoms + (Materialization.output source.index source.payload).flatten.length ≤ s.atoms.length)
    (bitSpace : s.usedBits + source.payload.bits.val.length ≤ s.bits.length)
    (work : transformCost source ≤ s.remaining) :
    fillModel source s = (.Ok (), fillResult source s) := by
  simp only [Materialization.output, List.length_append, List.flatten_append] at endsSpace atomSpace
  simp only [transformCost, Materialization.output, regionCost_append] at work
  have es : s.clauses + (Materialization.contents source.index.lower.clauses.val).length ≤ s.ends.length := by omega
  have ats : s.usedAtoms + (Materialization.contents source.index.lower.clauses.val).flatten.length ≤ s.atoms.length := by omega
  rw [fillModel, charge_complete _ (by omega)]
  rw [next_ok]
  erw [lower_complete _ (spend 1 s) (by simpa only [spend, Materialization.contents, List.length_map] using es)
    ats (by dsimp [spend]; omega)]
  rw [next_ok]
  erw [product_complete _ _ _ (by
    erw [regionResult_ends_length _ (spend 1 s) es]; dsimp [regionResult, spend]; omega)
    (by erw [regionResult_atoms_length _ (spend 1 s) ats]; dsimp [regionResult, spend]; omega)
    (by dsimp [regionResult, spend]; omega)]
  simp only [regionResult_spend, regionResult_append _ _ _ es ats, spend_spend]
  rw [next_ok]
  erw [flip_complete source.payload.bits.val (spend (1 + source.index.extension.clauses.val.length) (regionResult (Materialization.output source.index source.payload) s)) bitSpace (by
    dsimp [spend, regionResult]; simp only [Materialization.output, regionCost_append]; omega)]
  rw [next_ok]
  erw [charge_complete _ (by
    dsimp [flipResult, spend, regionResult]; simp only [Materialization.output, regionCost_append]; omega)]
  rw [flipResult_spend, spend_spend]
  unfold fillResult
  congr 2
  omega

end DependentPayload.Transform

/-- info: 'DependentPayload.Transform.clauseEnds_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Transform.clauseEnds_length

/-- info: 'DependentPayload.Transform.clauseEnds_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Transform.clauseEnds_append

/-- info: 'DependentPayload.Transform.regionCost_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.regionCost_append

/-- info: 'DependentPayload.Transform.regionResult_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Transform.regionResult_nil

/-- info: 'DependentPayload.Transform.regionResult_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.regionResult_append

/-- info: 'DependentPayload.Transform.regionResult_spend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.regionResult_spend

/-- info: 'DependentPayload.Transform.spend_spend' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Transform.spend_spend

/-- info: 'DependentPayload.Transform.charge_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.charge_complete

/-- info: 'DependentPayload.Transform.emit_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.emit_complete

/-- info: 'DependentPayload.Transform.regionResult_ends_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.regionResult_ends_length

/-- info: 'DependentPayload.Transform.regionResult_atoms_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.regionResult_atoms_length

/-- info: 'DependentPayload.Transform.regionCost_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.regionCost_cons

/-- info: 'DependentPayload.Transform.lower_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.lower_complete

/-- info: 'DependentPayload.Transform.rowLoop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.rowLoop_complete

/-- info: 'DependentPayload.Transform.row_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.row_complete

/-- info: 'DependentPayload.Transform.product_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.product_cons

/-- info: 'DependentPayload.Transform.product_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.product_complete

/-- info: 'DependentPayload.Transform.flip_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.flip_complete

/-- info: 'DependentPayload.Transform.flipResult_spend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.flipResult_spend

/-- info: 'DependentPayload.Transform.fill_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.fill_complete

/-
Finite rank capacity for packed HLC frontier schedules.

This module proves the total arithmetic core over natural-number ranks. It
does not depend on machine-word overflow behavior or a time-source policy.
-/
import Mathlib.Tactic

namespace Hlc.RankCapacity

/-- Committed logical ranks per physical level. -/
structure LogicalCapacity where
  slots : Nat
  slots_pos : 0 < slots

/-- Finite physical and logical committed domains. -/
structure FiniteBounds where
  physicalMax : Nat
  capacity : LogicalCapacity

/-- A committed HLC pair. The logical sentinel is unrepresentable. -/
structure Stamp (bounds : FiniteBounds) where
  physical : Fin (bounds.physicalMax + 1)
  logical : Fin bounds.capacity.slots

/-- Order-preserving integer position of a committed pair. -/
def Stamp.rank {bounds : FiniteBounds} (stamp : Stamp bounds) : Nat :=
  stamp.physical.val * bounds.capacity.slots + stamp.logical.val

/-- Number of committed HLC pairs. -/
def FiniteBounds.stateCount (bounds : FiniteBounds) : Nat :=
  (bounds.physicalMax + 1) * bounds.capacity.slots

/-- A committed rank is inside the finite state interval. -/
theorem Stamp.rank_lt_stateCount {bounds : FiniteBounds}
    (stamp : Stamp bounds) : stamp.rank < bounds.stateCount := by
  calc
    stamp.rank <
        stamp.physical.val * bounds.capacity.slots + bounds.capacity.slots :=
      Nat.add_lt_add_left stamp.logical.isLt _
    _ = (stamp.physical.val + 1) * bounds.capacity.slots := by
      simp [Nat.add_mul]
    _ ≤ bounds.stateCount := by
      exact Nat.mul_le_mul_right bounds.capacity.slots
        (Nat.succ_le_iff.mpr stamp.physical.isLt)

/-- Division by the logical capacity recovers the physical component. -/
theorem Stamp.rank_div {bounds : FiniteBounds} (stamp : Stamp bounds) :
    stamp.rank / bounds.capacity.slots = stamp.physical.val := by
  rw [Stamp.rank, Nat.add_comm]
  rw [Nat.add_mul_div_right stamp.logical.val stamp.physical.val
    bounds.capacity.slots_pos]
  rw [Nat.div_eq_of_lt stamp.logical.isLt]
  simp

/-- Remainder by the logical capacity recovers the logical component. -/
theorem Stamp.rank_mod {bounds : FiniteBounds} (stamp : Stamp bounds) :
    stamp.rank % bounds.capacity.slots = stamp.logical.val := by
  rw [Stamp.rank, Nat.mul_add_mod_self_right]
  exact Nat.mod_eq_of_lt stamp.logical.isLt

/-- Rank uniquely identifies a committed pair. -/
theorem Stamp.rank_injective {bounds : FiniteBounds} :
    Function.Injective (@Stamp.rank bounds) := by
  intro left right equal
  have physicalEqual := congrArg (fun value => value / bounds.capacity.slots) equal
  rw [left.rank_div, right.rank_div] at physicalEqual
  have logicalEqual := congrArg (fun value => value % bounds.capacity.slots) equal
  rw [left.rank_mod, right.rank_mod] at logicalEqual
  cases left with
  | mk leftPhysical leftLogical =>
      cases right with
      | mk rightPhysical rightLogical =>
          rw [Stamp.mk.injEq]
          exact ⟨Fin.ext physicalEqual, Fin.ext logicalEqual⟩

/-- A committed state carrying proof that it remains below a reserved reset. -/
structure BelowReset (bounds : FiniteBounds)
    (target : Fin (bounds.physicalMax + 1)) where
  stamp : Stamp bounds
  below : stamp.rank < target.val * bounds.capacity.slots

/-- Positive remaining ranks through the reserved zero target. -/
def BelowReset.budget {bounds : FiniteBounds}
    {target : Fin (bounds.physicalMax + 1)}
    (state : BelowReset bounds target) : Nat :=
  target.val * bounds.capacity.slots - state.stamp.rank

/-- A below-reset state always carries positive budget. -/
theorem BelowReset.budget_pos {bounds : FiniteBounds}
    {target : Fin (bounds.physicalMax + 1)}
    (state : BelowReset bounds target) : 0 < state.budget :=
  Nat.sub_pos_iff_lt.mpr state.below

/-- One low-read receive advances past both inputs. -/
def receiveStep (current remote : Nat) : Nat :=
  max current remote + 1

/-- A send advances locally or resets to the sampled physical boundary. -/
def sendStep (current readingBoundary : Nat) : Nat :=
  max (current + 1) readingBoundary

/-- A send always advances past the committed rank. -/
theorem sendStep_ge_successor (current readingBoundary : Nat) :
    current + 1 ≤ sendStep current readingBoundary := by
  simp [sendStep]

/-- A nonzero-logical send result cannot have come from a physical reset. -/
theorem sendStep_eq_successor_of_mod_ne_zero (capacity : LogicalCapacity)
    (current readingBoundary : Nat)
    (readingBoundary_zero : readingBoundary % capacity.slots = 0)
    (result_nonzero : sendStep current readingBoundary % capacity.slots ≠ 0) :
    sendStep current readingBoundary = current + 1 := by
  by_cases reset : current + 1 ≤ readingBoundary
  · rw [sendStep, max_eq_right reset] at result_nonzero
    exact False.elim (result_nonzero readingBoundary_zero)
  · rw [sendStep, max_eq_left (by omega)]

/-- Zero-receive and nonzero-receive branches can share only a logical-zero send. -/
theorem common_send_mod_eq_zero (capacity : LogicalCapacity)
    {stem branch zeroReading branchReading : Nat}
    (branch_progress : stem < branch)
    (zeroReading_zero : zeroReading % capacity.slots = 0)
    (common : sendStep stem zeroReading = sendStep branch branchReading) :
    sendStep stem zeroReading % capacity.slots = 0 := by
  by_contra result_nonzero
  have zeroResult := sendStep_eq_successor_of_mod_ne_zero capacity
    stem zeroReading zeroReading_zero result_nonzero
  have branchResult := sendStep_ge_successor branch branchReading
  rw [zeroResult] at common
  omega

/-- A receive sequence in execution order. -/
def receiveMany : Nat → List Nat → Nat
  | current, [] => current
  | current, remote :: rest => receiveMany (receiveStep current remote) rest

/-- Canonical one-based ranks for one foreign author's probe prefix. -/
def prefixRanks (probes : Nat) : List Nat :=
  (List.range probes).map (fun rank => rank + 1)

/-- Translate relative ranks into one absolute packed-rank interval. -/
def translateRanks (base : Nat) (ranks : List Nat) : List Nat :=
  ranks.map (base + ·)

/-- Receive composition follows list concatenation. -/
theorem receiveMany_append (current : Nat) (left right : List Nat) :
    receiveMany current (left ++ right) =
      receiveMany (receiveMany current left) right := by
  induction left generalizing current with
  | nil => rfl
  | cons remote rest ih =>
      simp only [List.cons_append, receiveMany]
      exact ih (receiveStep current remote)

/-- Packed receive is equivariant under a common rank translation. -/
theorem receiveStep_add_left (base current remote : Nat) :
    receiveStep (base + current) (base + remote) =
      base + receiveStep current remote := by
  simp only [receiveStep]
  omega

/-- A translated receive trace preserves its relative result. -/
theorem receiveMany_translateRanks (base current : Nat) (remotes : List Nat) :
    receiveMany (base + current) (translateRanks base remotes) =
      base + receiveMany current remotes := by
  induction remotes generalizing current with
  | nil => rfl
  | cons remote rest ih =>
      simp only [translateRanks, List.map_cons, receiveMany]
      rw [receiveStep_add_left]
      exact ih (receiveStep current remote)

/-- Receive one author's rank-minimal prefix `1, ..., count`. -/
def receivePrefix (current : Nat) : Nat → Nat
  | 0 => current
  | count + 1 => receiveStep (receivePrefix current count) (count + 1)

/-- Receive `authors` complete rank-minimal prefixes in author-major order. -/
def receiveAuthors (current probes : Nat) : Nat → Nat
  | 0 => current
  | authors + 1 => receiveAuthors (receivePrefix current probes) probes authors

/-- The explicit canonical prefix list implements `receivePrefix`. -/
theorem receiveMany_prefixRanks (current probes : Nat) :
    receiveMany current (prefixRanks probes) = receivePrefix current probes := by
  induction probes with
  | zero => rfl
  | succ probes ih =>
      rw [prefixRanks, List.range_succ, List.map_append,
        receiveMany_append]
      simp only [List.map_singleton, receiveMany, receivePrefix]
      change receiveStep (receiveMany current (prefixRanks probes))
        (probes + 1) = receiveStep (receivePrefix current probes) (probes + 1)
      rw [ih]

/-- Repeating canonical prefix lists implements `receiveAuthors`. -/
theorem receiveMany_authorPrefixes (current probes : Nat) (authors : List α) :
    receiveMany current (authors.flatMap (fun _ => prefixRanks probes)) =
      receiveAuthors current probes authors.length := by
  induction authors generalizing current with
  | nil => rfl
  | cons author rest ih =>
      simp only [List.flatMap_cons, receiveMany_append, List.length_cons,
        receiveMany_prefixRanks, receiveAuthors]
      exact ih (receivePrefix current probes)

/-- Receive `authors` equal endpoint ranks. -/
def receiveEndpoints (current endpoint : Nat) : Nat → Nat
  | 0 => current
  | authors + 1 =>
      receiveEndpoints (receiveStep current endpoint) endpoint authors

/-- Each receive spends at least one rank. -/
theorem receiveMany_ge_start_add_length (current : Nat) (remotes : List Nat) :
    current + remotes.length ≤ receiveMany current remotes := by
  induction remotes generalizing current with
  | nil => simp [receiveMany]
  | cons remote rest ih =>
      simp only [receiveMany, List.length_cons]
      have step : current + 1 ≤ receiveStep current remote := by
        simp [receiveStep]
      have suffix := ih (receiveStep current remote)
      omega

/-- A nonempty sequence inherits its first remote's rank floor. -/
theorem receiveMany_ge_length_add_max_of_head_ge
    {current remote floor : Nat} {rest : List Nat}
    (remote_ge : floor ≤ remote) :
    (remote :: rest).length + max current floor ≤
      receiveMany current (remote :: rest) := by
  simp only [receiveMany, List.length_cons]
  have first : max current floor + 1 ≤ receiveStep current remote := by
    simp only [receiveStep]
    omega
  have suffix := receiveMany_ge_start_add_length
    (receiveStep current remote) rest
  omega

/-- A nonempty positive-remote sequence has the full normalized lower bound. -/
theorem receiveMany_ge_length_add_max {current remote : Nat} {rest : List Nat}
    (remote_pos : 0 < remote) :
    (remote :: rest).length + max current 1 ≤
      receiveMany current (remote :: rest) :=
  receiveMany_ge_length_add_max_of_head_ge (by omega)

/-- One nonempty rank-minimal prefix has an exact closed form. -/
theorem receivePrefix_succ (current count : Nat) :
    receivePrefix current (count + 1) = count + 1 + max current 1 := by
  induction count with
  | zero => simp [receivePrefix, receiveStep, Nat.add_comm]
  | succ count ih =>
      rw [receivePrefix, ih]
      simp only [receiveStep]
      omega

/-- Complete positive-length prefixes attain the full packed rank demand. -/
theorem receiveAuthors_succ (current probes authors : Nat) (probes_pos : 0 < probes) :
    receiveAuthors current probes (authors + 1) =
      (authors + 1) * probes + max current 1 := by
  obtain ⟨prior, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt probes_pos)
  induction authors generalizing current with
  | zero =>
      simp [receiveAuthors, receivePrefix_succ]
  | succ authors ih =>
      rw [receiveAuthors]
      rw [ih (receivePrefix current (prior + 1))]
      rw [receivePrefix_succ]
      rw [max_eq_left (by omega : 1 ≤ prior + 1 + max current 1)]
      simp only [Nat.succ_eq_add_one]
      ring

/-- Equal endpoint ranks attain their exact packed demand. -/
theorem receiveEndpoints_succ (current endpoint authors : Nat) :
    receiveEndpoints current endpoint (authors + 1) =
      authors + 1 + max current endpoint := by
  induction authors generalizing current with
  | zero => simp [receiveEndpoints, receiveStep, Nat.add_comm]
  | succ authors ih =>
      rw [receiveEndpoints, ih]
      simp only [receiveStep]
      rw [max_eq_left (by omega : endpoint ≤ max current endpoint + 1)]
      omega

/-- Worst pre-final rank for exact-once full-prefix receipt. -/
def fullDemand (foreignAuthors probes earlier : Nat) : Nat :=
  foreignAuthors * probes + max earlier 1

/-- Worst pre-final rank for endpoint-only receipt. -/
def endpointDemand (foreignAuthors probes earlier : Nat) : Nat :=
  foreignAuthors + max earlier probes

/-- Every full selected receive sequence pays at least `fullDemand`. -/
theorem fullDemand_le_receiveMany
    {foreignAuthors probes earlier remote : Nat} {rest : List Nat}
    (length_eq : (remote :: rest).length = foreignAuthors * probes)
    (remote_pos : 0 < remote) :
    fullDemand foreignAuthors probes earlier ≤
      receiveMany earlier (remote :: rest) := by
  have bound := receiveMany_ge_length_add_max
    (current := earlier) (rest := rest) remote_pos
  simpa [fullDemand, length_eq] using bound

/-- Every all-selected endpoint sequence pays at least `endpointDemand`. -/
theorem endpointDemand_le_receiveMany
    {foreignAuthors probes earlier remote : Nat} {rest : List Nat}
    (length_eq : (remote :: rest).length = foreignAuthors)
    (remote_ge : probes ≤ remote) :
    endpointDemand foreignAuthors probes earlier ≤
      receiveMany earlier (remote :: rest) := by
  have bound := receiveMany_ge_length_add_max_of_head_ge
    (current := earlier) (rest := rest) remote_ge
  simpa [endpointDemand, length_eq] using bound

/-- The canonical full-prefix schedule attains `fullDemand`. -/
theorem fullDemand_attained (current probes authors : Nat)
    (probes_pos : 0 < probes) :
    receiveAuthors current probes (authors + 1) =
      fullDemand (authors + 1) probes current := by
  rw [receiveAuthors_succ current probes authors probes_pos]
  simp only [fullDemand]

/-- Positive canonical schedules attain `fullDemand`. -/
theorem receiveAuthors_eq_fullDemand_of_pos
    (current probes authors : Nat)
    (probes_pos : 0 < probes) (authors_pos : 0 < authors) :
    receiveAuthors current probes authors =
      fullDemand authors probes current := by
  obtain ⟨prior, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt authors_pos)
  exact fullDemand_attained current probes prior probes_pos

/-- The all-selected endpoint schedule attains `endpointDemand`. -/
theorem endpointDemand_attained (current endpoint authors : Nat) :
    receiveEndpoints current endpoint authors =
      if authors = 0 then current else endpointDemand authors endpoint current := by
  cases authors with
  | zero => simp [receiveEndpoints]
  | succ authors =>
      rw [receiveEndpoints_succ]
      simp [endpointDemand]

/-- Least later physical span whose logical-zero rank exceeds `demand`. -/
def resetSpan (capacity : LogicalCapacity) (demand : Nat) : Nat :=
  demand / capacity.slots + 1

/-- Natural-number ceiling division. -/
def ceilDiv (numerator denominator : Nat) : Nat :=
  (numerator + denominator - 1) / denominator

/-- The least reset span is the report's ceiling formula. -/
theorem resetSpan_eq_ceilDiv (capacity : LogicalCapacity) (demand : Nat) :
    resetSpan capacity demand = ceilDiv (demand + 1) capacity.slots := by
  unfold resetSpan ceilDiv
  rw [show demand + 1 + capacity.slots - 1 = demand + capacity.slots by omega]
  exact (Nat.add_div_right demand capacity.slots_pos).symm

/-- Rank headroom is equivalent to admitting the least reset span. -/
theorem demand_lt_iff_resetSpan_le (capacity : LogicalCapacity)
    (demand physicalHeadroom : Nat) :
    demand < physicalHeadroom * capacity.slots ↔
      resetSpan capacity demand ≤ physicalHeadroom := by
  rw [resetSpan]
  have quotient := Nat.div_lt_iff_lt_mul capacity.slots_pos
    (x := demand) (y := physicalHeadroom)
  omega

/-- Full-prefix packed feasibility after the exact pre-final bound. -/
theorem fullDemand_lt_iff (capacity : LogicalCapacity)
    (foreignAuthors probes earlier physicalHeadroom : Nat) :
    fullDemand foreignAuthors probes earlier <
        physicalHeadroom * capacity.slots ↔
      resetSpan capacity (fullDemand foreignAuthors probes earlier) ≤
        physicalHeadroom :=
  demand_lt_iff_resetSpan_le capacity
    (fullDemand foreignAuthors probes earlier) physicalHeadroom

/-- Endpoint-only packed feasibility after the exact pre-final bound. -/
theorem endpointDemand_lt_iff (capacity : LogicalCapacity)
    (foreignAuthors probes earlier physicalHeadroom : Nat) :
    endpointDemand foreignAuthors probes earlier <
        physicalHeadroom * capacity.slots ↔
      resetSpan capacity (endpointDemand foreignAuthors probes earlier) ≤
        physicalHeadroom :=
  demand_lt_iff_resetSpan_le capacity
    (endpointDemand foreignAuthors probes earlier) physicalHeadroom

/-! The arithmetic core has no admitted obligations. -/

/-- info: 'Hlc.RankCapacity.Stamp.rank_lt_stateCount' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Stamp.rank_lt_stateCount

/-- info: 'Hlc.RankCapacity.Stamp.rank_div' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Stamp.rank_div

/-- info: 'Hlc.RankCapacity.Stamp.rank_mod' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Stamp.rank_mod

/-- info: 'Hlc.RankCapacity.Stamp.rank_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Stamp.rank_injective

/-- info: 'Hlc.RankCapacity.BelowReset.budget_pos' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BelowReset.budget_pos

/-- info: 'Hlc.RankCapacity.sendStep_ge_successor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms sendStep_ge_successor

/-- info: 'Hlc.RankCapacity.sendStep_eq_successor_of_mod_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sendStep_eq_successor_of_mod_ne_zero

/-- info: 'Hlc.RankCapacity.common_send_mod_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms common_send_mod_eq_zero

/-- info: 'Hlc.RankCapacity.receiveAuthors_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms receiveAuthors_succ

/-- info: 'Hlc.RankCapacity.receiveMany_append' does not depend on any axioms -/
#guard_msgs in
#print axioms receiveMany_append

/-- info: 'Hlc.RankCapacity.receiveStep_add_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms receiveStep_add_left

/-- info: 'Hlc.RankCapacity.receiveMany_translateRanks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms receiveMany_translateRanks

/-- info: 'Hlc.RankCapacity.receiveMany_authorPrefixes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms receiveMany_authorPrefixes

/-- info: 'Hlc.RankCapacity.receiveMany_prefixRanks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms receiveMany_prefixRanks

/-- info: 'Hlc.RankCapacity.receiveMany_ge_start_add_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms receiveMany_ge_start_add_length

/-- info: 'Hlc.RankCapacity.receiveMany_ge_length_add_max_of_head_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms receiveMany_ge_length_add_max_of_head_ge

/-- info: 'Hlc.RankCapacity.receiveMany_ge_length_add_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms receiveMany_ge_length_add_max

/-- info: 'Hlc.RankCapacity.receivePrefix_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms receivePrefix_succ

/-- info: 'Hlc.RankCapacity.receiveEndpoints_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms receiveEndpoints_succ

/-- info: 'Hlc.RankCapacity.fullDemand_le_receiveMany' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fullDemand_le_receiveMany

/-- info: 'Hlc.RankCapacity.endpointDemand_le_receiveMany' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endpointDemand_le_receiveMany

/-- info: 'Hlc.RankCapacity.fullDemand_attained' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fullDemand_attained

/-- info: 'Hlc.RankCapacity.receiveAuthors_eq_fullDemand_of_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms receiveAuthors_eq_fullDemand_of_pos

/-- info: 'Hlc.RankCapacity.endpointDemand_attained' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms endpointDemand_attained

/-- info: 'Hlc.RankCapacity.resetSpan_eq_ceilDiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms resetSpan_eq_ceilDiv

/-- info: 'Hlc.RankCapacity.demand_lt_iff_resetSpan_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms demand_lt_iff_resetSpan_le

/-- info: 'Hlc.RankCapacity.fullDemand_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fullDemand_lt_iff

/-- info: 'Hlc.RankCapacity.endpointDemand_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms endpointDemand_lt_iff

end Hlc.RankCapacity

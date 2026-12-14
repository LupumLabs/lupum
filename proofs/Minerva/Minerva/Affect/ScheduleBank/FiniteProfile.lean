import Minerva.Affect.ScheduleBank.Basic
import Mathlib.Data.Finset.Basic

/-! Finite release breakpoints decide all Nat queries of supplied banks. Ordered
value queries and support queries are separate observations. Neither determines
the original event list, internal source gates, or source occurrence identity. -/

namespace Minerva.Affect.ScheduleBank.Bank

universe u v

variable {A : Type u} {K : Type v}

/-- Zero and both release lists suffice. Sorting and deduplication are unnecessary. -/
def breaks (left right : Bank A) : List Nat :=
  0 :: List.map Event.release (left ++ right)

private def below : List Nat → Nat → Nat
  | [], _ => 0
  | release :: rest, endpoint =>
      if release ≤ endpoint then max release (below rest endpoint) else below rest endpoint

private theorem below_le (points : List Nat) (endpoint : Nat) : below points endpoint ≤ endpoint := by
  induction points with
  | nil => exact Nat.zero_le _
  | cons release rest ih =>
      simp only [below]
      split
      · exact Nat.max_le.mpr ⟨‹release ≤ endpoint›, ih⟩
      · exact ih

private theorem member_le_below (points : List Nat) (endpoint release : Nat)
    (retained : release ∈ points) (available : release ≤ endpoint) : release ≤ below points endpoint := by
  induction points with
  | nil => cases retained
  | cons current rest ih =>
      simp only [below]
      rcases List.mem_cons.mp retained with same | retained
      · subst current
        rw [if_pos available]
        exact Nat.le_max_left _ _
      · split
        · exact (ih retained).trans (Nat.le_max_right _ _)
        · exact ih retained

private theorem below_mem_or_zero (points : List Nat) (endpoint : Nat) :
    below points endpoint ∈ points ∨ below points endpoint = 0 := by
  induction points with
  | nil => exact Or.inr rfl
  | cons release rest ih =>
      simp only [below]
      split
      · by_cases greater : below rest endpoint ≤ release
        · rw [Nat.max_eq_left greater]
          exact Or.inl (List.mem_cons_self ..)
        · rw [Nat.max_eq_right (Nat.le_of_not_ge greater)]
          exact ih.imp_left (List.mem_cons_of_mem _)
      · exact ih.imp_left (List.mem_cons_of_mem _)

/-- The last available break, computed without a finite horizon. -/
def sample (left right : Bank A) (endpoint : Nat) : Nat := below (breaks left right) endpoint

theorem sample_le (left right : Bank A) (endpoint : Nat) : sample left right endpoint ≤ endpoint :=
  below_le _ _

theorem sample_mem (left right : Bank A) (endpoint : Nat) :
    sample left right endpoint ∈ breaks left right := by
  rcases below_mem_or_zero (breaks left right) endpoint with retained | zero
  · exact retained
  · change below (breaks left right) endpoint ∈ breaks left right
    rw [zero]
    exact List.mem_cons_self ..

private theorem release_le_sample (left right : Bank A) (endpoint : Nat)
    (event : Event A) (retained : event ∈ left ++ right) :
    event.release ≤ sample left right endpoint ↔ event.release ≤ endpoint := by
  constructor
  · exact fun available => available.trans (sample_le left right endpoint)
  · intro available
    exact member_le_below (breaks left right) endpoint event.release
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨event, retained, rfl⟩)) available

private theorem query_eq_of_releases (bank : Bank A) (first second : Nat)
    (same : ∀ event ∈ bank, event.release ≤ first ↔ event.release ≤ second) :
    bank.query first = bank.query second := by
  induction bank with
  | nil => rfl
  | cons event rest ih =>
      rw [query_cons, query_cons]
      have head := same event (List.mem_cons_self ..)
      have tail := ih (fun event retained => same event (List.mem_cons_of_mem _ retained))
      by_cases available : event.release ≤ first
      · rw [if_pos available, if_pos (head.mp available), tail]
      · rw [if_neg available, if_neg (fun h => available (head.mpr h)), tail]

theorem query_sample_left (left right : Bank A) (endpoint : Nat) :
    left.query (sample left right endpoint) = left.query endpoint :=
  query_eq_of_releases left _ _ fun event retained =>
    release_le_sample left right endpoint event (List.mem_append_left _ retained)

theorem query_sample_right (left right : Bank A) (endpoint : Nat) :
    right.query (sample left right endpoint) = right.query endpoint :=
  query_eq_of_releases right _ _ fun event retained =>
    release_le_sample left right endpoint event (List.mem_append_right _ retained)

/-- Equality of complete ordered value queries reduces to these finitely many endpoints. -/
theorem ordered_iff_breaks (left right : Bank A) :
    (∀ endpoint, left.query endpoint = right.query endpoint) ↔
      ∀ endpoint ∈ breaks left right, left.query endpoint = right.query endpoint := by
  constructor
  · exact fun same endpoint _ => same endpoint
  · intro same endpoint
    exact (query_sample_left left right endpoint).symm.trans
      ((same _ (sample_mem left right endpoint)).trans (query_sample_right left right endpoint))

/-- Support forgets order and multiplicity; it has its own complete finite criterion. -/
theorem support_iff_breaks [DecidableEq A] (left right : Bank A) :
    (∀ endpoint, (left.query endpoint).toFinset = (right.query endpoint).toFinset) ↔
      ∀ endpoint ∈ breaks left right,
        (left.query endpoint).toFinset = (right.query endpoint).toFinset := by
  constructor
  · exact fun same endpoint _ => same endpoint
  · intro same endpoint
    rw [← query_sample_left left right endpoint, ← query_sample_right left right endpoint]
    exact same _ (sample_mem left right endpoint)

/-- Compare complete encoded value lists at every finite breakpoint. -/
def checkOrderedBy [DecidableEq K] (encode : A → K) (left right : Bank A) : Bool :=
  (breaks left right).all fun endpoint =>
    decide ((left.query endpoint).map encode = (right.query endpoint).map encode)

/-- Compare encoded supports only. Supplied duplicate rows and different orders remain admissible. -/
def checkSupportBy [DecidableEq K] (encode : A → K) (left right : Bank A) : Bool :=
  (breaks left right).all fun endpoint =>
    decide (((left.query endpoint).map encode).toFinset = ((right.query endpoint).map encode).toFinset)

theorem checkOrderedBy_iff [DecidableEq K] (encode : A → K) (injective : Function.Injective encode)
    (left right : Bank A) :
    checkOrderedBy encode left right = true ↔ ∀ endpoint, left.query endpoint = right.query endpoint := by
  rw [ordered_iff_breaks]
  simp only [checkOrderedBy, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro accepted endpoint retained
    exact List.map_injective_iff.mpr injective (accepted endpoint retained)
  · intro same endpoint retained
    exact congrArg (List.map encode) (same endpoint retained)

private theorem encoded_support_iff [DecidableEq A] [DecidableEq K]
    (encode : A → K) (injective : Function.Injective encode) (left right : List A) :
    (left.map encode).toFinset = (right.map encode).toFinset ↔ left.toFinset = right.toFinset := by
  constructor
  · intro same
    apply List.toFinset.ext
    intro value
    constructor
    · intro retained
      have encoded : encode value ∈ (left.map encode).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨value, retained, rfl⟩)
      rw [same] at encoded
      obtain ⟨other, inside, equal⟩ := List.mem_map.mp (List.mem_toFinset.mp encoded)
      exact injective equal ▸ inside
    · intro retained
      have encoded : encode value ∈ (right.map encode).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨value, retained, rfl⟩)
      rw [← same] at encoded
      obtain ⟨other, inside, equal⟩ := List.mem_map.mp (List.mem_toFinset.mp encoded)
      exact injective equal ▸ inside
  · intro same
    apply List.toFinset.ext
    intro encoded
    constructor
    · intro retained
      obtain ⟨original, member, key⟩ := List.mem_map.mp retained
      exact List.mem_map.mpr ⟨original, (List.toFinset.ext_iff.mp same original).mp member, key⟩
    · intro retained
      obtain ⟨original, member, key⟩ := List.mem_map.mp retained
      exact List.mem_map.mpr ⟨original, (List.toFinset.ext_iff.mp same original).mpr member, key⟩

theorem checkSupportBy_iff [DecidableEq A] [DecidableEq K]
    (encode : A → K) (injective : Function.Injective encode) (left right : Bank A) :
    checkSupportBy encode left right = true ↔
      ∀ endpoint, (left.query endpoint).toFinset = (right.query endpoint).toFinset := by
  rw [support_iff_breaks]
  simp only [checkSupportBy, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro accepted endpoint retained
    exact (encoded_support_iff encode injective _ _).mp (accepted endpoint retained)
  · intro same endpoint retained
    exact (encoded_support_iff encode injective _ _).mpr (same endpoint retained)

end Minerva.Affect.ScheduleBank.Bank

/-- info: 'Minerva.Affect.ScheduleBank.Bank.breaks' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.breaks

/-- info: 'Minerva.Affect.ScheduleBank.Bank.sample' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.sample

/-- info: 'Minerva.Affect.ScheduleBank.Bank.sample_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.sample_le

/-- info: 'Minerva.Affect.ScheduleBank.Bank.sample_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.sample_mem

/-- info: 'Minerva.Affect.ScheduleBank.Bank.query_sample_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.query_sample_left

/-- info: 'Minerva.Affect.ScheduleBank.Bank.query_sample_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.query_sample_right

/-- info: 'Minerva.Affect.ScheduleBank.Bank.ordered_iff_breaks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.ordered_iff_breaks

/-- info: 'Minerva.Affect.ScheduleBank.Bank.support_iff_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.support_iff_breaks

/-- info: 'Minerva.Affect.ScheduleBank.Bank.checkOrderedBy' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.checkOrderedBy

/-- info: 'Minerva.Affect.ScheduleBank.Bank.checkSupportBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.checkSupportBy

/-- info: 'Minerva.Affect.ScheduleBank.Bank.checkOrderedBy_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.checkOrderedBy_iff

/-- info: 'Minerva.Affect.ScheduleBank.Bank.checkSupportBy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.checkSupportBy_iff

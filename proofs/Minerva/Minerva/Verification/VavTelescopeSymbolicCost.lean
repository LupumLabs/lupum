import Init.Data.List.Nat.TakeDrop

/-! Exact first refusals on a finite, already instantiated telescope route.
Each candidate and its ordered field charges are fixed before querying a cap. -/

namespace Minerva.Verification.VavTelescopeSymbolicCost

structure Operation (Label Map : Type) where
  label : Label
  candidate : Map
  charges : List Nat
  deriving DecidableEq, Repr

inductive FieldResult where
  | paid (remaining : Nat)
  | refused (field demand forecast : Nat)
  deriving DecidableEq, Repr

/-- The concrete field scan spends a temporary balance. Every field advances the ordinal. -/
def scanFields : List Nat → Nat → Nat → FieldResult
  | [], _, remaining => .paid remaining
  | demand :: rest, field, remaining =>
    if remaining < demand then .refused field demand remaining
    else scanFields rest (field + 1) (remaining - demand)

theorem scanFields_paid_iff (charges : List Nat) (start allowance remaining : Nat) :
    scanFields charges start allowance = .paid remaining ↔ charges.sum + remaining = allowance := by
  induction charges generalizing start allowance with
  | nil => simp [scanFields, eq_comm]
  | cons q rest ih =>
    by_cases short : allowance < q
    · simp [scanFields, short]
      omega
    · rw [scanFields, if_neg short, ih, List.sum_cons]
      omega

private theorem scanFields_refused_offset (charges : List Nat) (start allowance field q f : Nat) :
    scanFields charges start allowance = .refused field q f ↔
      ∃ (i : Nat) (inside : i < charges.length), field = start + i ∧
        (charges.take i).sum + f = allowance ∧ q = charges[i] ∧ f < q := by
  induction charges generalizing start allowance with
  | nil => simp [scanFields]
  | cons head tail ih =>
    by_cases short : allowance < head
    · rw [scanFields, if_pos short]
      constructor
      · intro h
        cases h
        exact ⟨0, by simp, by simp, by simp, rfl, short⟩
      · rintro ⟨i, inside, location, balance, demand, denied⟩
        cases i with
        | zero =>
          simp only [Nat.add_zero, List.take_zero, List.sum_nil, Nat.zero_add,
            List.getElem_cons_zero] at location balance demand
          subst field
          subst allowance
          subst q
          rfl
        | succ i =>
          simp only [List.take_succ_cons, List.sum_cons] at balance
          omega
    · rw [scanFields, if_neg short, ih]
      constructor
      · rintro ⟨i, inside, location, balance, demand, denied⟩
        refine ⟨i + 1, by simpa using inside, by omega, ?_, demand, denied⟩
        simp only [List.take_succ_cons, List.sum_cons]
        omega
      · rintro ⟨i, inside, location, balance, demand, denied⟩
        cases i with
        | zero =>
          simp only [List.take_zero, List.sum_nil, Nat.zero_add] at balance
          simp only [List.getElem_cons_zero] at demand
          omega
        | succ i =>
          refine ⟨i, by simpa using inside, by omega, ?_, demand, denied⟩
          simp only [List.take_succ_cons, List.sum_cons] at balance
          omega

/-- The refusal witness has the same prefix conservation data as Vav's spending relation. -/
theorem scanFields_refused_iff (charges : List Nat) (allowance field q f : Nat) :
    scanFields charges 0 allowance = .refused field q f ↔
      ∃ inside : field < charges.length, (charges.take field).sum + f = allowance ∧
        q = charges[field] ∧ f < q := by
  rw [scanFields_refused_offset]
  simp only [Nat.zero_add]
  constructor
  · rintro ⟨i, inside, rfl, rest⟩
    exact ⟨inside, rest⟩
  · rintro ⟨inside, rest⟩
    exact ⟨field, inside, rfl, rest⟩

private theorem exceeds_of_refused (charges : List Nat) (cap field q f : Nat)
    (refused : scanFields charges 0 cap = .refused field q f) : cap < charges.sum := by
  by_cases enough : charges.sum ≤ cap
  · have paid := (scanFields_paid_iff charges 0 cap (cap - charges.sum)).mpr (by omega)
    simp [refused] at paid
  · omega

structure Commit (Label Map : Type) where
  label : Label
  candidate : Map
  debit : Nat
  remaining : Nat
  deriving DecidableEq, Repr

inductive Outcome (Label Map : Type) where
  | complete (current : Map) (remaining : Nat)
  | refused (label : Label) (field demand forecast : Nat) (retained : Map) (entry : Nat)
  deriving DecidableEq, Repr

structure Observation (Label Map : Type) where
  commits : List (Commit Label Map)
  outcome : Outcome Label Map
  deriving DecidableEq, Repr

variable {Label Map : Type}

def Observation.withCommits (events : List (Commit Label Map)) (result : Observation Label Map) :
    Observation Label Map := ⟨events ++ result.commits, result.outcome⟩

def Observation.prepend (event : Commit Label Map) (result : Observation Label Map) :
    Observation Label Map := ⟨event :: result.commits, result.outcome⟩

/-- Complete operations publish in order. A failed operation keeps its entry cut. -/
def scan : List (Operation Label Map) → Map → Nat → Observation Label Map
  | [], before, allowance => ⟨[], .complete before allowance⟩
  | op :: rest, before, allowance =>
    match scanFields op.charges 0 allowance with
    | .paid remaining =>
      Observation.prepend ⟨op.label, op.candidate, allowance - remaining, remaining⟩
        (scan rest op.candidate remaining)
    | .refused field demand forecast =>
      ⟨[], .refused op.label field demand forecast before allowance⟩

/-- A half-open refusal interval and the map retained at its checkpoint. -/
structure Cell (Label Map : Type) where
  label : Label
  field : Nat
  demand : Nat
  retained : Map
  committed : Nat
  within : Nat
  deriving DecidableEq, Repr

def Cell.Contains (cell : Cell Label Map) (cap : Nat) : Prop :=
  cell.committed + cell.within ≤ cap ∧ cap < cell.committed + cell.within + cell.demand

theorem cell_nonempty_iff (cell : Cell Label Map) :
    (∃ cap, cell.Contains cap) ↔ 0 < cell.demand := by
  constructor
  · rintro ⟨cap, low, high⟩
    omega
  · intro positive
    exact ⟨cell.committed + cell.within, Nat.le_refl _, by omega⟩

instance (cell : Cell Label Map) (cap : Nat) : Decidable (cell.Contains cap) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The compiled route records every field and every publication boundary, independent of cap. -/
inductive ThresholdMap (Label Map : Type) where
  | done (current : Map) (total : Nat)
  | field (cell : Cell Label Map) (next : ThresholdMap Label Map)
  | commit (label : Label) (candidate : Map) (debit through : Nat) (next : ThresholdMap Label Map)
  deriving Repr

private def indexFields (op : Operation Label Map) (before : Map) (committed : Nat)
    (next : ThresholdMap Label Map) : List Nat → Nat → Nat → ThresholdMap Label Map
  | [], _, _ => next
  | q :: rest, field, within =>
    .field ⟨op.label, field, q, before, committed, within⟩
      (indexFields op before committed next rest (field + 1) (within + q))

/-- Build absolute thresholds in unbounded natural arithmetic. -/
def compile : List (Operation Label Map) → Map → Nat → ThresholdMap Label Map
  | [], before, committed => .done before committed
  | op :: rest, before, committed =>
    let debit := op.charges.sum
    indexFields op before committed
      (.commit op.label op.candidate debit (committed + debit)
        (compile rest op.candidate (committed + debit))) op.charges 0 0

def ThresholdMap.query (cap : Nat) : ThresholdMap Label Map → Observation Label Map
  | .done current total => ⟨[], .complete current (cap - total)⟩
  | .field cell next =>
    if cell.Contains cap then
      ⟨[], .refused cell.label cell.field cell.demand (cap - cell.committed - cell.within)
        cell.retained (cap - cell.committed)⟩
    else next.query cap
  | .commit label candidate debit through next =>
    Observation.prepend ⟨label, candidate, debit, cap - through⟩ (next.query cap)

def predict (route : List (Operation Label Map)) (before : Map) (cap : Nat) :
    Observation Label Map := (compile route before 0).query cap

private theorem query_indexFields (op : Operation Label Map) (before : Map) (committed cap : Nat)
    (next : ThresholdMap Label Map) (charges : List Nat) (field within : Nat)
    (reached : committed + within ≤ cap) :
    (indexFields op before committed next charges field within).query cap =
      match scanFields charges field (cap - committed - within) with
      | .paid _ => next.query cap
      | .refused j q f => ⟨[], .refused op.label j q f before (cap - committed)⟩ := by
  induction charges generalizing field within with
  | nil => rfl
  | cons q rest ih =>
    by_cases short : cap < committed + within + q
    · have denied : cap - committed - within < q := by omega
      simp [indexFields, ThresholdMap.query, Cell.Contains, reached, short, scanFields, denied]
    · have fits : ¬cap - committed - within < q := by omega
      simp only [indexFields, ThresholdMap.query, Cell.Contains, reached, short, and_false, if_false,
        scanFields, fits]
      rw [ih (field + 1) (within + q) (by omega)]
      simp only [Nat.sub_add_eq]

/-- A compiled suffix uses the global cap and an affordable committed prefix. -/
theorem query_compile (route : List (Operation Label Map)) (before : Map) (committed cap : Nat)
    (reached : committed ≤ cap) :
    (compile route before committed).query cap = scan route before (cap - committed) := by
  induction route generalizing before committed with
  | nil => rfl
  | cons op rest ih =>
    rw [compile, query_indexFields op before committed cap _ _ 0 0 (by omega), Nat.sub_zero, scan]
    cases checked : scanFields op.charges 0 (cap - committed) with
    | refused field demand forecast => rfl
    | paid remaining =>
      have paid := (scanFields_paid_iff _ _ _ _).mp checked
      have through : committed + op.charges.sum ≤ cap := by omega
      have residual : cap - (committed + op.charges.sum) = remaining := by omega
      have debit : cap - committed - remaining = op.charges.sum := by omega
      simp only [ThresholdMap.query, ih _ _ through, residual, debit]

/-- Absolute interval lookup and the decreasing-balance scan return the same full observation. -/
theorem predict_eq_scan (route : List (Operation Label Map)) (before : Map) (cap : Nat) :
    predict route before cap = scan route before cap := by
  simpa [predict] using query_compile route before 0 cap (Nat.zero_le _)

def routeCost : List (Operation Label Map) → Nat
  | [] => 0
  | op :: rest => op.charges.sum + routeCost rest

/-- Membership in the numerical cell of a flattened field, with zero fields still numbered. -/
def FieldInterval (charges : List Nat) (cap field : Nat) : Prop :=
  ∃ inside : field < charges.length,
    (charges.take field).sum ≤ cap ∧ cap < (charges.take field).sum + charges[field]

private theorem fieldInterval_iff (charges : List Nat) (cap field : Nat) :
    FieldInterval charges cap field ↔ ∃ q f, scanFields charges 0 cap = .refused field q f := by
  constructor
  · rintro ⟨inside, low, high⟩
    refine ⟨charges[field], cap - (charges.take field).sum, (scanFields_refused_iff ..).mpr ?_⟩
    exact ⟨inside, by omega, rfl, by omega⟩
  · rintro ⟨q, f, refused⟩
    obtain ⟨inside, conserved, actual, short⟩ := (scanFields_refused_iff ..).mp refused
    exact ⟨inside, by omega, by omega⟩

/-- Below the completion ray exactly one flattened field interval contains the cap. -/
theorem numerical_partition (route : List (Operation Label Map)) (cap : Nat) :
    cap < routeCost route ↔
      ∃ field, ∀ j, FieldInterval (route.flatMap (·.charges)) cap j ↔ j = field := by
  have cost : (route.flatMap (·.charges)).sum = routeCost route := by
    induction route with
    | nil => rfl
    | cons op rest ih => simp [routeCost, ih]
  rw [← cost]
  generalize route.flatMap (·.charges) = charges
  constructor
  · intro short
    cases checked : scanFields charges 0 cap with
    | paid remaining =>
      have paid := (scanFields_paid_iff ..).mp checked
      omega
    | refused field q f =>
      refine ⟨field, fun j => ?_⟩
      rw [fieldInterval_iff]
      constructor
      · rintro ⟨_, _, hit⟩
        rw [checked] at hit
        exact (FieldResult.refused.inj hit).1.symm
      · rintro rfl
        exact ⟨q, f, checked⟩
  · rintro ⟨field, unique⟩
    obtain ⟨q, f, refused⟩ := (fieldInterval_iff ..).mp ((unique field).mpr rfl)
    exact exceeds_of_refused _ _ _ _ _ refused

def finalMap : List (Operation Label Map) → Map → Map
  | [], before => before
  | op :: rest, _ => finalMap rest op.candidate

/-- The ordered trace schema instantiated at a cap that afforded the prefix. -/
def commitTrace : List (Operation Label Map) → Nat → List (Commit Label Map)
  | [], _ => []
  | op :: rest, cap =>
    let remaining := cap - op.charges.sum
    ⟨op.label, op.candidate, op.charges.sum, remaining⟩ :: commitTrace rest remaining

private theorem prepend_inj (event : Commit Label Map) (left right : Observation Label Map) :
    Observation.prepend event left = Observation.prepend event right ↔ left = right := by
  cases left
  cases right
  simp [Observation.prepend]

private theorem withCommits_cons (event : Commit Label Map) (events : List (Commit Label Map))
    (result : Observation Label Map) :
    result.withCommits (event :: events) = Observation.prepend event (result.withCommits events) := rfl

private theorem scan_append_iff (prior rest : List (Operation Label Map)) (before : Map)
    (cap : Nat) (tailResult : Observation Label Map) :
    scan (prior ++ rest) before cap = tailResult.withCommits (commitTrace prior cap) ↔
      routeCost prior ≤ cap ∧
      scan rest (finalMap prior before) (cap - routeCost prior) = tailResult := by
  induction prior generalizing before cap with
  | nil => simp [routeCost, finalMap, commitTrace, Observation.withCommits]
  | cons op prior ih =>
    simp only [List.cons_append, routeCost, finalMap, commitTrace, scan, withCommits_cons]
    cases checked : scanFields op.charges 0 cap with
    | paid remaining =>
      have paid := (scanFields_paid_iff _ _ _ _).mp checked
      have residual : cap - op.charges.sum = remaining := by omega
      have debit : cap - remaining = op.charges.sum := by omega
      have afterPrior : cap - (op.charges.sum + routeCost prior) = remaining - routeCost prior := by
        omega
      simp only [debit, residual, afterPrior, prepend_inj, ih]
      exact and_congr_left fun _ => by omega
    | refused field q f =>
      have tooMuch := exceeds_of_refused _ _ _ _ _ checked
      have outside : ¬op.charges.sum + routeCost prior ≤ cap := by omega
      simp [outside, Observation.prepend]

/-- Rebase a reached suffix at its entry balance. The converse recovers prefix affordability
from the observed ordered commits, so an unaffordable prefix cannot be skipped. -/
theorem predict_append_iff (prior rest : List (Operation Label Map)) (before : Map)
    (cap : Nat) (tailResult : Observation Label Map) :
    predict (prior ++ rest) before cap = tailResult.withCommits (commitTrace prior cap) ↔
      routeCost prior ≤ cap ∧
      predict rest (finalMap prior before) (cap - routeCost prior) = tailResult := by
  simpa only [predict_eq_scan] using scan_append_iff prior rest before cap tailResult

theorem predict_rebase (prior rest : List (Operation Label Map)) (before : Map) (cap : Nat)
    (reached : routeCost prior ≤ cap) :
    predict (prior ++ rest) before cap =
      (predict rest (finalMap prior before) (cap - routeCost prior)).withCommits (commitTrace prior cap) :=
  (predict_append_iff _ _ _ _ _).mpr ⟨reached, rfl⟩

private theorem scan_head_refused_iff (op : Operation Label Map) (rest : List (Operation Label Map))
    (before : Map) (cap field q f : Nat) :
    scan (op :: rest) before cap = ⟨[], .refused op.label field q f before cap⟩ ↔
      scanFields op.charges 0 cap = .refused field q f := by
  cases checked : scanFields op.charges 0 cap with
  | paid remaining => simp [scan, checked, Observation.prepend]
  | refused j demand forecast => simp [scan, checked]

/-- The exact interval for one field occurrence. A preceding operation may have the same label.
Its commit is still visible in the prefix. -/
theorem predict_refusal_at_iff (prior : List (Operation Label Map)) (op : Operation Label Map)
    (rest : List (Operation Label Map)) (before : Map) (cap field : Nat)
    (inside : field < op.charges.length) :
    let p := routeCost prior
    let s := (op.charges.take field).sum
    let q := op.charges[field]
    predict (prior ++ op :: rest) before cap =
      ⟨commitTrace prior cap, .refused op.label field q (cap - p - s)
        (finalMap prior before) (cap - p)⟩ ↔
      p + s ≤ cap ∧ cap < p + s + q := by
  dsimp only
  have split := predict_append_iff prior (op :: rest) before cap
    ⟨[], .refused op.label field op.charges[field] (cap - routeCost prior - (op.charges.take field).sum)
      (finalMap prior before) (cap - routeCost prior)⟩
  simp only [Observation.withCommits, List.append_nil] at split
  rw [split, predict_eq_scan, scan_head_refused_iff, scanFields_refused_iff]
  constructor
  · rintro ⟨reached, _, conserved, _, short⟩
    omega
  · rintro ⟨low, high⟩
    exact ⟨by omega, inside, by omega, rfl, by omega⟩

/-- The completion ray includes its lower endpoint, with all zero-charge commits present. -/
theorem predict_complete_iff (route : List (Operation Label Map)) (before : Map) (cap : Nat) :
    predict route before cap =
      ⟨commitTrace route cap, .complete (finalMap route before) (cap - routeCost route)⟩ ↔
      routeCost route ≤ cap := by
  simpa [Observation.withCommits, predict_eq_scan, scan] using
    predict_append_iff route [] before cap
      ⟨[], .complete (finalMap route before) (cap - routeCost route)⟩

/-- Forgetting the final map, balance, and trace leaves the scalar affordability test. -/
theorem completes_iff (route : List (Operation Label Map)) (before : Map) (cap : Nat) :
    (∃ current remaining, (predict route before cap).outcome = .complete current remaining) ↔
      routeCost route ≤ cap := by
  rw [predict_eq_scan]
  induction route generalizing before cap with
  | nil => simp [scan, routeCost]
  | cons op rest ih =>
    cases checked : scanFields op.charges 0 cap with
    | paid remaining =>
      have paid := (scanFields_paid_iff _ _ _ _).mp checked
      simp only [scan, checked, Observation.prepend, ih, routeCost]
      omega
    | refused field q f =>
      have tooMuch := exceeds_of_refused _ _ _ _ _ checked
      simp [scan, checked, routeCost]
      omega

end Minerva.Verification.VavTelescopeSymbolicCost

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCost.scanFields_paid_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCost.scanFields_paid_iff

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCost.scanFields_refused_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCost.scanFields_refused_iff

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCost.cell_nonempty_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCost.cell_nonempty_iff

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCost.query_compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCost.query_compile

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCost.predict_eq_scan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCost.predict_eq_scan

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCost.numerical_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCost.numerical_partition

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCost.predict_append_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCost.predict_append_iff

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCost.predict_rebase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCost.predict_rebase

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCost.predict_refusal_at_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCost.predict_refusal_at_iff

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCost.predict_complete_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCost.predict_complete_iff

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCost.completes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCost.completes_iff

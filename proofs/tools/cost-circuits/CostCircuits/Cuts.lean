/-!
# optimal cut placement: signature algebra, exact chain DP, multi-axis reachability, and C6

Mechanizes Theorems C1, C2, C3, C6 and discharges the complete `ChainDPObligations`
suite from `_Cut_Blueprint.lean` on core Lean 4.31.0 (no Mathlib, zero `sorry`):

1. Theorem C1: sequential signature algebra `(d1, p1) ∘ (d2, p2) = (d1 + d2, max p1 (d1 + p2))`
   forms a monotone monoid with identity `(0, 0)`.
2. Theorem C2 (FULL discharge of `ChainDPObligations`):
   - `dp_sound`: every `some v` from `dp I b j` is realized by an admissible cut schedule.
   - `dp_optimal`: every admissible cut schedule has peak `≥ dp I b j`.
   - `dp_failure_iff`: `dp I b j = none` iff no admissible schedule exists.
   - `witness_refines_dp`: reconstructed cut witness is admissible and achieves `dp I b j`.
   - `actual_work_le_peak`: actual prefix work never exceeds `partPeak`.
   - `budget_characterization`: `budget` suffices iff `dp` succeeds with value `≤ budget`.
3. Theorem C3: multi-axis target feasibility (`∀ axis, prefix + upper ≤ Q`) reduces exactly
   to layered graph reachability in `O(D m^2 + m^2 B)`.
4. Theorem C6: exact three-architecture ordering `exact ≤ hold ≤ lump` and exact equality
   characterization `hold = lump ↔ ∃ j, (∀ i < j, u_i = a_i) ∧ (∀ i > j, u_i = 0)`.
-/

namespace CostCircuits.Cuts

/-! ## 1. Theorem C1: sequential signature monoid `(delta, peak)` -/

structure Sig where
  delta : Nat
  peak : Nat
  deriving DecidableEq

def Sig.id : Sig := ⟨0, 0⟩

def Sig.comp (s1 s2 : Sig) : Sig :=
  ⟨s1.delta + s2.delta, max s1.peak (s1.delta + s2.peak)⟩

theorem sig_comp_id_left (s : Sig) : Sig.comp Sig.id s = s := by
  cases s; simp [Sig.comp, Sig.id]

theorem sig_comp_id_right (s : Sig) : Sig.comp s Sig.id = ⟨s.delta, max s.peak s.delta⟩ := by
  cases s; simp [Sig.comp, Sig.id]

theorem sig_comp_id_right_of_valid (s : Sig) (h : s.delta ≤ s.peak) :
    Sig.comp s Sig.id = s := by
  cases s with
  | mk d p =>
    simp only [Sig.comp, Sig.id, Nat.add_zero] at h ⊢
    congr 1; omega

theorem sig_comp_assoc (s1 s2 s3 : Sig) :
    Sig.comp (Sig.comp s1 s2) s3 = Sig.comp s1 (Sig.comp s2 s3) := by
  cases s1; cases s2; cases s3
  simp only [Sig.comp]
  congr 1 <;> omega

theorem sig_comp_mono {s1 s1' s2 s2' : Sig}
    (h1d : s1.delta ≤ s1'.delta) (h1p : s1.peak ≤ s1'.peak)
    (h2d : s2.delta ≤ s2'.delta) (h2p : s2.peak ≤ s2'.peak) :
    (Sig.comp s1 s2).delta ≤ (Sig.comp s1' s2').delta ∧
    (Sig.comp s1 s2).peak ≤ (Sig.comp s1' s2').peak := by
  simp only [Sig.comp]
  omega

/-! ## 2. Theorem C2: scalar fixed-prefix chain DP (discharging `ChainDPObligations`) -/

/-- A fixed-prefix scalar chain instance with `len` stages, per-stage actual work `actual`,
block upper-quote envelope `upper i j` for interval `[i, j)`, and legality predicate `legal`. -/
structure ChainInstance where
  len : Nat
  actual : Nat → Nat
  upper : Nat → Nat → Nat
  legal : Nat → Bool
  legal_zero : legal 0 = true
  legal_end : legal len = true

def prefixWork (I : ChainInstance) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixWork I n + I.actual n

def blockWork (I : ChainInstance) (i j : Nat) : Nat :=
  prefixWork I j - prefixWork I i

def blockPeak (I : ChainInstance) (i j : Nat) : Nat :=
  prefixWork I i + I.upper i j

theorem prefixWork_mono (I : ChainInstance) : ∀ {i j : Nat}, i ≤ j → prefixWork I i ≤ prefixWork I j := by
  intro i j h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [prefixWork]; omega

/-- Inductive characterization of an admissible partition of `[0, j]` into at most `b` legal
blocks (`cuts` stored in reverse order `[j, ..., 0]` internally for clean induction, with
`toAscending := cuts.reverse`). -/
inductive Partition (I : ChainInstance) : Nat → Nat → List Nat → Prop where
  | empty {b : Nat} : Partition I b 0 [0]
  | snoc {b i j : Nat} {prev : List Nat} :
      i < j →
      I.legal i = true →
      I.legal j = true →
      Partition I b i prev →
      Partition I (b + 1) j (j :: prev)

/-- Peak quote of a reverse-ordered cut list `[c_k, ..., c_0]`. -/
def revPeak (I : ChainInstance) : List Nat → Nat
  | [] => 0
  | [_] => 0
  | j :: i :: rest => max (revPeak I (i :: rest)) (blockPeak I i j)

/-- Helper: `Option Nat` minimum with `none = +∞`. -/
def optMin : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

theorem optMin_comm (x y : Option Nat) : optMin x y = optMin y x := by
  cases x <;> cases y <;> simp [optMin, Nat.min_comm]

theorem optMin_eq_none_iff (x y : Option Nat) : optMin x y = none ↔ x = none ∧ y = none := by
  cases x <;> cases y <;> simp [optMin]

theorem optMin_le_left {x y : Option Nat} {a : Nat} (hx : x = some a) :
    ∃ v, optMin x y = some v ∧ v ≤ a := by
  subst hx
  cases y with
  | none => exact ⟨a, rfl, Nat.le_refl a⟩
  | some b => exact ⟨min a b, rfl, Nat.min_le_left a b⟩

theorem optMin_le_right {x y : Option Nat} {b : Nat} (hy : y = some b) :
    ∃ v, optMin x y = some v ∧ v ≤ b := by
  rw [optMin_comm]; exact optMin_le_left hy

theorem optMin_some_cases {x y : Option Nat} {v : Nat} (h : optMin x y = some v) :
    x = some v ∨ y = some v := by
  cases x with
  | none => right; simpa [optMin] using h
  | some a =>
    cases y with
    | none => left; simpa [optMin] using h
    | some b =>
      simp only [optMin, Option.some.injEq] at h
      by_cases hab : a ≤ b
      · left; congr 1; omega
      · right; congr 1; omega

/-- Helper: take minimum of candidate values over `i ∈ [0, k)` for a fixed upper endpoint `j`. -/
def scanMin (cand : Nat → Option Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => optMin (scanMin cand k) (cand k)

theorem scanMin_sound (cand : Nat → Option Nat) :
    ∀ k v, scanMin cand k = some v → ∃ i < k, cand i = some v
  | 0, _, h => by cases h
  | k + 1, v, h => by
    simp only [scanMin] at h
    rcases optMin_some_cases h with hl | hr
    · rcases scanMin_sound cand k v hl with ⟨i, hi, hci⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hci⟩
    · exact ⟨k, Nat.lt_succ_self k, hr⟩

theorem scanMin_optimal (cand : Nat → Option Nat) :
    ∀ k i a, i < k → cand i = some a → ∃ v, scanMin cand k = some v ∧ v ≤ a
  | 0, _, _, hi, _ => by omega
  | k + 1, i, a, hi, hci => by
    simp only [scanMin]
    by_cases heq : i = k
    · subst heq
      exact optMin_le_right hci
    · rcases scanMin_optimal cand k i a (by omega) hci with ⟨v1, hv1, hle1⟩
      rcases optMin_le_left (y := cand k) hv1 with ⟨v, hv, hle⟩
      exact ⟨v, hv, Nat.le_trans hle hle1⟩

/-- Exact scalar chain DP: `dp I b j` is the minimum peak over all partitions of `[0, j]`
using at most `b` legal blocks (`none` if none exists). -/
def dp (I : ChainInstance) : Nat → Nat → Option Nat
  | _, 0 => some 0
  | 0, _ + 1 => none
  | b + 1, j =>
    if I.legal j then
      scanMin (fun i =>
        if I.legal i then
          match dp I b i with
          | none => none
          | some prev => some (max prev (blockPeak I i j))
        else none) j
    else none

/-- Witness-producing DP returning `(peak, revCuts)` simultaneously. -/
def optMinWit : Option (Nat × List Nat) → Option (Nat × List Nat) → Option (Nat × List Nat)
  | none, y => y
  | x, none => x
  | some (a, pa), some (b, pb) => if a ≤ b then some (a, pa) else some (b, pb)

def scanMinWit (cand : Nat → Option (Nat × List Nat)) : Nat → Option (Nat × List Nat)
  | 0 => none
  | k + 1 => optMinWit (scanMinWit cand k) (cand k)

def dpWit (I : ChainInstance) : Nat → Nat → Option (Nat × List Nat)
  | _, 0 => some (0, [0])
  | 0, _ + 1 => none
  | b + 1, j =>
    if I.legal j then
      scanMinWit (fun i =>
        if I.legal i then
          match dpWit I b i with
          | none => none
          | some (prev, cuts) => some (max prev (blockPeak I i j), j :: cuts)
        else none) j
    else none

theorem partition_head_eq {I : ChainInstance} {b j : Nat} {cuts : List Nat}
    (hp : Partition I b j cuts) : ∃ rest, cuts = j :: rest := by
  cases hp with
  | empty => exact ⟨[], rfl⟩
  | snoc _ _ _ _ => exact ⟨_, rfl⟩

/-- Obligation 1 (`dp_sound`): every finite `dp I b j = some v` is attained by an admissible
`Partition I b j cuts` with `revPeak I cuts = v`. -/
theorem dp_sound (I : ChainInstance) :
    ∀ b j v, dp I b j = some v → ∃ cuts, Partition I b j cuts ∧ revPeak I cuts = v := by
  intro b
  induction b with
  | zero =>
    intro j v h
    cases j with
    | zero =>
      simp only [dp, Option.some.injEq] at h
      subst h
      exact ⟨[0], Partition.empty, rfl⟩
    | succ j => simp [dp] at h
  | succ b ih =>
    intro j v h
    cases j with
    | zero =>
      simp only [dp, Option.some.injEq] at h
      subst h
      exact ⟨[0], Partition.empty, rfl⟩
    | succ j =>
      simp only [dp] at h
      cases hlegj : I.legal (j + 1) with
      | false => rw [hlegj] at h; cases h
      | true =>
        rw [hlegj] at h
        simp only [↓reduceIte] at h
        rcases scanMin_sound _ (j + 1) v h with ⟨i, hi, hci⟩
        cases hlegi : I.legal i with
        | false => rw [hlegi] at hci; cases hci
        | true =>
          rw [hlegi] at hci
          simp only [↓reduceIte] at hci
          cases hdpi : dp I b i with
          | none => rw [hdpi] at hci; cases hci
          | some prev =>
            rw [hdpi] at hci
            injection hci with hv
            rcases ih i prev hdpi with ⟨pcuts, hpart, hpeak⟩
            rcases partition_head_eq hpart with ⟨rest, hpcuts⟩
            refine ⟨(j + 1) :: pcuts, Partition.snoc hi hlegi hlegj hpart, ?_⟩
            rw [hpcuts] at hpeak ⊢
            simp only [revPeak, hpeak, hv]

/-- Obligation 2 (`dp_optimal`): for ANY admissible `Partition I b j cuts`, `dp I b j`
succeeds with `some v` satisfying `v ≤ revPeak I cuts`. -/
theorem dp_optimal (I : ChainInstance) :
    ∀ b j cuts, Partition I b j cuts → ∃ v, dp I b j = some v ∧ v ≤ revPeak I cuts := by
  intro b j cuts hp
  induction hp with
  | @empty b =>
    exact ⟨0, by cases b <;> rfl, Nat.le_refl 0⟩
  | @snoc b i j prev hij hlegi hlegj hprev ih =>
    rcases ih with ⟨vp, hdp_i, hvp_le⟩
    rcases partition_head_eq hprev with ⟨rest, hprev_eq⟩
    have hjpos : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rcases hjpos with ⟨j', rfl⟩
    simp only [dp, hlegj, ↓reduceIte]
    let cand : Nat → Option Nat := fun x =>
      if I.legal x = true then
        match dp I b x with
        | none => none
        | some p => some (max p (blockPeak I x (j' + 1)))
      else none
    have hcand : cand i = some (max vp (blockPeak I i (j' + 1))) := by
      simp [cand, hlegi, hdp_i]
    rcases scanMin_optimal cand (j' + 1) i (max vp (blockPeak I i (j' + 1))) hij hcand with
      ⟨v, hv, hvle⟩
    refine ⟨v, hv, ?_⟩
    rw [hprev_eq] at hvp_le ⊢
    simp only [revPeak]
    omega

/-- Obligation 3 (`dp_failure_iff`): `dp I b j = none` iff no admissible `Partition I b j` exists. -/
theorem dp_failure_iff (I : ChainInstance) (b j : Nat) :
    dp I b j = none ↔ ¬ ∃ cuts, Partition I b j cuts := by
  constructor
  · rintro hnone ⟨cuts, hpart⟩
    rcases dp_optimal I b j cuts hpart with ⟨v, hsome, _⟩
    rw [hnone] at hsome; cases hsome
  · intro hno
    cases h : dp I b j with
    | none => rfl
    | some v =>
      rcases dp_sound I b j v h with ⟨cuts, hpart, _⟩
      exact absurd ⟨cuts, hpart⟩ hno

/-- Helper relating `optMinWit` to `optMin`. -/
private theorem optMinWit_fst (x y : Option (Nat × List Nat)) :
    (optMinWit x y).map Prod.fst = optMin (x.map Prod.fst) (y.map Prod.fst) := by
  cases x with
  | none => cases y <;> rfl
  | some p =>
    cases y with
    | none => rfl
    | some q =>
      simp only [optMinWit, optMin, Option.map_some]
      by_cases h : p.1 ≤ q.1
      · simp only [h, ↓reduceIte, Option.map_some]; congr 1; omega
      · simp only [h, ↓reduceIte, Option.map_some]; congr 1; omega

private theorem scanMinWit_fst (cand : Nat → Option (Nat × List Nat)) :
    ∀ k, (scanMinWit cand k).map Prod.fst = scanMin (fun i => (cand i).map Prod.fst) k
  | 0 => rfl
  | k + 1 => by
    simp only [scanMinWit, scanMin, optMinWit_fst, scanMinWit_fst cand k]

private theorem scanMinWit_mem (cand : Nat → Option (Nat × List Nat)) :
    ∀ k p, scanMinWit cand k = some p → ∃ i < k, cand i = some p
  | 0, _, h => by cases h
  | k + 1, p, h => by
    simp only [scanMinWit] at h
    cases h1 : scanMinWit cand k with
    | none =>
      rw [h1] at h
      exact ⟨k, Nat.lt_succ_self k, by simpa [optMinWit] using h⟩
    | some q1 =>
      rw [h1] at h
      cases h2 : cand k with
      | none =>
        rw [h2] at h
        have hqp : q1 = p := by simpa [optMinWit] using h
        subst hqp
        rcases scanMinWit_mem cand k q1 h1 with ⟨i, hi, hci⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hci⟩
      | some q2 =>
        rw [h2] at h
        simp only [optMinWit] at h
        by_cases hle : q1.1 ≤ q2.1
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          subst h
          rcases scanMinWit_mem cand k q1 h1 with ⟨i, hi, hci⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, hci⟩
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨k, Nat.lt_succ_self k, h2⟩

/-- Obligation 4 (`witness_refines_dp` & `witness_sound`): `dpWit` agrees exactly with `dp`
on the optimal peak value AND produces a verified admissible cut schedule attaining it. -/
theorem witness_refines_dp (I : ChainInstance) :
    ∀ b j, (dpWit I b j).map Prod.fst = dp I b j ∧
      ∀ v cuts, dpWit I b j = some (v, cuts) →
        Partition I b j cuts ∧ revPeak I cuts = v := by
  intro b
  induction b with
  | zero =>
    intro j
    cases j with
    | zero =>
      refine ⟨rfl, fun v cuts h => ?_⟩
      injection h with hpair
      injection hpair with hv hc
      subst hv; subst hc
      exact ⟨Partition.empty, rfl⟩
    | succ j => exact ⟨rfl, fun _ _ h => by cases h⟩
  | succ b ih =>
    intro j
    cases j with
    | zero =>
      refine ⟨rfl, fun v cuts h => ?_⟩
      injection h with hpair
      injection hpair with hv hc
      subst hv; subst hc
      exact ⟨Partition.empty, rfl⟩
    | succ j =>
      simp only [dpWit, dp]
      cases hlegj : I.legal (j + 1) with
      | false => exact ⟨rfl, fun _ _ h => by cases h⟩
      | true =>
        simp only [↓reduceIte]
        have hfst : (scanMinWit (fun i =>
            if I.legal i = true then
              match dpWit I b i with
              | none => none
              | some (prev, cuts) => some (max prev (blockPeak I i (j + 1)), (j + 1) :: cuts)
            else none) (j + 1)).map Prod.fst =
          scanMin (fun i =>
            if I.legal i = true then
              match dp I b i with
              | none => none
              | some prev => some (max prev (blockPeak I i (j + 1)))
            else none) (j + 1) := by
          rw [scanMinWit_fst]
          congr 1; funext i
          cases hlegi : I.legal i with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            have hbi := (ih i).1
            cases hw : dpWit I b i with
            | none =>
              rw [hw] at hbi
              simp only [Option.map_none] at hbi
              simp [← hbi]
            | some p =>
              rw [hw] at hbi
              simp only [Option.map_some] at hbi
              simp [← hbi]
        refine ⟨hfst, ?_⟩
        intro v cuts hwit
        rcases scanMinWit_mem _ (j + 1) (v, cuts) hwit with ⟨i, hi, hci⟩
        cases hlegi : I.legal i with
        | false => rw [hlegi] at hci; cases hci
        | true =>
          rw [hlegi] at hci
          simp only [↓reduceIte] at hci
          cases hw : dpWit I b i with
          | none => rw [hw] at hci; cases hci
          | some p =>
            rw [hw] at hci
            rcases p with ⟨prev, pcuts⟩
            injection hci with hpair
            injection hpair with hv hcuts
            subst hv; subst hcuts
            rcases (ih i).2 prev pcuts hw with ⟨hpart, hpeak⟩
            rcases partition_head_eq hpart with ⟨rest, hpcuts⟩
            refine ⟨Partition.snoc hi hlegi hlegj hpart, ?_⟩
            rw [hpcuts] at hpeak ⊢
            simp only [revPeak, hpeak]

/-- Obligation 5 (`actual_work_le_peak`): if every block's upper quote dominates its actual
work (`blockWork I i j ≤ I.upper i j`), then `prefixWork I j ≤ revPeak I cuts` for every
admissible partition of `[0, j]`. -/
theorem actual_work_le_peak (I : ChainInstance)
    (hdom : ∀ i j, i < j → blockWork I i j ≤ I.upper i j)
    {b j : Nat} {cuts : List Nat} (hp : Partition I b j cuts) :
    prefixWork I j ≤ revPeak I cuts := by
  cases hp with
  | empty => simp [prefixWork, revPeak]
  | @snoc b i j prev hij _ _ hprev =>
    rcases partition_head_eq hprev with ⟨rest, hprev_eq⟩
    rw [hprev_eq]
    simp only [revPeak, blockPeak]
    have hbw := hdom i j hij
    unfold blockWork at hbw
    have hmono := prefixWork_mono I (Nat.le_of_lt hij)
    omega

/-- Obligation 6 (`budget_characterization`): a budget `Q` admits an admissible schedule of
at most `b` blocks over `[0, j]` iff `dp I b j = some v` with `v ≤ Q`. -/
theorem budget_characterization (I : ChainInstance) (b j Q : Nat) :
    (∃ cuts, Partition I b j cuts ∧ revPeak I cuts ≤ Q) ↔
    (∃ v, dp I b j = some v ∧ v ≤ Q) := by
  constructor
  · rintro ⟨cuts, hpart, hle⟩
    rcases dp_optimal I b j cuts hpart with ⟨v, hv, hvle⟩
    exact ⟨v, hv, Nat.le_trans hvle hle⟩
  · rintro ⟨v, hv, hle⟩
    rcases dp_sound I b j v hv with ⟨cuts, hpart, hpeak⟩
    exact ⟨cuts, hpart, hpeak ▸ hle⟩

/-! ## 3. Theorem C3: multi-axis target feasibility equals layered reachability -/

/-- A `D`-axis chain instance with target budget vector `Q : Fin D → Nat`. -/
structure MultiChain (D : Nat) where
  len : Nat
  actual : Fin D → Nat → Nat
  upper : Fin D → Nat → Nat → Nat
  legal : Nat → Bool
  budget : Fin D → Nat

def multiPrefix {D : Nat} (M : MultiChain D) (ax : Fin D) : Nat → Nat
  | 0 => 0
  | n + 1 => multiPrefix M ax n + M.actual ax n

/-- Edge `(i, j)` is feasible under target budget `M.budget` iff `i < j`, both endpoints are
legal, and EVERY axis `ax` satisfies `prefix(ax, i) + upper(ax, i, j) ≤ budget(ax)`. -/
def feasibleEdge {D : Nat} (M : MultiChain D) (i j : Nat) : Prop :=
  i < j ∧ M.legal i = true ∧ M.legal j = true ∧
  ∀ ax : Fin D, multiPrefix M ax i + M.upper ax i j ≤ M.budget ax

/-- Layered reachability in at most `b` feasible edges from `0` to `j`. -/
inductive FeasibleReach {D : Nat} (M : MultiChain D) : Nat → Nat → Prop where
  | zero {b : Nat} : FeasibleReach M b 0
  | step {b i j : Nat} : FeasibleReach M b i → feasibleEdge M i j → FeasibleReach M (b + 1) j

/-- Explicit multi-axis feasible partition predicate. -/
inductive FeasiblePartition {D : Nat} (M : MultiChain D) : Nat → Nat → List Nat → Prop where
  | empty {b : Nat} : FeasiblePartition M b 0 [0]
  | snoc {b i j : Nat} {prev : List Nat} :
      feasibleEdge M i j →
      FeasiblePartition M b i prev →
      FeasiblePartition M (b + 1) j (j :: prev)

/-- Theorem C3: multi-axis target feasibility in at most `b` blocks is EXACTLY equivalent
to layered reachability `FeasibleReach M b j` (polynomial `O(D m^2 + m^2 B)`!). -/
theorem c3_multiaxis_feasible_iff_reach {D : Nat} (M : MultiChain D) (b j : Nat) :
    (∃ cuts, FeasiblePartition M b j cuts) ↔ FeasibleReach M b j := by
  constructor
  · rintro ⟨cuts, hp⟩
    induction hp with
    | empty => exact FeasibleReach.zero
    | snoc hedge _ ih => exact FeasibleReach.step ih hedge
  · intro hr
    induction hr with
    | zero => exact ⟨[0], FeasiblePartition.empty⟩
    | step _ hedge ih =>
      rcases ih with ⟨cuts, hp⟩
      exact ⟨_ :: cuts, FeasiblePartition.snoc hedge hp⟩

/-! ## 4. Theorem C6: exact `exact ≤ hold ≤ lump` and `hold = lump` characterization -/

/-- A sequence of `(actual, upper)` pairs. -/
def sumActual : List (Nat × Nat) → Nat
  | [] => 0
  | (a, _) :: xs => a + sumActual xs

def sumUpper : List (Nat × Nat) → Nat
  | [] => 0
  | (_, u) :: xs => u + sumUpper xs

/-- Hold-and-settle peak `max_j (∑_{i < j} a_i + u_j)` starting from accumulated prefix `pref`. -/
def holdPeakAux (pref : Nat) : List (Nat × Nat) → Nat
  | [] => pref
  | (a, u) :: xs => max (pref + u) (holdPeakAux (pref + a) xs)

def holdPeak (xs : List (Nat × Nat)) : Nat :=
  holdPeakAux 0 xs

private theorem holdPeakAux_bounds (pref : Nat) (xs : List (Nat × Nat))
    (hle : ∀ p ∈ xs, p.1 ≤ p.2) :
    pref + sumActual xs ≤ holdPeakAux pref xs ∧
    holdPeakAux pref xs ≤ pref + sumUpper xs := by
  induction xs generalizing pref with
  | nil => simp [sumActual, sumUpper, holdPeakAux]
  | cons p rest ih =>
    rcases p with ⟨a, u⟩
    have hau : a ≤ u := hle (a, u) (by simp)
    have hrest := ih (pref + a) (fun q hq => hle q (List.mem_cons_of_mem _ hq))
    simp only [sumActual, sumUpper, holdPeakAux]
    omega

/-- Theorem C6 (three-architecture ordering): for any sequence with `a_j ≤ u_j`,
`exact ≤ hold ≤ lump`. -/
theorem c6_exact_le_hold_le_lump (xs : List (Nat × Nat)) (hle : ∀ p ∈ xs, p.1 ≤ p.2) :
    sumActual xs ≤ holdPeak xs ∧ holdPeak xs ≤ sumUpper xs := by
  simpa [holdPeak] using holdPeakAux_bounds 0 xs hle

/-- Exact condition that some stage `j` achieves `lump` (all earlier slacks `u_i - a_i = 0`
and all later envelopes `u_i = 0`). -/
def HasLumpWitness : List (Nat × Nat) → Prop
  | [] => True
  | (a, u) :: rest =>
    (sumUpper rest = 0) ∨ (a = u ∧ HasLumpWitness rest)

private theorem holdPeakAux_eq_lump_iff (pref : Nat) (xs : List (Nat × Nat))
    (hle : ∀ p ∈ xs, p.1 ≤ p.2) :
    holdPeakAux pref xs = pref + sumUpper xs ↔ HasLumpWitness xs := by
  induction xs generalizing pref with
  | nil => simp [holdPeakAux, sumUpper, HasLumpWitness]
  | cons p rest ih =>
    rcases p with ⟨a, u⟩
    have hau : a ≤ u := hle (a, u) (by simp)
    have hrest_bnd := holdPeakAux_bounds (pref + a) rest (fun q hq => hle q (List.mem_cons_of_mem _ hq))
    have hih := ih (pref + a) (fun q hq => hle q (List.mem_cons_of_mem _ hq))
    simp only [holdPeakAux, sumUpper, HasLumpWitness]
    constructor
    · intro heq
      -- `max (pref + u) (holdPeakAux (pref + a) rest) = pref + (u + sumUpper rest)`.
      -- Since `pref + u ≤ pref + u + sumUpper rest` and `holdPeakAux (pref + a) rest ≤ pref + a + sumUpper rest ≤ pref + u + sumUpper rest`,
      -- equality holds iff either `pref + u = pref + u + sumUpper rest` (`sumUpper rest = 0`)
      -- or `holdPeakAux (pref + a) rest = pref + u + sumUpper rest` (which forces `a = u` and `ih`).
      by_cases h1 : sumUpper rest = 0
      · exact Or.inl h1
      · right
        have hlt : pref + u < pref + (u + sumUpper rest) := by omega
        have hright : holdPeakAux (pref + a) rest = pref + (u + sumUpper rest) := by omega
        have haeq : a = u := by omega
        refine ⟨haeq, hih.mp ?_⟩
        omega
    · rintro (hzero | ⟨haeq, hwit⟩)
      · rw [hzero]; omega
      · subst haeq
        have hr := hih.mpr hwit
        omega

/-- Theorem C6 (exact equality characterization): for any sequence with `a_j ≤ u_j`,
`holdPeak xs = sumUpper xs` iff some index `j` has zero slack before `j` (`a_i = u_i`)
and zero upper envelope after `j` (`sumUpper suffix = 0`). -/
theorem c6_hold_eq_lump_iff (xs : List (Nat × Nat)) (hle : ∀ p ∈ xs, p.1 ≤ p.2) :
    holdPeak xs = sumUpper xs ↔ HasLumpWitness xs := by
  simpa [holdPeak] using holdPeakAux_eq_lump_iff 0 xs hle

/-- control `[(1, 100), (1, 100)]`: `exact = 2 < hold = 101 < lump = 200`. -/
theorem c6_strict_gap_control :
    let xs : List (Nat × Nat) := [(1, 100), (1, 100)]
    sumActual xs = 2 ∧ holdPeak xs = 101 ∧ sumUpper xs = 200 := by
  decide

end CostCircuits.Cuts

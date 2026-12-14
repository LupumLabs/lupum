/-
  CutAlgebra.lean

  Standalone core Lean 4.31.0 formalization (no Mathlib, no external imports,
  zero `sorry`) directly resolving H5 (`HOLD`) and mechanizing key
  theorems and counterexamples through H4:

  1. Realizable staged-program gadget closing H5 / H1 (`PARTITION`
     exact equivalence with 2-axis `(workSlack, residualBytes)` feasibility).
  2. Mixed consumable-additive + reusable-peak signature algebra across
     `dlet`, `match`, `frame`, and affine `Once(M; C)`.
  3. Greedy heuristic `M`-to-1 failure and exact bottom-up series-parallel
     tree DP under rollback-atomicity barriers.
  4. Integer Lagrangian weak duality for certifying `O(m)` optimality-gap
     checkers with zero floating point.
-/

namespace CutAlgebra

/-! ## Section 1: Realizable Staged-Program Gadget for Multi-Axis Cut Hardness -/

/-- A concrete, program-realizable two-step staged block:
    - Step 1 checks a deterministic post-commit bit (cost 0) while holding a
      live `Vec Bool liveBytes` value needed across the mid-stage boundary.
    - Step 2 executes the revealed `cheap` arm (actual work 0), whereas prior
      to Step 1's commit the static pre-commit observer cannot distinguish the
      `cheap` arm from the `worstArmWork` arm. -/
structure RealizableBlock where
  worstArmWork : Nat
  liveBytes : Nat
  deriving DecidableEq, Repr

/-- Exact checked-integer quote for a block when merged (no mid-stage cut):
    pre-commit observer pays `worstArmWork`, actual work is `0`, no residual
    needs to be serialized across a cut. -/
def blockMergeSlack (b : RealizableBlock) : Nat := b.worstArmWork
def blockMergeRes (_b : RealizableBlock) : Nat := 0

/-- Exact checked-integer quote for a block when split-cut between Step 1 and Step 2:
    post-commit cut exposes the cheap arm (`0` slack), at the exact cost of
    serializing `b.liveBytes` into the resumable residual. -/
def blockCutSlack (_b : RealizableBlock) : Nat := 0
def blockCutRes (b : RealizableBlock) : Nat := b.liveBytes

/-- Constructs the realizable staged program for a `PARTITION` instance `xs : List Nat`.
    Every block `i` has `worstArmWork = a_i` and `liveBytes = a_i`. -/
def partitionGadget (xs : List Nat) : List RealizableBlock :=
  xs.map (fun a => { worstArmWork := a, liveBytes := a })

/-- Total work over-billing slack for a boolean cut vector `cuts` (true = SplitCut,
    false = Merge) over a realizable staged chain. -/
def totalWorkSlack : List RealizableBlock → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, c :: cs =>
    (if c then blockCutSlack b else blockMergeSlack b) + totalWorkSlack bs cs

/-- Total serialized residual bytes for a boolean cut vector `cuts`. -/
def totalResBytes : List RealizableBlock → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | b :: bs, c :: cs =>
    (if c then blockCutRes b else blockMergeRes b) + totalResBytes bs cs

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def subsetSum : List Nat → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, c :: cs => (if c then x else 0) + subsetSum xs cs

/-- Conservation law for the realizable gadget: for every cut vector `cuts` of
    length `xs.length`, `totalWorkSlack + totalResBytes = listSum xs` and
    `totalResBytes = subsetSum xs cuts`. -/
theorem m1_gadget_conservation (xs : List Nat) (cuts : List Bool)
    (hLen : cuts.length = xs.length) :
    totalWorkSlack (partitionGadget xs) cuts + totalResBytes (partitionGadget xs) cuts = listSum xs ∧
    totalResBytes (partitionGadget xs) cuts = subsetSum xs cuts := by
  induction xs generalizing cuts with
  | nil =>
    cases cuts with
    | nil => simp [partitionGadget, totalWorkSlack, totalResBytes, listSum, subsetSum]
    | cons _ _ => simp at hLen
  | cons x xs ih =>
    cases cuts with
    | nil => simp at hLen
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      have ⟨hSum, hSub⟩ := ih cs hLen
      simp only [partitionGadget] at hSum hSub ⊢
      cases c <;> simp only [List.map_cons, totalWorkSlack, totalResBytes,
        blockCutSlack, blockMergeSlack, blockCutRes, blockMergeRes,
        listSum, subsetSum, ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- Main realizable-gadget theorem (closes H5 `HOLD` and proves H1):
    Given any `PARTITION` instance `xs` with `listSum xs = 2 * T`, there exists
    a boolean subset with sum `T` if and only if the realizable staged program
    `partitionGadget xs` admits a cut placement achieving simultaneously
    `totalWorkSlack <= T` and `totalResBytes <= T`. -/
theorem m1_partition_iff_realizable_two_axis_cuts
    (xs : List Nat) (T : Nat) (hEven : listSum xs = 2 * T) :
    (∃ cuts : List Bool, cuts.length = xs.length ∧ subsetSum xs cuts = T) ↔
    (∃ cuts : List Bool, cuts.length = xs.length ∧
      totalWorkSlack (partitionGadget xs) cuts ≤ T ∧
      totalResBytes (partitionGadget xs) cuts ≤ T) := by
  constructor
  · rintro ⟨cuts, hLen, hSub⟩
    have ⟨hCons, hRes⟩ := m1_gadget_conservation xs cuts hLen
    refine ⟨cuts, hLen, ?_, ?_⟩ <;> omega
  · rintro ⟨cuts, hLen, hW, hR⟩
    have ⟨hCons, hRes⟩ := m1_gadget_conservation xs cuts hLen
    refine ⟨cuts, hLen, ?_⟩
    omega

/-! ## Section 2: Mixed Consumable-Additive & Reusable-Peak Algebra -/

/-- Mixed resource signature combining:
    - Consumable additive axis (`net`, `workPeak`) with `net <= workPeak`
    - Reusable peak axis (`memPeak`) released upon scope exit unless held across a boundary. -/
structure MixSig where
  net : Nat
  workPeak : Nat
  memPeak : Nat
  deriving DecidableEq, Repr

/-- Exact sequential composition across a boundary carrying `bridge` live bytes. -/
def seqMix (s1 s2 : MixSig) (bridge : Nat) : MixSig :=
  { net := s1.net + s2.net
    workPeak := max s1.workPeak (s1.net + s2.workPeak)
    memPeak := max s1.memPeak (bridge + s2.memPeak) }

/-- Exact branch / affine `Once(M; C)` composition (componentwise `max`). -/
def branchMix (s1 s2 : MixSig) : MixSig :=
  { net := max s1.net s2.net
    workPeak := max s1.workPeak s2.workPeak
    memPeak := max s1.memPeak s2.memPeak }

/-- Interleaved `frame(c1, c2)` composition for concurrent disjoint owners. -/
def frameInterleavedMix (s1 s2 : MixSig) : MixSig :=
  { net := s1.net + s2.net
    workPeak := s1.workPeak + s2.workPeak
    memPeak := s1.memPeak + s2.memPeak }

/-- M2a counterexample:
    (1) Naive additive summing of peak memory strictly over-bills when `bridge = 0`.
    (2) Naive plain `max` of peak memory is UNSOUND (under-bills) when `bridge > 0`. -/
theorem m2_naive_peak_sum_overbills_and_plain_max_underbills :
    let s1 : MixSig := { net := 2, workPeak := 5, memPeak := 10 }
    let s2 : MixSig := { net := 1, workPeak := 4, memPeak := 7 }
    (seqMix s1 s2 0).memPeak < s1.memPeak + s2.memPeak ∧
    max s1.memPeak s2.memPeak < (seqMix s1 s2 8).memPeak := by
  decide

/-- M2b counterexample: `HoldSettle` (Arch 2) strictly reduces peak encumbered
    consumable work (`max 5 (2 + 4) = 6 < 5 + 4 = 9`), yet does NOT reduce
    reusable live memory peak across an uncut boundary carrying `bridge = 8`. -/
theorem m2_hold_settle_reduces_work_not_live_mem_peak :
    let s1 : MixSig := { net := 2, workPeak := 5, memPeak := 10 }
    let s2 : MixSig := { net := 1, workPeak := 4, memPeak := 7 }
    let lumpWork := s1.workPeak + s2.workPeak
    let holdWork := (seqMix s1 s2 8).workPeak
    let memBefore := (seqMix s1 s2 8).memPeak
    let memAfterHold := max s1.memPeak (8 + s2.memPeak)
    holdWork < lumpWork ∧ memBefore = memAfterHold ∧ memBefore = 15 := by
  decide

/-- M3 theorem: For affine `Once(M; C)`, `branchMix sM sC` dominates both the
    force path `sM` and discard path `sC` on every axis, and strictly beats
    naive additive summing whenever both paths have positive work. -/
theorem m3_once_linear_max_dominates_and_beats_sum (sM sC : MixSig)
    (hPosM : 0 < sM.net) (hPosC : 0 < sC.net) :
    sM.net ≤ (branchMix sM sC).net ∧
    sC.net ≤ (branchMix sM sC).net ∧
    sM.workPeak ≤ (branchMix sM sC).workPeak ∧
    sC.workPeak ≤ (branchMix sM sC).workPeak ∧
    sM.memPeak ≤ (branchMix sM sC).memPeak ∧
    sC.memPeak ≤ (branchMix sM sC).memPeak ∧
    (branchMix sM sC).net < sM.net + sC.net := by
  simp only [branchMix]
  refine ⟨Nat.le_max_left _ _, Nat.le_max_right _ _,
    Nat.le_max_left _ _, Nat.le_max_right _ _,
    Nat.le_max_left _ _, Nat.le_max_right _ _, ?_⟩
  omega

/-- M4a theorem: Interleaved `frame` peak strictly exceeds sequential release-bridge
    peak whenever both disjoint subcomputations have positive peak memory. -/
theorem m4_frame_interleaved_peak_strictly_exceeds_sequential (s1 s2 : MixSig)
    (h1 : 0 < s1.memPeak) (h2 : 0 < s2.memPeak) :
    (seqMix s1 s2 0).memPeak < (frameInterleavedMix s1 s2).memPeak := by
  simp only [seqMix, frameInterleavedMix]
  omega

/-- M4b theorem: Sequential composition of `(net, workPeak)` is strictly associative. -/
theorem m4_mix_seq_assoc (a b c : MixSig) (b1 b2 b3 b4 : Nat) :
    (seqMix (seqMix a b b1) c b2).net = (seqMix a (seqMix b c b3) b4).net ∧
    (seqMix (seqMix a b b1) c b2).workPeak = (seqMix a (seqMix b c b3) b4).workPeak := by
  simp only [seqMix]
  constructor
  · omega
  · omega

/-! ## Section 3: Greedy Failure & Exact Series-Parallel Tree DP -/

/-- M5 counterexample: Given residual cap `M >= 2`, a greedy earliest-cut
    heuristic picks block 1 `(slack=1, res=1)` first, leaving only `M - 1`
    bytes and blocking block 2 `(slack=M, res=M)`, suffering `M`-to-1
    arbitrarily bad slack compared to optimal (cut block 2 only -> slack `1`). -/
theorem m5_greedy_cut_arbitrarily_suboptimal (M : Nat) (hM : 2 ≤ M) :
    let prog : List RealizableBlock :=
      [{ worstArmWork := 1, liveBytes := 1 }, { worstArmWork := M, liveBytes := M }]
    let greedyCuts : List Bool := [true, false]
    let optCuts : List Bool := [false, true]
    totalResBytes prog greedyCuts ≤ M ∧
    totalResBytes prog optCuts ≤ M ∧
    totalWorkSlack prog greedyCuts = M ∧
    totalWorkSlack prog optCuts = 1 ∧
    totalWorkSlack prog greedyCuts = M * totalWorkSlack prog optCuts := by
  simp [totalResBytes, totalWorkSlack, blockCutRes, blockMergeRes,
    blockCutSlack, blockMergeSlack]
  omega

/-- Inductive series-parallel staged dependent program AST with explicit
    rollback-atomicity barriers on leaf transitions:
    - `leaf atomic mergeSlack cutSlack`: if `atomic = true`, `SplitCut` is forbidden;
      otherwise `SplitCut` uses 1 cut slot and reduces slack from `mergeSlack` to `cutSlack`.
    - `seq p1 p2`: sequential dependent composition (`dlet`) -> additive slack + additive cuts.
    - `branch p1 p2`: `Fin(2)` branch (`match`) -> worst-case (`max`) slack + additive cuts
      (cuts placed inside each arm both consume from the total cut budget).
    - `frame p1 p2`: commuting multi-owner composition -> additive slack + additive cuts. -/
inductive SPProg where
  | leaf (atomic : Bool) (mergeSlack cutSlack : Nat)
  | seq (p1 p2 : SPProg)
  | branch (p1 p2 : SPProg)
  | frame (p1 p2 : SPProg)
  deriving DecidableEq, Repr

/-- Explicit cut assignment tree matching an `SPProg` structure. -/
inductive SPPlan where
  | leaf (doCut : Bool)
  | seq (pl1 pl2 : SPPlan)
  | branch (pl1 pl2 : SPPlan)
  | frame (pl1 pl2 : SPPlan)
  deriving DecidableEq, Repr

/-- Validity of a cut plan respecting structure and rollback-atomicity barriers
    (`atomic = true` forbids `doCut = true`). -/
def spValid : SPProg → SPPlan → Prop
  | .leaf atomic _ _, .leaf doCut => atomic = true → doCut = false
  | .seq p1 p2, .seq pl1 pl2 => spValid p1 pl1 ∧ spValid p2 pl2
  | .branch p1 p2, .branch pl1 pl2 => spValid p1 pl1 ∧ spValid p2 pl2
  | .frame p1 p2, .frame pl1 pl2 => spValid p1 pl1 ∧ spValid p2 pl2
  | _, _ => False

def spCuts : SPPlan → Nat
  | .leaf doCut => if doCut then 1 else 0
  | .seq pl1 pl2 => spCuts pl1 + spCuts pl2
  | .branch pl1 pl2 => spCuts pl1 + spCuts pl2
  | .frame pl1 pl2 => spCuts pl1 + spCuts pl2

def spSlack : SPProg → SPPlan → Nat
  | .leaf _ ms cs, .leaf doCut => if doCut then cs else ms
  | .seq p1 p2, .seq pl1 pl2 => spSlack p1 pl1 + spSlack p2 pl2
  | .branch p1 p2, .branch pl1 pl2 => max (spSlack p1 pl1) (spSlack p2 pl2)
  | .frame p1 p2, .frame pl1 pl2 => spSlack p1 pl1 + spSlack p2 pl2
  | _, _ => 0

/-- Minimum over `k1 in 0..=k` of `f k1 (k - k1)`. -/
def minSplit (k : Nat) (f : Nat → Nat → Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => f 0 k
    | i + 1 => min (f (i + 1) (k - (i + 1))) (go i)
  go k

theorem minSplit_le (k : Nat) (f : Nat → Nat → Nat) (j : Nat) (hj : j ≤ k) :
    minSplit k f ≤ f j (k - j) := by
  unfold minSplit
  suffices ∀ m, j ≤ m → m ≤ k → minSplit.go k f m ≤ f j (k - j) by
    exact this k hj (Nat.le_refl k)
  intro m hjm hmk
  induction m with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    exact Nat.le_refl _
  | succ m ih =>
    by_cases hEq : j = m + 1
    · subst hEq
      exact Nat.min_le_left _ _
    · have hLe : j ≤ m := by omega
      exact Nat.le_trans (Nat.min_le_right _ _) (ih hLe (by omega))

theorem minSplit_attained (k : Nat) (f : Nat → Nat → Nat) :
    ∃ j, j ≤ k ∧ minSplit k f = f j (k - j) := by
  unfold minSplit
  suffices ∀ m, m ≤ k → ∃ j, j ≤ m ∧ minSplit.go k f m = f j (k - j) by
    exact this k (Nat.le_refl k)
  intro m hmk
  induction m with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨j, hjm, hEq⟩
    dsimp only [minSplit.go]
    by_cases hCmp : f (m + 1) (k - (m + 1)) ≤ minSplit.go k f m
    · exact ⟨m + 1, Nat.le_refl _, Nat.min_eq_left hCmp⟩
    · have hGt : minSplit.go k f m ≤ f (m + 1) (k - (m + 1)) := by omega
      exact ⟨j, by omega, by rw [Nat.min_eq_right hGt, hEq]⟩

/-- Bottom-up series-parallel tree DP computing the exact minimum achievable
    worst-case slack using AT MOST `k` cuts while respecting every rollback-atomicity
    barrier. -/
def spDp : SPProg → Nat → Nat
  | .leaf atomic ms cs, k =>
    if atomic = false ∧ 1 ≤ k then min ms cs else ms
  | .seq p1 p2, k => minSplit k (fun k1 k2 => spDp p1 k1 + spDp p2 k2)
  | .branch p1 p2, k => minSplit k (fun k1 k2 => max (spDp p1 k1) (spDp p2 k2))
  | .frame p1 p2, k => minSplit k (fun k1 k2 => spDp p1 k1 + spDp p2 k2)

theorem spDp_mono (p : SPProg) : ∀ k1 k2, k1 ≤ k2 → spDp p k2 ≤ spDp p k1 := by
  induction p with
  | leaf atomic ms cs =>
    intro k1 k2 hLe
    simp only [spDp]
    by_cases h1 : atomic = false ∧ 1 ≤ k1
    · have h2 : atomic = false ∧ 1 ≤ k2 := ⟨h1.1, by omega⟩
      simp [h1, h2]
    · by_cases h2 : atomic = false ∧ 1 ≤ k2
      · have hNotK1 : ¬ (1 ≤ k1) := fun hk => h1 ⟨h2.1, hk⟩
        simp [h2.1, h2.2, hNotK1]
        exact Nat.min_le_left _ _
      · simp [h1, h2]
  | seq p1 p2 ih1 ih2 =>
    intro k1 k2 hLe
    rcases minSplit_attained k1 (fun a b => spDp p1 a + spDp p2 b) with ⟨j, hjk1, hEq⟩
    simp only [spDp, hEq]
    have hj2 : j ≤ k2 := by omega
    have hStep := minSplit_le k2 (fun a b => spDp p1 a + spDp p2 b) j hj2
    have hP2 : spDp p2 (k2 - j) ≤ spDp p2 (k1 - j) := ih2 (k1 - j) (k2 - j) (by omega)
    omega
  | branch p1 p2 ih1 ih2 =>
    intro k1 k2 hLe
    rcases minSplit_attained k1 (fun a b => max (spDp p1 a) (spDp p2 b)) with ⟨j, hjk1, hEq⟩
    simp only [spDp, hEq]
    have hj2 : j ≤ k2 := by omega
    have hStep := minSplit_le k2 (fun a b => max (spDp p1 a) (spDp p2 b)) j hj2
    have hP2 : spDp p2 (k2 - j) ≤ spDp p2 (k1 - j) := ih2 (k1 - j) (k2 - j) (by omega)
    omega
  | frame p1 p2 ih1 ih2 =>
    intro k1 k2 hLe
    rcases minSplit_attained k1 (fun a b => spDp p1 a + spDp p2 b) with ⟨j, hjk1, hEq⟩
    simp only [spDp, hEq]
    have hj2 : j ≤ k2 := by omega
    have hStep := minSplit_le k2 (fun a b => spDp p1 a + spDp p2 b) j hj2
    have hP2 : spDp p2 (k2 - j) ≤ spDp p2 (k1 - j) := ih2 (k1 - j) (k2 - j) (by omega)
    omega

/-- M6a (Soundness / Witness Existence): For every series-parallel program `p`
    and cut cap `k`, there exists a valid barrier-respecting plan `pl` using
    `<= k` cuts whose slack equals `spDp p k`. -/
theorem m6_sp_dp_sound (p : SPProg) :
    ∀ k, ∃ pl : SPPlan, spValid p pl ∧ spCuts pl ≤ k ∧ spSlack p pl = spDp p k := by
  induction p with
  | leaf atomic ms cs =>
    intro k
    by_cases hCan : atomic = false ∧ 1 ≤ k
    · by_cases hCmp : cs ≤ ms
      · refine ⟨.leaf true, ?_, ?_, ?_⟩
        · intro hTrue; rw [hCan.1] at hTrue; cases hTrue
        · simp [spCuts, hCan.2]
        · simp [spSlack, spDp, hCan, Nat.min_eq_right hCmp]
      · refine ⟨.leaf false, fun _ => rfl, by simp [spCuts], ?_⟩
        have hLe : ms ≤ cs := by omega
        simp [spSlack, spDp, hCan, Nat.min_eq_left hLe]
    · refine ⟨.leaf false, fun _ => rfl, by simp [spCuts], ?_⟩
      simp [spSlack, spDp, hCan]
  | seq p1 p2 ih1 ih2 =>
    intro k
    rcases minSplit_attained k (fun a b => spDp p1 a + spDp p2 b) with ⟨j, hjk, hEq⟩
    rcases ih1 j with ⟨pl1, hV1, hC1, hS1⟩
    rcases ih2 (k - j) with ⟨pl2, hV2, hC2, hS2⟩
    refine ⟨.seq pl1 pl2, ⟨hV1, hV2⟩, ?_, ?_⟩
    · simp only [spCuts]; omega
    · simp only [spSlack, spDp, hEq, hS1, hS2]
  | branch p1 p2 ih1 ih2 =>
    intro k
    rcases minSplit_attained k (fun a b => max (spDp p1 a) (spDp p2 b)) with ⟨j, hjk, hEq⟩
    rcases ih1 j with ⟨pl1, hV1, hC1, hS1⟩
    rcases ih2 (k - j) with ⟨pl2, hV2, hC2, hS2⟩
    refine ⟨.branch pl1 pl2, ⟨hV1, hV2⟩, ?_, ?_⟩
    · simp only [spCuts]; omega
    · simp only [spSlack, spDp, hEq, hS1, hS2]
  | frame p1 p2 ih1 ih2 =>
    intro k
    rcases minSplit_attained k (fun a b => spDp p1 a + spDp p2 b) with ⟨j, hjk, hEq⟩
    rcases ih1 j with ⟨pl1, hV1, hC1, hS1⟩
    rcases ih2 (k - j) with ⟨pl2, hV2, hC2, hS2⟩
    refine ⟨.frame pl1 pl2, ⟨hV1, hV2⟩, ?_, ?_⟩
    · simp only [spCuts]; omega
    · simp only [spSlack, spDp, hEq, hS1, hS2]

/-- M6b (Exact Optimality): Every valid barrier-respecting plan `pl` using at
    most `k` cuts has slack at least `spDp p k`. -/
theorem m6_sp_dp_optimal (p : SPProg) :
    ∀ pl k, spValid p pl → spCuts pl ≤ k → spDp p k ≤ spSlack p pl := by
  induction p with
  | leaf atomic ms cs =>
    intro pl k hValid hCuts
    cases pl with
    | leaf doCut =>
      cases doCut with
      | false =>
        simp only [spSlack, spDp, Bool.false_eq_true, ite_false]
        by_cases hG : atomic = false ∧ 1 ≤ k
        · simp [hG]; exact Nat.min_le_left _ _
        · simp [hG]
      | true =>
        simp only [spCuts, ite_true] at hCuts
        have hNotAtomic : atomic = false := by
          cases atomic with
          | false => rfl
          | true => exact absurd (hValid rfl) (by decide)
        simp only [spSlack, spDp, hNotAtomic, hCuts, and_self, ite_true]
        exact Nat.min_le_right _ _
    | seq _ _ | branch _ _ | frame _ _ => cases hValid
  | seq p1 p2 ih1 ih2 =>
    intro pl k hValid hCuts
    cases pl with
    | seq pl1 pl2 =>
      rcases hValid with ⟨hV1, hV2⟩
      simp only [spCuts] at hCuts
      have h1 := ih1 pl1 (spCuts pl1) hV1 (Nat.le_refl _)
      have h2 := ih2 pl2 (spCuts pl2) hV2 (Nat.le_refl _)
      have hMono := spDp_mono p2 (spCuts pl2) (k - spCuts pl1) (by omega)
      have hSplit := minSplit_le k (fun a b => spDp p1 a + spDp p2 b) (spCuts pl1) (by omega)
      simp only [spDp, spSlack]
      omega
    | leaf _ | branch _ _ | frame _ _ => cases hValid
  | branch p1 p2 ih1 ih2 =>
    intro pl k hValid hCuts
    cases pl with
    | branch pl1 pl2 =>
      rcases hValid with ⟨hV1, hV2⟩
      simp only [spCuts] at hCuts
      have h1 := ih1 pl1 (spCuts pl1) hV1 (Nat.le_refl _)
      have h2 := ih2 pl2 (spCuts pl2) hV2 (Nat.le_refl _)
      have hMono := spDp_mono p2 (spCuts pl2) (k - spCuts pl1) (by omega)
      have hSplit := minSplit_le k (fun a b => max (spDp p1 a) (spDp p2 b)) (spCuts pl1) (by omega)
      simp only [spDp, spSlack]
      omega
    | leaf _ | seq _ _ | frame _ _ => cases hValid
  | frame p1 p2 ih1 ih2 =>
    intro pl k hValid hCuts
    cases pl with
    | frame pl1 pl2 =>
      rcases hValid with ⟨hV1, hV2⟩
      simp only [spCuts] at hCuts
      have h1 := ih1 pl1 (spCuts pl1) hV1 (Nat.le_refl _)
      have h2 := ih2 pl2 (spCuts pl2) hV2 (Nat.le_refl _)
      have hMono := spDp_mono p2 (spCuts pl2) (k - spCuts pl1) (by omega)
      have hSplit := minSplit_le k (fun a b => spDp p1 a + spDp p2 b) (spCuts pl1) (by omega)
      simp only [spDp, spSlack]
      omega
    | leaf _ | seq _ _ | branch _ _ => cases hValid

/-! ## Section 4: Integer Lagrangian Weak Duality for Certifying `O(m)` Planners -/

/-- Exact integer Lagrangian relaxation for minimizing `totalWorkSlack` subject
    to `totalResBytes <= resCap`, using an integer multiplier `lam : Nat`:
    for each stage `b`, the stage Lagrangian minimum is
    `min(b.worstArmWork, lam * b.liveBytes)` (zero floating point, `O(m)` time!). -/
def lagrangianStageSum (lam : Nat) : List RealizableBlock → Nat
  | [] => 0
  | b :: bs => min b.worstArmWork (lam * b.liveBytes) + lagrangianStageSum lam bs

/-- M7a: Per-stage pointwise bound `lagrangianStageSum lam bs <= totalWorkSlack bs cuts + lam * totalResBytes bs cuts`. -/
theorem m7_lagrangian_sum_le (lam : Nat) (bs : List RealizableBlock) (cuts : List Bool)
    (hLen : cuts.length = bs.length) :
    lagrangianStageSum lam bs ≤ totalWorkSlack bs cuts + lam * totalResBytes bs cuts := by
  induction bs generalizing cuts with
  | nil =>
    cases cuts with
    | nil => simp [lagrangianStageSum, totalWorkSlack, totalResBytes]
    | cons _ _ => simp at hLen
  | cons b bs ih =>
    cases cuts with
    | nil => simp at hLen
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      have hRest := ih cs hLen
      cases c <;> simp [lagrangianStageSum, totalWorkSlack, totalResBytes,
        blockCutSlack, blockMergeSlack, blockCutRes, blockMergeRes, Nat.mul_add] <;> omega

/-- M7b (Integer Weak Duality / `O(m)` Optimality-Gap Certificate):
    For ANY non-negative integer multiplier `lam` and ANY feasible cut placement
    `cuts` satisfying `totalResBytes bs cuts <= resCap`:
      `lagrangianStageSum lam bs <= totalWorkSlack bs cuts + lam * resCap`.
    Hence if an untrusted search proposes `(cuts, lam)` with
    `totalWorkSlack bs cuts + lam * resCap = lagrangianStageSum lam bs`, then
    `cuts` is CERTIFIED GLOBALLY OPTIMAL in `O(m)` checked integer ops! -/
theorem m7_lagrangian_weak_duality
    (lam resCap : Nat) (bs : List RealizableBlock) (cuts : List Bool)
    (hLen : cuts.length = bs.length)
    (hFeas : totalResBytes bs cuts ≤ resCap) :
    lagrangianStageSum lam bs ≤ totalWorkSlack bs cuts + lam * resCap := by
  have hSum := m7_lagrangian_sum_le lam bs cuts hLen
  have hMul : lam * totalResBytes bs cuts ≤ lam * resCap := Nat.mul_le_mul_left lam hFeas
  omega

/-! ## Axiom Audit -/

#print axioms m1_gadget_conservation
#print axioms m1_partition_iff_realizable_two_axis_cuts
#print axioms m2_naive_peak_sum_overbills_and_plain_max_underbills
#print axioms m2_hold_settle_reduces_work_not_live_mem_peak
#print axioms m3_once_linear_max_dominates_and_beats_sum
#print axioms m4_frame_interleaved_peak_strictly_exceeds_sequential
#print axioms m4_mix_seq_assoc
#print axioms m5_greedy_cut_arbitrarily_suboptimal
#print axioms m6_sp_dp_sound
#print axioms m6_sp_dp_optimal
#print axioms m7_lagrangian_sum_le
#print axioms m7_lagrangian_weak_duality

end CutAlgebra

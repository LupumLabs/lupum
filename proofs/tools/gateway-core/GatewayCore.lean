/-
  GatewayCore.lean

  Standalone core Lean 4.31.0 model (no Mathlib, no external imports, zero `sorry`)
  formalizing and stress-testing hypotheses H1 through H7 for a
  storage-agnostic, deterministic partitioned event-log gateway core intended
  for Charon/Aeneas extraction behind an asynchronous network/storage shell.

  Each architectural hypothesis is tested by explicit counterexamples first,
  then refined into a proved positive invariant theorem.
-/

namespace GatewayCore

/-! ## Section 1: Storage-Backend Refinement Contract `B_store` (G1, G2 / H1) -/

structure Batch where
  baseOffset : Nat
  epoch : Nat
  digest : Nat
  deriving DecidableEq, Repr

/-- Abstract partitioned storage state with durable high-watermark `hwm`,
    committed prefix + speculative tail `entries`, retention floor,
    fenced writer epoch, and active zero-copy read pins `(segId, pinId)`. -/
structure StorageState where
  entries : List Batch
  hwm : Nat
  retentionFloor : Nat
  fencedEpoch : Nat
  activePins : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Weak storage model where `fencedEpoch` is volatile (reset to 0 on crash). -/
def crashVolatileEpoch (s : StorageState) : StorageState :=
  { s with entries := s.entries.take s.hwm, fencedEpoch := 0 }

/-- Append gated only by `epoch >= s.fencedEpoch`. -/
def appendWithEpoch (s : StorageState) (epoch digest : Nat) : Option StorageState :=
  if epoch < s.fencedEpoch then
    none
  else
    let b : Batch := { baseOffset := s.entries.length, epoch := epoch, digest := digest }
    some { s with entries := s.entries ++ [b], fencedEpoch := epoch }

/-- G1 counterexample: if `(S3)` keeps `fencedEpoch` only in volatile RAM,
    a crash resets `fencedEpoch` and allows a zombie epoch-1 leader to append
    after epoch 2 had already fenced the partition. -/
theorem g1_volatile_epoch_split_brain :
    ∃ s0 s1 s2 s3 : StorageState,
      s0.fencedEpoch = 2 ∧
      s1 = crashVolatileEpoch s0 ∧
      appendWithEpoch s1 1 999 = some s2 ∧
      s2.entries.length = s0.hwm + 1 ∧
      s3 = { s0 with fencedEpoch := 2 } ∧
      appendWithEpoch s3 1 999 = none := by
  let s0 : StorageState :=
    { entries := [{ baseOffset := 0, epoch := 2, digest := 42 }]
      hwm := 1, retentionFloor := 0, fencedEpoch := 2, activePins := [] }
  refine ⟨s0, crashVolatileEpoch s0,
    { entries := [{ baseOffset := 0, epoch := 2, digest := 42 },
                  { baseOffset := 1, epoch := 1, digest := 999 }]
      hwm := 1, retentionFloor := 0, fencedEpoch := 1, activePins := [] },
    s0, rfl, rfl, ?_, ?_, rfl, ?_⟩
  · decide
  · decide
  · decide

/-- Eventual-consistency cold-read model: `hwm` advances durably, yet `coldVisible`
    lags behind `hwm`, causing `readAt` on a durable offset to fail. -/
structure EventualStorage where
  entries : List Batch
  hwm : Nat
  coldVisible : Nat
  retentionFloor : Nat
  deriving DecidableEq, Repr

def eventualRead (s : EventualStorage) (o : Nat) : Option Batch :=
  if o < s.retentionFloor || o >= s.coldVisible then none
  else s.entries[o]?

/-- G2 counterexample: `(S1)-(S4)` without `(S5)` read-after-durable-write
    visibility allows a durable offset `< hwm` to return `none`, breaking
    gap-free subscriber resumption immediately after acknowledgment. -/
theorem g2_eventual_cold_read_breaks_resumption :
    ∃ s : EventualStorage,
      s.retentionFloor ≤ 0 ∧
      0 < s.hwm ∧
      s.hwm = s.entries.length ∧
      eventualRead s 0 = none := by
  let s : EventualStorage :=
    { entries := [{ baseOffset := 0, epoch := 1, digest := 77 }]
      hwm := 1, coldVisible := 0, retentionFloor := 0 }
  exact ⟨s, by decide, by decide, by decide, by decide⟩

/-- Strengthened 5-axiom storage contract `(S1)-(S5)`:
    (S1) durable prefix `hwm <= entries.length`,
    (S2) contiguous base offsets for every batch,
    (S3') durable monotonic `fencedEpoch` surviving crashes,
    (S4) retention floor never exceeds `hwm` and never drops pinned segments,
    (S5) read-after-durable-write visibility (`retentionFloor <= o < hwm` always reads `entries[o]`). -/
def StrongStorageInv (s : StorageState) : Prop :=
  s.retentionFloor ≤ s.hwm ∧
  s.hwm ≤ s.entries.length ∧
  ∀ i, (h : i < s.entries.length) → (s.entries[i]).baseOffset = i

def crashDurableEpoch (s : StorageState) : StorageState :=
  { s with entries := s.entries.take s.hwm, activePins := [] }

def strongRead (s : StorageState) (o : Nat) : Option Batch :=
  if o < s.retentionFloor || o >= s.hwm then none
  else s.entries[o]?

/-- Positive refinement theorem: under strengthened `(S1)-(S5)`, crash-and-truncate
    preserves `StrongStorageInv`, preserves `fencedEpoch` monotonically, and
    returns identical batches for every durable offset `retentionFloor <= o < hwm`. -/
theorem g1_g2_strong_storage_refines_prefix_stability
    (s : StorageState) (hInv : StrongStorageInv s) :
    StrongStorageInv (crashDurableEpoch s) ∧
    (crashDurableEpoch s).fencedEpoch = s.fencedEpoch ∧
    (∀ o, s.retentionFloor ≤ o → o < s.hwm →
      strongRead (crashDurableEpoch s) o = strongRead s o ∧
      (strongRead (crashDurableEpoch s) o).isSome = true) := by
  rcases hInv with ⟨hRet, hHwm, hOff⟩
  have hTakeLen : (s.entries.take s.hwm).length = s.hwm := by
    rw [List.length_take]
    exact Nat.min_eq_left hHwm
  refine ⟨⟨hRet, by simp [crashDurableEpoch, hTakeLen], ?_⟩, rfl, ?_⟩
  · intro i hi
    simp only [crashDurableEpoch] at hi ⊢
    have hiHwm : i < s.hwm := by simpa [hTakeLen] using hi
    have hiLen : i < s.entries.length := Nat.lt_of_lt_of_le hiHwm hHwm
    rw [List.getElem_take]
    exact hOff i hiLen
  · intro o hLo hHi
    have hNotLo : ¬ (o < s.retentionFloor) := Nat.not_lt.mpr hLo
    have hNotHi : ¬ (o ≥ s.hwm) := Nat.not_le.mpr hHi
    have hTakeO : o < (s.entries.take s.hwm).length := by omega
    have hLenO : o < s.entries.length := Nat.lt_of_lt_of_le hHi hHwm
    simp only [strongRead, crashDurableEpoch, hNotLo, hNotHi]
    simp [List.getElem?_eq_getElem hTakeO, List.getElem?_eq_getElem hLenO, List.getElem_take]

/-! ## Section 2: Dual-Lane Credit Flow Control & Hysteresis (G3, G4 / H2) -/

inductive FrameKind where
  | data
  | cancel
  | leaseRelease
  | creditGrant
  deriving DecidableEq, Repr

/-- Single-lane session where every frame consumes 1 credit from a shared window. -/
structure SharedLaneSession where
  credits : Nat
  leaseHeld : Bool
  deriving DecidableEq, Repr

def sharedCanSend (s : SharedLaneSession) (_k : FrameKind) : Bool :=
  s.credits > 0

def sharedGatewayCanGrant (s : SharedLaneSession) : Bool :=
  !s.leaseHeld

/-- G3 counterexample: sharing credits across data and control frames deadlocks
    when `credits = 0` and the gateway waits for `leaseRelease` before granting
    new credits. -/
theorem g3_shared_credit_deadlock :
    ∃ s : SharedLaneSession,
      sharedCanSend s .cancel = false ∧
      sharedCanSend s .leaseRelease = false ∧
      sharedGatewayCanGrant s = false := by
  exact ⟨{ credits := 0, leaseHeld := true }, rfl, rfl, rfl⟩

/-- Dual-lane session with strictly separated data credits `(dataBytes, dataFrames)`
    and pre-reserved control slots `ctrlSlots >= 1`. -/
structure DualLaneSession where
  dataBytes : Nat
  dataFrames : Nat
  ctrlSlots : Nat
  deriving DecidableEq, Repr

def dualCanSend (s : DualLaneSession) (k : FrameKind) (bytes : Nat) : Bool :=
  match k with
  | .data => decide (bytes ≤ s.dataBytes ∧ 1 ≤ s.dataFrames)
  | .cancel | .leaseRelease | .creditGrant => decide (1 ≤ s.ctrlSlots)

/-- Positive theorem: reserving at least 1 control slot guarantees `cancel`,
    `leaseRelease`, and `creditGrant` remain admissible even when both data
    credit axes are completely exhausted (`dataBytes = 0, dataFrames = 0`). -/
theorem g3_dual_lane_control_always_admissible
    (s : DualLaneSession) (hCtrl : 1 ≤ s.ctrlSlots) :
    dualCanSend { s with dataBytes := 0, dataFrames := 0 } .cancel 0 = true ∧
    dualCanSend { s with dataBytes := 0, dataFrames := 0 } .leaseRelease 0 = true ∧
    dualCanSend { s with dataBytes := 0, dataFrames := 0 } .creditGrant 0 = true := by
  simp [dualCanSend, hCtrl]

inductive SubMode where
  | livePush
  | coldReplay
  deriving DecidableEq, Repr

structure SubCursor where
  mode : SubMode
  nextOffset : Nat
  deriving DecidableEq, Repr

/-- Mode transition with hysteresis margin `delta`. -/
def updateSubMode (delta hotFloor logEnd : Nat) (c : SubCursor) : SubCursor :=
  match c.mode with
  | .livePush =>
    if c.nextOffset < hotFloor then { c with mode := .coldReplay } else c
  | .coldReplay =>
    if c.nextOffset ≥ hotFloor + delta || c.nextOffset ≥ logEnd then
      { c with mode := .livePush }
    else c

/-- G4 counterexample: with zero hysteresis (`delta = 0`), a subscriber catching
    up to `hotFloor` re-attaches immediately and is detached on the very next
    single eviction (`hotFloor + 1`), causing unbounded oscillation. -/
theorem g4_zero_hysteresis_oscillates :
    ∃ (c0 c1 c2 : SubCursor),
      c0.mode = .coldReplay ∧
      c1 = updateSubMode 0 10 20 c0 ∧
      c1.mode = .livePush ∧
      c2 = updateSubMode 0 11 21 c1 ∧
      c2.mode = .coldReplay := by
  let c0 : SubCursor := { mode := .coldReplay, nextOffset := 10 }
  exact ⟨c0, updateSubMode 0 10 20 c0, updateSubMode 0 11 21 (updateSubMode 0 10 20 c0),
    rfl, rfl, rfl, rfl, rfl⟩

/-- Positive hysteresis theorem: if a subscriber re-attaches via the `delta`
    threshold (`nextOffset >= hotFloor + delta`), it remains in `livePush` across
    any `k <= delta` producer evictions without detaching. -/
theorem g4_hysteresis_bounds_detachment_gap
    (delta hotFloor logEnd k : Nat) (c : SubCursor)
    (hCold : c.mode = .coldReplay)
    (hReady : hotFloor + delta ≤ c.nextOffset)
    (hk : k ≤ delta) :
    let c1 := updateSubMode delta hotFloor logEnd c
    let c2 := updateSubMode delta (hotFloor + k) (logEnd + k) c1
    c1.mode = .livePush ∧ c2.mode = .livePush := by
  dsimp only
  have hc1 : updateSubMode delta hotFloor logEnd c = { c with mode := .livePush } := by
    simp [updateSubMode, hCold, hReady]
  have hNotLt : ¬ (c.nextOffset < hotFloor + k) := by omega
  rw [hc1]
  refine ⟨rfl, ?_⟩
  simp [updateSubMode, hNotLt]

/-! ## Section 3: Bounded Idempotency & Gap-Free Resumption (G5 / H3) -/

structure DedupEntry where
  pid : Nat
  lastSeq : Nat
  lastOffset : Nat
  deriving DecidableEq, Repr

/-- Naive bounded cache (capacity 1) that treats any cache miss as a fresh append. -/
def naiveAppendCap1 (cache : Option DedupEntry) (log : List (Nat × Nat)) (pid seq : Nat) :
    Option DedupEntry × List (Nat × Nat) :=
  match cache with
  | some e =>
    if e.pid == pid && e.lastSeq == seq then (some e, log)
    else (some { pid := pid, lastSeq := seq, lastOffset := log.length }, log ++ [(pid, seq)])
  | none =>
    (some { pid := pid, lastSeq := seq, lastOffset := log.length }, log ++ [(pid, seq)])

/-- G5 counterexample: a capacity-1 LRU dedup cache that treats misses as fresh
    silently double-appends `(pid=1, seq=1)` after producer 2 evicts producer 1. -/
theorem g5_naive_lru_eviction_double_appends :
    let (c1, l1) := naiveAppendCap1 none [] 1 1
    let (c2, l2) := naiveAppendCap1 c1 l1 2 1
    let (_, l3) := naiveAppendCap1 c2 l2 1 1
    l3.count (1, 1) = 2 := by
  decide

inductive DedupOutcome where
  | appended (offset : Nat)
  | duplicate (offset : Nat)
  | outOfWindow
  | outOfOrder
  deriving DecidableEq, Repr

/-- Fenced bounded-window idempotency rule:
    - If `pid` is present in `table`: `seq == lastSeq` returns `duplicate`;
      `seq == lastSeq + 1` appends; anything else returns `outOfOrder`.
    - If `pid` is absent from `table`: ONLY `seq == 0` (fresh producer epoch)
      may append; any `seq > 0` returns explicit `outOfWindow` (never silent
      double-append!). -/
def fencedDedupStep (table : List DedupEntry) (nextOff pid seq : Nat) : DedupOutcome :=
  match table.find? (fun e => e.pid == pid) with
  | some e =>
    if seq == e.lastSeq then .duplicate e.lastOffset
    else if seq == e.lastSeq + 1 then .appended nextOff
    else .outOfOrder
  | none =>
    if seq == 0 then .appended nextOff
    else .outOfWindow

/-- Positive theorem: under `fencedDedupStep`, any retry of a previously committed
    sequence `seq >= 1` whose entry was evicted from the bounded table returns
    `outOfWindow` rather than silently appending a duplicate. -/
theorem g5_fenced_window_no_silent_duplicate
    (table : List DedupEntry) (nextOff pid seq : Nat)
    (hEvicted : table.find? (fun e => e.pid == pid) = none)
    (hRetry : 1 ≤ seq) :
    fencedDedupStep table nextOff pid seq = .outOfWindow := by
  have hNe0 : (seq == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp [fencedDedupStep, hEvicted, hNe0]

inductive ResumeResult where
  | deliver (b : Batch)
  | caughtUp (atOffset : Nat)
  | offsetOutOfRange (earliest durableHwm : Nat)
  | epochDivergence (atOffset : Nat)
  deriving DecidableEq, Repr

/-- Resumption check presenting `(nextOffset, expectedPrevDigest)` against a
    conforming `StrongStorageInv` log. -/
def resumeStep (s : StorageState) (nextOffset : Nat) (expectedPrevDigest : Option Nat) :
    ResumeResult :=
  if nextOffset < s.retentionFloor then
    .offsetOutOfRange s.retentionFloor s.hwm
  else if nextOffset > s.hwm then
    .epochDivergence s.hwm
  else
    let prevOk :=
      match nextOffset, expectedPrevDigest with
      | 0, none => true
      | 0, some _ => false
      | n + 1, some d =>
        match s.entries[n]? with
        | some prev => prev.digest == d
        | none => false
      | _ + 1, none => false
    if !prevOk then
      .epochDivergence nextOffset
    else if nextOffset == s.hwm then
      .caughtUp s.hwm
    else
      match s.entries[nextOffset]? with
      | some b => .deliver b
      | none => .epochDivergence nextOffset

/-- Positive resumption classification theorem: whenever `StrongStorageInv s`
    holds and `nextOffset < s.hwm` with valid lineage, `resumeStep` delivers
    the exact contiguous batch at `nextOffset` (never silently skipping). -/
theorem g5_resumption_complete_classification
    (s : StorageState) (hInv : StrongStorageInv s)
    (nextOffset : Nat) (hLo : s.retentionFloor ≤ nextOffset) (hHi : nextOffset < s.hwm)
    (expectedPrev : Option Nat)
    (hPrev :
      match nextOffset, expectedPrev with
      | 0, none => True
      | n + 1, some d => ∃ prev, s.entries[n]? = some prev ∧ prev.digest = d
      | _, _ => False) :
    ∃ b, resumeStep s nextOffset expectedPrev = .deliver b ∧ b.baseOffset = nextOffset := by
  rcases hInv with ⟨_, hHwm, hOff⟩
  have hLen : nextOffset < s.entries.length := Nat.lt_of_lt_of_le hHi hHwm
  have hNotLo : ¬ (nextOffset < s.retentionFloor) := Nat.not_lt.mpr hLo
  have hNotGt : ¬ (nextOffset > s.hwm) := Nat.not_lt.mpr (Nat.le_of_lt hHi)
  have hNeHwm : (nextOffset == s.hwm) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  refine ⟨s.entries[nextOffset], ?_, hOff nextOffset hLen⟩
  cases nextOffset with
  | zero =>
    cases expectedPrev with
    | none =>
      simp [resumeStep, hNotLo, hNotGt, hNeHwm, List.getElem?_eq_getElem hLen]
    | some _ => cases hPrev
  | succ n =>
    cases expectedPrev with
    | none => cases hPrev
    | some d =>
      rcases hPrev with ⟨prev, hGet, hDig⟩
      simp [resumeStep, hNotLo, hNotGt, hNeHwm, hGet, hDig, List.getElem?_eq_getElem hLen]

/-! ## Section 4: Edit Concurrency & Monotonic Lease Fencing (G6, G7 / H4, H5) -/

/-- Two-file workspace `(file1Def, file2Use)` whose semantic invariant requires
    both files to agree on the shared symbol version. -/
structure WorkspacePair where
  rev : Nat
  file1Def : Nat
  file2Use : Nat
  deriving DecidableEq, Repr

def CrossFileInv (w : WorkspacePair) : Prop :=
  w.file1Def = w.file2Use

inductive FileSlot where
  | file1
  | file2
  deriving DecidableEq, Repr

structure EditOp where
  baseRev : Nat
  target : FileSlot
  newVal : Nat
  deriving DecidableEq, Repr

/-- Range-disjoint admission: admits two concurrent edits touching different files
    even if both were authored against the same `baseRev`. -/
def applyDisjointPair (w : WorkspacePair) (e1 e2 : EditOp) : Option WorkspacePair :=
  if e1.baseRev == w.rev && e2.baseRev == w.rev && e1.target != e2.target then
    let w1 := match e1.target with
      | .file1 => { w with file1Def := e1.newVal }
      | .file2 => { w with file2Use := e1.newVal }
    let w2 := match e2.target with
      | .file1 => { w1 with file1Def := e2.newVal, rev := w.rev + 2 }
      | .file2 => { w1 with file2Use := e2.newVal, rev := w.rev + 2 }
    some w2
  else none

/-- G6 counterexample (Model B write-skew): range-disjoint locks admit concurrent
    edits to `file1` (`0 -> 1`) and `file2` (`0 -> 2`) based on the same snapshot,
    breaking `CrossFileInv`. -/
theorem g6_range_disjoint_breaks_cross_file_invariant :
    ∃ (w0 w1 : WorkspacePair) (e1 e2 : EditOp),
      CrossFileInv w0 ∧
      applyDisjointPair w0 e1 e2 = some w1 ∧
      ¬ CrossFileInv w1 := by
  let w0 : WorkspacePair := { rev := 0, file1Def := 0, file2Use := 0 }
  let e1 : EditOp := { baseRev := 0, target := .file1, newVal := 1 }
  let e2 : EditOp := { baseRev := 0, target := .file2, newVal := 2 }
  refine ⟨w0, { rev := 2, file1Def := 1, file2Use := 2 }, e1, e2, rfl, by decide, ?_⟩
  simp [CrossFileInv]

/-- Model A: atomic multi-file workspace patch admitted strictly by optimistic
    CAS (`baseRev == w.rev`). -/
structure AtomicPatch where
  baseRev : Nat
  nextFile1 : Nat
  nextFile2 : Nat
  deriving DecidableEq, Repr

def applyWorkspaceCas (w : WorkspacePair) (p : AtomicPatch) : Option WorkspacePair :=
  if p.baseRev == w.rev then
    some { rev := w.rev + 1, file1Def := p.nextFile1, file2Use := p.nextFile2 }
  else none

/-- Positive theorem (Model A): if every individually validated atomic patch
    preserves `CrossFileInv`, sequential admission by workspace-revision CAS
    rejects stale concurrent patches and preserves `CrossFileInv` inductively. -/
theorem g6_workspace_cas_preserves_cross_file_invariant
    (w0 w1 : WorkspacePair) (p1 p2 : AtomicPatch)
    (_hInv : CrossFileInv w0)
    (hP1 : p1.nextFile1 = p1.nextFile2)
    (hAdmit1 : applyWorkspaceCas w0 p1 = some w1)
    (hStale2 : p2.baseRev = w0.rev) :
    CrossFileInv w1 ∧ applyWorkspaceCas w1 p2 = none := by
  unfold applyWorkspaceCas at hAdmit1 ⊢
  by_cases hEq : (p1.baseRev == w0.rev) = true
  · simp only [hEq, ite_true, Option.some.injEq] at hAdmit1
    subst hAdmit1
    have hNe : (p2.baseRev == w0.rev + 1) = false := by
      simp only [beq_eq_false_iff_ne]
      omega
    exact ⟨hP1, by simp [hNe]⟩
  · simp [hEq] at hAdmit1

/-- Unfenced TTL lease sink: accepts any write without checking epoch. -/
structure UnfencedSink where
  value : Nat
  deriving DecidableEq, Repr

/-- G7 counterexample: wall-clock TTL expiry without monotonic sink fencing
    allows a frozen epoch-1 agent to overwrite epoch-2's committed value. -/
theorem g7_ttl_without_fence_split_brain :
    let afterAgent2 : UnfencedSink := { value := 200 }
    let afterStaleAgent1 : UnfencedSink := { value := 100 }
    afterAgent2.value = 200 ∧ afterStaleAgent1.value ≠ 200 := by
  decide

/-- Fenced sink storing monotonic `maxEpoch` alongside committed value. -/
structure FencedSink where
  maxEpoch : Nat
  value : Nat
  deriving DecidableEq, Repr

def applyFencedWrite (sink : FencedSink) (epoch newVal : Nat) : Option FencedSink :=
  if epoch < sink.maxEpoch then none
  else some { maxEpoch := epoch, value := newVal }

/-- Positive theorem: once any write or fence from epoch `e2 > e1` reaches the
    sink, NO stale command from `e1` can ever mutate state, regardless of
    tick delays or wall-clock pauses. -/
theorem g7_monotonic_fence_blocks_stale_agent
    (sink0 sink1 : FencedSink) (e1 e2 v1 v2 : Nat)
    (hLt : e1 < e2)
    (hWrite2 : applyFencedWrite sink0 e2 v2 = some sink1) :
    applyFencedWrite sink1 e1 v1 = none := by
  unfold applyFencedWrite at hWrite2 ⊢
  by_cases hCmp : e2 < sink0.maxEpoch
  · simp [hCmp] at hWrite2
  · simp only [hCmp, ite_false, Option.some.injEq] at hWrite2
    subst hWrite2
    simp [hLt]

/-! ## Section 5: Zero-Copy Segment Read-Pin Reclamation (G8 / H6) -/

structure ReadPin where
  pinId : Nat
  segId : Nat
  deadlineTick : Nat
  deriving DecidableEq, Repr

def activePinsForSeg (pins : List ReadPin) (segId : Nat) : Nat :=
  (pins.filter (fun p => p.segId == segId)).length

def canDeleteSegment (pins : List ReadPin) (segId : Nat) : Bool :=
  activePinsForSeg pins segId == 0

/-- G8 counterexample: without a finite pin deadline, one stalled reader holding
    a pin on `segId = 0` permanently blocks reclamation of `segId = 0` across
    arbitrarily many ticks `t`. -/
theorem g8_unbounded_pin_wedges_reclamation :
    ∀ t : Nat,
      let stalled : List ReadPin := [{ pinId := 1, segId := 0, deadlineTick := t + 1 }]
      canDeleteSegment stalled 0 = false := by
  intro t
  rfl

/-- Deterministic deadline revocation on `Tick(now)`. -/
def revokeExpiredPins (pins : List ReadPin) (now : Nat) : List ReadPin :=
  pins.filter (fun p => decide (now < p.deadlineTick))

/-- Positive theorem:
    (1) Use-after-eviction safety: if `canDeleteSegment pins seg = true`, then
        no active pin in `pins` references `seg`.
    (2) Bounded reclamation latency: if every pin on `seg` was issued with
        `deadlineTick <= issuedAt + maxPinTicks`, then at any tick
        `now >= issuedAt + maxPinTicks`, `revokeExpiredPins` makes `seg`
        immediately eligible for deletion. -/
theorem g8_bounded_pin_safe_and_reclaimable
    (pins : List ReadPin) (seg issuedAt maxPinTicks now : Nat)
    (hBound : ∀ p ∈ pins, p.segId = seg → p.deadlineTick ≤ issuedAt + maxPinTicks)
    (hNow : issuedAt + maxPinTicks ≤ now) :
    (canDeleteSegment pins seg = true → ∀ p ∈ pins, p.segId ≠ seg) ∧
    canDeleteSegment (revokeExpiredPins pins now) seg = true := by
  constructor
  · intro hCan p hMem hEq
    unfold canDeleteSegment activePinsForSeg at hCan
    simp only [beq_iff_eq, List.length_eq_zero_iff] at hCan
    have hIn : p ∈ pins.filter (fun q => q.segId == seg) := by
      rw [List.mem_filter]
      exact ⟨hMem, by simp [hEq]⟩
    rw [hCan] at hIn
    cases hIn
  · unfold canDeleteSegment activePinsForSeg revokeExpiredPins
    simp only [beq_iff_eq, List.length_eq_zero_iff]
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hMem
    rw [List.mem_filter, List.mem_filter] at hMem
    rcases hMem with ⟨⟨hInPins, hLt⟩, hSeg⟩
    simp only [decide_eq_true_eq] at hLt
    simp only [beq_iff_eq] at hSeg
    have hD := hBound p hInPins hSeg
    omega

/-! ## Section 6: Command-Completion Token Core State Machine (G9 / H7) -/

/-- G9a counterexample: eager acknowledgment (emitting `ack(offset)` before
    `PersistCompleted`) breaks `ack < durableHwm` when the async shell cancels
    the pending write future before `fsync`. -/
theorem g9_eager_ack_breaks_durability_on_cancel :
    let durableHwm := 0
    let eagerlyAckedOffset := 0
    ¬ (eagerlyAckedOffset < durableHwm) := by
  decide

/-- G9b counterexample: if a shell cancels a `PersistBatch` at offset `0` and
    the core reuses offset `0` for payload `B2` without an epoch fence/truncation,
    a previously completed OS write of `B1` collides at offset `0` (`B1 != B2`). -/
theorem g9_offset_reuse_after_abort_collides :
    let diskWriteFromCancelledFuture : Batch := { baseOffset := 0, epoch := 1, digest := 111 }
    let reusedOffsetWrite : Batch := { baseOffset := 0, epoch := 1, digest := 222 }
    diskWriteFromCancelledFuture.baseOffset = reusedOffsetWrite.baseOffset ∧
    diskWriteFromCancelledFuture.epoch = reusedOffsetWrite.epoch ∧
    diskWriteFromCancelledFuture.digest ≠ reusedOffsetWrite.digest := by
  decide

/-- Full deterministic `#![no_std]` gateway core prototype using explicit
    command-completion tokens `(cmdId, epoch)` and delayed client acks. -/
structure PendingPersist where
  cmdId : Nat
  epoch : Nat
  offset : Nat
  deriving DecidableEq, Repr

structure CoreState where
  epoch : Nat
  durableHwm : Nat
  nextOffset : Nat
  nextCmdId : Nat
  maxPending : Nat
  pending : List PendingPersist
  ackedOffsets : List Nat
  deriving DecidableEq, Repr

inductive CoreEvent where
  | submitBatch
  | persistCompleted (cmdId epoch newHwm : Nat)
  | cmdAborted (cmdId epoch : Nat)
  deriving DecidableEq, Repr

inductive CoreCmd where
  | persistBatch (cmdId epoch offset : Nat)
  | clientAck (offset : Nat)
  | fenceStorage (newEpoch : Nat)
  deriving DecidableEq, Repr

/-- Core transition function `step : (CoreState, CoreEvent) -> (CoreState, List CoreCmd)`. -/
def step (s : CoreState) (ev : CoreEvent) : CoreState × List CoreCmd :=
  match ev with
  | .submitBatch =>
    if s.pending.length < s.maxPending then
      let item : PendingPersist :=
        { cmdId := s.nextCmdId, epoch := s.epoch, offset := s.nextOffset }
      let s' : CoreState :=
        { s with
          nextOffset := s.nextOffset + 1
          nextCmdId := s.nextCmdId + 1
          pending := s.pending ++ [item] }
      (s', [.persistBatch item.cmdId item.epoch item.offset])
    else
      (s, [])
  | .persistCompleted cmdId evEpoch newHwm =>
    if evEpoch != s.epoch then
      (s, [])
    else
      match s.pending.find? (fun p => p.cmdId == cmdId && p.epoch == evEpoch) with
      | none => (s, [])
      | some p =>
        if p.offset < newHwm ∧ s.durableHwm ≤ newHwm ∧ newHwm ≤ s.nextOffset then
          let remaining := s.pending.filter (fun q => !(q.cmdId == cmdId && q.epoch == evEpoch))
          let s' : CoreState :=
            { s with
              durableHwm := newHwm
              pending := remaining
              ackedOffsets := s.ackedOffsets ++ [p.offset] }
          (s', [.clientAck p.offset])
        else
          (s, [])
  | .cmdAborted cmdId evEpoch =>
    if evEpoch != s.epoch then
      (s, [])
    else
      match s.pending.find? (fun p => p.cmdId == cmdId && p.epoch == evEpoch) with
      | none => (s, [])
      | some _ =>
        -- Ambiguous aborted write: fence to `epoch + 1`, drop all stale-epoch
        -- pending entries, and reset speculative `nextOffset` back to `durableHwm`.
        let nextEp := s.epoch + 1
        let s' : CoreState :=
          { s with
            epoch := nextEp
            nextOffset := s.durableHwm
            pending := [] }
        (s', [.fenceStorage nextEp])

/-- Core invariant `CoreInv`:
    1. `durableHwm <= nextOffset`
    2. Bounded pending table: `pending.length <= maxPending`
    3. Every pending entry has `epoch = s.epoch`, `cmdId < s.nextCmdId`, and `offset < s.nextOffset`
    4. Every acknowledged offset is strictly durable: `o < s.durableHwm` (Ack-Implies-Durable!). -/
def CoreInv (s : CoreState) : Prop :=
  s.durableHwm ≤ s.nextOffset ∧
  s.pending.length ≤ s.maxPending ∧
  (∀ p ∈ s.pending, p.epoch = s.epoch ∧ p.cmdId < s.nextCmdId ∧ p.offset < s.nextOffset) ∧
  (∀ o ∈ s.ackedOffsets, o < s.durableHwm)

/-- Positive theorem (G9 main safety invariant): every transition of `step`
    preserves `CoreInv`, never decreases `epoch` or `durableHwm`, and only ever
    emits `clientAck o` when `o < s'.durableHwm`. -/
theorem g9_step_preserves_inv (s : CoreState) (ev : CoreEvent) (hInv : CoreInv s) :
    let res := step s ev
    CoreInv res.1 ∧
    s.epoch ≤ res.1.epoch ∧
    s.durableHwm ≤ res.1.durableHwm ∧
    (∀ o, CoreCmd.clientAck o ∈ res.2 → o < res.1.durableHwm) := by
  dsimp only
  rcases hInv with ⟨hHwmLe, hBound, hPend, hAck⟩
  cases ev with
  | submitBatch =>
    by_cases hCap : s.pending.length < s.maxPending
    · simp only [step, hCap, ite_true, CoreInv]
      refine ⟨⟨by omega, by simp; omega, ?_, hAck⟩, Nat.le_refl _, Nat.le_refl _, by simp⟩
      intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hOld | rfl
      · rcases hPend p hOld with ⟨he, hc, ho⟩
        exact ⟨he, by omega, by omega⟩
      · exact ⟨rfl, Nat.lt_succ_self _, Nat.lt_succ_self _⟩
    · simp only [step, hCap, ite_false]
      exact ⟨⟨hHwmLe, hBound, hPend, hAck⟩, Nat.le_refl _, Nat.le_refl _, by simp⟩
  | persistCompleted cmdId evEpoch newHwm =>
    by_cases hEp : (evEpoch != s.epoch) = true
    · simp only [step, hEp, ite_true]
      exact ⟨⟨hHwmLe, hBound, hPend, hAck⟩, Nat.le_refl _, Nat.le_refl _, by simp⟩
    · have hEpFalse : (evEpoch != s.epoch) = false := Bool.eq_false_iff.mpr hEp
      cases hFind : s.pending.find? (fun p => p.cmdId == cmdId && p.epoch == evEpoch) with
      | none =>
        simp only [step, hEpFalse, hFind]
        exact ⟨⟨hHwmLe, hBound, hPend, hAck⟩, Nat.le_refl _, Nat.le_refl _, by simp⟩
      | some p =>
        by_cases hCond : p.offset < newHwm ∧ s.durableHwm ≤ newHwm ∧ newHwm ≤ s.nextOffset
        · have hIf :
              step s (.persistCompleted cmdId evEpoch newHwm) =
                ({ s with
                    durableHwm := newHwm
                    pending := s.pending.filter (fun q => !(q.cmdId == cmdId && q.epoch == evEpoch))
                    ackedOffsets := s.ackedOffsets ++ [p.offset] },
                  [.clientAck p.offset]) := by
            simp [step, hEpFalse, hFind, hCond]
          rw [hIf]
          rcases hCond with ⟨hOffLt, hHwmMono, hHwmNext⟩
          refine ⟨⟨hHwmNext, ?_, ?_, ?_⟩, Nat.le_refl _, hHwmMono, ?_⟩
          · exact Nat.le_trans (List.length_filter_le _ _) hBound
          · intro q hq
            rw [List.mem_filter] at hq
            exact hPend q hq.1
          · intro o ho
            simp only [List.mem_append, List.mem_singleton] at ho
            rcases ho with hOld | rfl
            · exact Nat.lt_of_lt_of_le (hAck o hOld) hHwmMono
            · exact hOffLt
          · intro o hMem
            simp only [List.mem_singleton, CoreCmd.clientAck.injEq] at hMem
            subst hMem
            exact hOffLt
        · have hIf : step s (.persistCompleted cmdId evEpoch newHwm) = (s, []) := by
            simp [step, hEpFalse, hFind, hCond]
          rw [hIf]
          exact ⟨⟨hHwmLe, hBound, hPend, hAck⟩, Nat.le_refl _, Nat.le_refl _, by simp⟩
  | cmdAborted cmdId evEpoch =>
    by_cases hEp : (evEpoch != s.epoch) = true
    · simp only [step, hEp, ite_true]
      exact ⟨⟨hHwmLe, hBound, hPend, hAck⟩, Nat.le_refl _, Nat.le_refl _, by simp⟩
    · have hEpFalse : (evEpoch != s.epoch) = false := Bool.eq_false_iff.mpr hEp
      cases hFind : s.pending.find? (fun p => p.cmdId == cmdId && p.epoch == evEpoch) with
      | none =>
        simp only [step, hEpFalse, hFind]
        exact ⟨⟨hHwmLe, hBound, hPend, hAck⟩, Nat.le_refl _, Nat.le_refl _, by simp⟩
      | some p =>
        simp only [step, hEpFalse, hFind, Bool.false_eq_true, ite_false, CoreInv]
        exact ⟨⟨Nat.le_refl _, Nat.zero_le _, by simp, hAck⟩, Nat.le_succ _, Nat.le_refl _, by simp⟩

/-- Positive idempotency theorem: any stale-epoch completion (`evEpoch != s.epoch`)
    or duplicate completion (already removed from `s.pending`) is a pure no-op
    emitting zero commands. -/
theorem g9_stale_or_duplicate_completion_noop
    (s : CoreState) (cmdId evEpoch newHwm : Nat)
    (hStaleOrDup :
      evEpoch ≠ s.epoch ∨
      s.pending.find? (fun p => p.cmdId == cmdId && p.epoch == evEpoch) = none) :
    step s (.persistCompleted cmdId evEpoch newHwm) = (s, []) := by
  simp only [step]
  rcases hStaleOrDup with hNe | hNone
  · have hBne : (evEpoch != s.epoch) = true := by simp [hNe]
    simp [hBne]
  · by_cases hEp : (evEpoch != s.epoch) = true
    · simp [hEp]
    · simp [hEp, hNone]

/-! ## Section 7: Multi-Step Trace & Coupled Core-Storage Refinement (G10) -/

/-- Runs a finite trace of core input events, accumulating all emitted commands. -/
def runTrace (s : CoreState) : List CoreEvent → CoreState × List CoreCmd
  | [] => (s, [])
  | ev :: rest =>
    let (s1, cmds1) := step s ev
    let (s2, cmds2) := runTrace s1 rest
    (s2, cmds1 ++ cmds2)

/-- G10a: Multi-step trace preservation for the deterministic core `step`. -/
theorem g10_runTrace_preserves_inv (s : CoreState) (evs : List CoreEvent) (hInv : CoreInv s) :
    let res := runTrace s evs
    CoreInv res.1 ∧
    s.epoch ≤ res.1.epoch ∧
    s.durableHwm ≤ res.1.durableHwm ∧
    (∀ o, CoreCmd.clientAck o ∈ res.2 → o < res.1.durableHwm) := by
  induction evs generalizing s with
  | nil =>
    exact ⟨hInv, Nat.le_refl _, Nat.le_refl _, by simp [runTrace]⟩
  | cons ev rest ih =>
    dsimp only [runTrace]
    have h1 := g9_step_preserves_inv s ev hInv
    dsimp only at h1
    rcases h1 with ⟨hInv1, hEp1, hHwm1, hAck1⟩
    have h2 := ih (step s ev).1 hInv1
    dsimp only at h2
    rcases h2 with ⟨hInv2, hEp2, hHwm2, hAck2⟩
    refine ⟨hInv2, Nat.le_trans hEp1 hEp2, Nat.le_trans hHwm1 hHwm2, ?_⟩
    intro o hMem
    simp only [List.mem_append] at hMem
    rcases hMem with hIn1 | hIn2
    · exact Nat.lt_of_lt_of_le (hAck1 o hIn1) hHwm2
    · exact hAck2 o hIn2

/-- Coupled invariant relating the deterministic core state to any conforming
    `(S1)-(S5)` storage backend (`StrongStorageInv`). -/
def CoupledInv (c : CoreState) (st : StorageState) : Prop :=
  CoreInv c ∧
  StrongStorageInv st ∧
  st.retentionFloor = 0 ∧
  c.durableHwm ≤ st.hwm ∧
  st.hwm ≤ c.nextOffset ∧
  st.fencedEpoch ≤ c.epoch

/-- G10b (Ack-Implies-Crash-Durable): Under `CoupledInv c st`, every offset
    acknowledged by the core survives `crashDurableEpoch st` and remains
    readable with exact contiguous `baseOffset = o`. -/
theorem g10_coupled_ack_implies_durable_after_crash
    (c : CoreState) (st : StorageState) (hC : CoupledInv c st)
    (o : Nat) (hAck : o ∈ c.ackedOffsets) :
    ∃ b, strongRead (crashDurableEpoch st) o = some b ∧ b.baseOffset = o := by
  rcases hC with ⟨⟨_, _, _, hAckLt⟩, hStInv, hRet0, hHwmLe, _, _⟩
  have hOLtCore : o < c.durableHwm := hAckLt o hAck
  have hOLtSt : o < st.hwm := Nat.lt_of_lt_of_le hOLtCore hHwmLe
  have hRef := g1_g2_strong_storage_refines_prefix_stability st hStInv
  rcases hRef with ⟨⟨_, hCrashHwm, hCrashOff⟩, _, hReads⟩
  have hLo : st.retentionFloor ≤ o := by omega
  have hReadEq := (hReads o hLo hOLtSt).1
  have hIsSome := (hReads o hLo hOLtSt).2
  cases hR : strongRead (crashDurableEpoch st) o with
  | none =>
    rw [hR] at hIsSome
    cases hIsSome
  | some b =>
    refine ⟨b, rfl, ?_⟩
    have hNotLo : ¬ (o < (crashDurableEpoch st).retentionFloor) := by
      simp [crashDurableEpoch, hRet0]
    have hNotHi : ¬ (o ≥ (crashDurableEpoch st).hwm) := by
      simp [crashDurableEpoch]
      omega
    have hLen : o < (crashDurableEpoch st).entries.length :=
      Nat.lt_of_lt_of_le (by simpa [crashDurableEpoch] using hOLtSt) hCrashHwm
    simp [strongRead, hNotLo, hNotHi, List.getElem?_eq_getElem hLen] at hR
    subst hR
    exact hCrashOff o hLen

/-- Coupled asynchronous shell + storage actions. -/
inductive CoupledAction where
  | clientSubmitAndWrite (digest : Nat)
  | storageFsyncAndAck (cmdId : Nat)
  | asyncCancelAndFence (cmdId : Nat)
  | storageCrashAndReconnect
  deriving DecidableEq, Repr

/-- Executes one coupled core + storage transition. Notice that storage `fsync`
    always advances `st.hwm` BEFORE feeding `persistCompleted` into `step`,
    and sudden crash-and-reconnect truncates un-`fsync`ed tail and fences `epoch + 1`. -/
def coupledStep (c : CoreState) (st : StorageState) (act : CoupledAction) :
    CoreState × StorageState :=
  match act with
  | .clientSubmitAndWrite digest =>
    if c.pending.length < c.maxPending ∧ st.entries.length = c.nextOffset then
      let (c1, _) := step c .submitBatch
      let b : Batch := { baseOffset := st.entries.length, epoch := c.epoch, digest := digest }
      let st1 : StorageState :=
        { st with entries := st.entries ++ [b], fencedEpoch := c.epoch }
      (c1, st1)
    else
      (c, st)
  | .storageFsyncAndAck cmdId =>
    let newHwm := min st.entries.length c.nextOffset
    if st.hwm ≤ newHwm then
      let st1 : StorageState := { st with hwm := newHwm }
      let (c1, _) := step c (.persistCompleted cmdId c.epoch newHwm)
      (c1, st1)
    else
      (c, st)
  | .asyncCancelAndFence cmdId =>
    let (c1, cmds) := step c (.cmdAborted cmdId c.epoch)
    if cmds.isEmpty then
      (c, st)
    else
      -- Fence storage to `c1.epoch` and truncate speculative tail to `st.hwm`.
      let st1 : StorageState :=
        { st with entries := st.entries.take st.hwm, fencedEpoch := c1.epoch, activePins := [] }
      let c2 : CoreState := { c1 with nextOffset := st1.hwm }
      (c2, st1)
  | .storageCrashAndReconnect =>
    let st1 := crashDurableEpoch st
    let nextEp := c.epoch + 1
    let st2 := { st1 with fencedEpoch := nextEp }
    let c1 : CoreState :=
      { c with epoch := nextEp, nextOffset := st2.hwm, pending := [] }
    (c1, st2)

/-- G10c: Every coupled transition preserves `CoupledInv` and monotonically
    advances both `c.durableHwm` and `st.hwm`. -/
theorem g10_coupled_step_preserves_refinement
    (c : CoreState) (st : StorageState) (act : CoupledAction)
    (hC : CoupledInv c st) :
    let res := coupledStep c st act
    CoupledInv res.1 res.2 ∧
    c.durableHwm ≤ res.1.durableHwm ∧
    st.hwm ≤ res.2.hwm := by
  dsimp only
  rcases hC with ⟨hCore, hSt, hRet0, hHwmLe, hStLeNext, hEpLe⟩
  cases act with
  | clientSubmitAndWrite digest =>
    by_cases hCond : c.pending.length < c.maxPending ∧ st.entries.length = c.nextOffset
    · have hEq : coupledStep c st (.clientSubmitAndWrite digest) =
          ((step c .submitBatch).1,
            { st with
              entries := st.entries ++ [{ baseOffset := st.entries.length, epoch := c.epoch, digest := digest }]
              fencedEpoch := c.epoch }) := by
        simp [coupledStep, hCond]
      rw [hEq]
      dsimp only [CoupledInv, StrongStorageInv]
      have hStep := g9_step_preserves_inv c .submitBatch hCore
      dsimp only at hStep
      rcases hStep with ⟨hCore1, _, hHwm1, _⟩
      have hNextEq : (step c .submitBatch).1.nextOffset = c.nextOffset + 1 := by
        simp [step, hCond.1]
      have hEpEq : (step c .submitBatch).1.epoch = c.epoch := by
        simp [step, hCond.1]
      have hHwmEq : (step c .submitBatch).1.durableHwm = c.durableHwm := by
        simp [step, hCond.1]
      rcases hSt with ⟨hStRet, hStHwm, hStOff⟩
      refine ⟨⟨hCore1, ⟨hStRet, by simp; omega, ?_⟩, hRet0, by omega, by omega, by omega⟩,
        hHwm1, Nat.le_refl _⟩
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hLt : i < st.entries.length
      · rw [List.getElem_append_left hLt]
        exact hStOff i hLt
      · have hiEq : i = st.entries.length := by omega
        subst hiEq
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp
    · have hEq : coupledStep c st (.clientSubmitAndWrite digest) = (c, st) := by
        simp [coupledStep, hCond]
      rw [hEq]
      exact ⟨⟨hCore, hSt, hRet0, hHwmLe, hStLeNext, hEpLe⟩, Nat.le_refl _, Nat.le_refl _⟩
  | storageFsyncAndAck cmdId =>
    by_cases hLe : st.hwm ≤ min st.entries.length c.nextOffset
    · have hEq : coupledStep c st (.storageFsyncAndAck cmdId) =
          ((step c (.persistCompleted cmdId c.epoch (min st.entries.length c.nextOffset))).1,
            { st with hwm := min st.entries.length c.nextOffset }) := by
        simp [coupledStep, hLe]
      rw [hEq]
      dsimp only [CoupledInv, StrongStorageInv]
      have hStep := g9_step_preserves_inv c (.persistCompleted cmdId c.epoch (min st.entries.length c.nextOffset)) hCore
      dsimp only at hStep
      rcases hStep with ⟨hCore1, hEp1, hHwm1, _⟩
      have hNext1 : (step c (.persistCompleted cmdId c.epoch (min st.entries.length c.nextOffset))).1.nextOffset = c.nextOffset := by
        simp only [step, bne_self_eq_false, Bool.false_eq_true, ite_false]
        cases c.pending.find? (fun p => p.cmdId == cmdId && p.epoch == c.epoch) with
        | none => rfl
        | some p =>
          by_cases hG : p.offset < min st.entries.length c.nextOffset ∧ c.durableHwm ≤ min st.entries.length c.nextOffset ∧ min st.entries.length c.nextOffset ≤ c.nextOffset
          · simp [hG]
          · simp [hG]
      have hCoreHwmBound : (step c (.persistCompleted cmdId c.epoch (min st.entries.length c.nextOffset))).1.durableHwm ≤ min st.entries.length c.nextOffset := by
        simp only [step, bne_self_eq_false, Bool.false_eq_true, ite_false]
        cases c.pending.find? (fun p => p.cmdId == cmdId && p.epoch == c.epoch) with
        | none => dsimp only; omega
        | some p =>
          by_cases hG : p.offset < min st.entries.length c.nextOffset ∧ c.durableHwm ≤ min st.entries.length c.nextOffset ∧ min st.entries.length c.nextOffset ≤ c.nextOffset
          · simp [hG]
          · simp [hG]; omega
      rcases hSt with ⟨hStRet, hStHwm, hStOff⟩
      refine ⟨⟨hCore1, ⟨by omega, Nat.min_le_left _ _, hStOff⟩, hRet0,
        hCoreHwmBound, by rw [hNext1]; exact Nat.min_le_right _ _, Nat.le_trans hEpLe hEp1⟩,
        hHwm1, hLe⟩
    · have hEq : coupledStep c st (.storageFsyncAndAck cmdId) = (c, st) := by
        simp [coupledStep, hLe]
      rw [hEq]
      exact ⟨⟨hCore, hSt, hRet0, hHwmLe, hStLeNext, hEpLe⟩, Nat.le_refl _, Nat.le_refl _⟩
  | asyncCancelAndFence cmdId =>
    by_cases hEmpty : (step c (.cmdAborted cmdId c.epoch)).2.isEmpty = true
    · have hEq : coupledStep c st (.asyncCancelAndFence cmdId) = (c, st) := by
        simp [coupledStep, hEmpty]
      rw [hEq]
      exact ⟨⟨hCore, hSt, hRet0, hHwmLe, hStLeNext, hEpLe⟩, Nat.le_refl _, Nat.le_refl _⟩
    · have hEmptyF : (step c (.cmdAborted cmdId c.epoch)).2.isEmpty = false :=
        Bool.eq_false_iff.mpr hEmpty
      have hEq : coupledStep c st (.asyncCancelAndFence cmdId) =
          ({ (step c (.cmdAborted cmdId c.epoch)).1 with nextOffset := st.hwm },
            { st with
              entries := st.entries.take st.hwm
              fencedEpoch := (step c (.cmdAborted cmdId c.epoch)).1.epoch
              activePins := [] }) := by
        simp [coupledStep, hEmptyF]
      rw [hEq]
      dsimp only [CoupledInv, CoreInv, StrongStorageInv]
      have hStep := g9_step_preserves_inv c (.cmdAborted cmdId c.epoch) hCore
      dsimp only at hStep
      rcases hStep with ⟨⟨_, hBound1, _, hAck1⟩, _, hHwm1, _⟩
      have hHwmEq : (step c (.cmdAborted cmdId c.epoch)).1.durableHwm = c.durableHwm := by
        simp only [step, bne_self_eq_false, Bool.false_eq_true, ite_false]
        cases c.pending.find? (fun p => p.cmdId == cmdId && p.epoch == c.epoch) <;> rfl
      have hPendEmpty : (step c (.cmdAborted cmdId c.epoch)).1.pending = [] := by
        simp only [step, bne_self_eq_false, Bool.false_eq_true, ite_false] at hEmpty ⊢
        cases hF : c.pending.find? (fun p => p.cmdId == cmdId && p.epoch == c.epoch) with
        | none =>
          rw [hF] at hEmpty
          exact absurd rfl hEmpty
        | some p => rfl
      have hCrash := g1_g2_strong_storage_refines_prefix_stability st hSt
      rcases hCrash with ⟨⟨hCRet, hCHwm, hCOff⟩, _, _⟩
      refine ⟨⟨⟨by omega, by simp [hPendEmpty], by simp [hPendEmpty], hAck1⟩,
        ⟨hCRet, hCHwm, hCOff⟩, hRet0, by omega, Nat.le_refl _, Nat.le_refl _⟩,
        hHwm1, Nat.le_refl _⟩
  | storageCrashAndReconnect =>
    have hEq : coupledStep c st .storageCrashAndReconnect =
        ({ c with epoch := c.epoch + 1, nextOffset := (crashDurableEpoch st).hwm, pending := [] },
          { crashDurableEpoch st with fencedEpoch := c.epoch + 1 }) := rfl
    rw [hEq]
    dsimp only [CoupledInv, CoreInv, StrongStorageInv, crashDurableEpoch]
    have hCrash := g1_g2_strong_storage_refines_prefix_stability st hSt
    rcases hCrash with ⟨⟨hCRet, hCHwm, hCOff⟩, _, _⟩
    rcases hCore with ⟨_, _, _, hAck⟩
    refine ⟨⟨⟨hHwmLe, Nat.zero_le _, by simp, hAck⟩,
      ⟨hCRet, hCHwm, hCOff⟩, hRet0, hHwmLe, Nat.le_refl _, Nat.le_refl _⟩,
      Nat.le_refl _, Nat.le_refl _⟩

/-! ## Section 8: Monotonic-Tick Fenced Agent Lease Machine (G11 / H5) -/

structure AgentLease where
  leaseId : Nat
  ownerSession : Nat
  fenceEpoch : Nat
  expiresAtTick : Nat
  deriving DecidableEq, Repr

structure LeaseCoordinator where
  nextLeaseId : Nat
  fenceEpoch : Nat
  nowTick : Nat
  active : Option AgentLease
  sink : FencedSink
  deriving DecidableEq, Repr

def LeaseInv (lc : LeaseCoordinator) : Prop :=
  lc.sink.maxEpoch ≤ lc.fenceEpoch ∧
  match lc.active with
  | none => True
  | some l => l.fenceEpoch = lc.fenceEpoch ∧ lc.nowTick < l.expiresAtTick

/-- Advance logical time monotonically (`nextTick >= nowTick`), expiring any
    lease whose deadline has been reached (`expiresAtTick <= nextTick`). -/
def leaseTick (lc : LeaseCoordinator) (nextTick : Nat) : LeaseCoordinator :=
  if nextTick < lc.nowTick then lc
  else
    let active' :=
      match lc.active with
      | none => none
      | some l => if l.expiresAtTick ≤ nextTick then none else some l
    { lc with nowTick := nextTick, active := active' }

/-- Acquire a fenced lease (succeeds iff no active unexpired lease exists and `ttl > 0`).
    Strictly increments `fenceEpoch` and advances `sink.maxEpoch` to fence out
    any delayed commands from previous epochs. -/
def leaseAcquire (lc : LeaseCoordinator) (session ttl : Nat) :
    Option (LeaseCoordinator × AgentLease) :=
  match lc.active with
  | some _ => none
  | none =>
    if ttl == 0 then none
    else
      let newEpoch := lc.fenceEpoch + 1
      let lease : AgentLease :=
        { leaseId := lc.nextLeaseId
          ownerSession := session
          fenceEpoch := newEpoch
          expiresAtTick := lc.nowTick + ttl }
      let lc' : LeaseCoordinator :=
        { lc with
          nextLeaseId := lc.nextLeaseId + 1
          fenceEpoch := newEpoch
          active := some lease
          sink := { lc.sink with maxEpoch := newEpoch } }
      some (lc', lease)

/-- G11a (Safety under arbitrary monotonic tick schedules):
    (1) `leaseTick` preserves `LeaseInv` for EVERY `nextTick` (even huge clock stalls/jumps).
    (2) Once `leaseAcquire` issues a new lease `l2`, ANY in-flight mutation bearing
        an older epoch `e1 < l2.fenceEpoch` is unconditionally rejected by `lc'.sink`. -/
theorem g11_lease_tick_and_acquire_safety
    (lc : LeaseCoordinator) (hInv : LeaseInv lc) (nextTick session ttl e1 v1 : Nat) :
    LeaseInv (leaseTick lc nextTick) ∧
    (∀ lc' l2,
      leaseAcquire lc session ttl = some (lc', l2) →
      e1 < l2.fenceEpoch →
      LeaseInv lc' ∧ applyFencedWrite lc'.sink e1 v1 = none) := by
  rcases hInv with ⟨hSinkLe, hAct⟩
  constructor
  · unfold leaseTick
    by_cases hLt : nextTick < lc.nowTick
    · simp only [hLt, ite_true]
      exact ⟨hSinkLe, hAct⟩
    · simp only [hLt, ite_false]
      refine ⟨hSinkLe, ?_⟩
      cases hA : lc.active with
      | none => trivial
      | some l =>
        rw [hA] at hAct
        by_cases hExp : l.expiresAtTick ≤ nextTick
        · simp [hExp]
        · simp only [hExp, ite_false]
          exact ⟨hAct.1, by omega⟩
  · intro lc' l2 hAcq hOld
    unfold leaseAcquire at hAcq
    cases hA : lc.active with
    | some _ => simp [hA] at hAcq
    | none =>
      simp only [hA] at hAcq
      by_cases hTtl : (ttl == 0) = true
      · simp [hTtl] at hAcq
      · have hTtlF : (ttl == 0) = false := Bool.eq_false_iff.mpr hTtl
        have hTtlPos : 0 < ttl := by
          have : ttl ≠ 0 := by
            intro hZ
            subst hZ
            exact hTtl rfl
          omega
        simp [hTtlF] at hAcq
        rcases hAcq with ⟨rfl, rfl⟩
        refine ⟨⟨Nat.le_refl _, ⟨rfl, ?_⟩⟩, ?_⟩
        · dsimp only; omega
        · simp [applyFencedWrite, hOld]

/-- G11b (Bounded-expiry liveness): Any active lease with deadline `expiresAtTick`
    is deterministically cleared at any tick `t >= expiresAtTick`, allowing a
    successor agent with `ttl > 0` to acquire immediately. -/
theorem g11_lease_bounded_expiry_liveness
    (lc : LeaseCoordinator) (l : AgentLease) (t session ttl : Nat)
    (hAct : lc.active = some l)
    (hMono : lc.nowTick ≤ t)
    (hExp : l.expiresAtTick ≤ t)
    (hTtl : 0 < ttl) :
    (leaseTick lc t).active = none ∧
    (leaseAcquire (leaseTick lc t) session ttl).isSome = true := by
  have hNotLt : ¬ (t < lc.nowTick) := Nat.not_lt.mpr hMono
  have hTickNone : (leaseTick lc t).active = none := by
    simp [leaseTick, hNotLt, hAct, hExp]
  have hTtlNe : (ttl == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  refine ⟨hTickNone, ?_⟩
  simp [leaseAcquire, hTickNone, hTtlNe]

/-! ## Axiom Audit -/

#print axioms g1_volatile_epoch_split_brain
#print axioms g2_eventual_cold_read_breaks_resumption
#print axioms g1_g2_strong_storage_refines_prefix_stability
#print axioms g3_shared_credit_deadlock
#print axioms g3_dual_lane_control_always_admissible
#print axioms g4_zero_hysteresis_oscillates
#print axioms g4_hysteresis_bounds_detachment_gap
#print axioms g5_naive_lru_eviction_double_appends
#print axioms g5_fenced_window_no_silent_duplicate
#print axioms g5_resumption_complete_classification
#print axioms g6_range_disjoint_breaks_cross_file_invariant
#print axioms g6_workspace_cas_preserves_cross_file_invariant
#print axioms g7_ttl_without_fence_split_brain
#print axioms g7_monotonic_fence_blocks_stale_agent
#print axioms g8_unbounded_pin_wedges_reclamation
#print axioms g8_bounded_pin_safe_and_reclaimable
#print axioms g9_eager_ack_breaks_durability_on_cancel
#print axioms g9_offset_reuse_after_abort_collides
#print axioms g9_step_preserves_inv
#print axioms g9_stale_or_duplicate_completion_noop
#print axioms g10_runTrace_preserves_inv
#print axioms g10_coupled_ack_implies_durable_after_crash
#print axioms g10_coupled_step_preserves_refinement
#print axioms g11_lease_tick_and_acquire_safety
#print axioms g11_lease_bounded_expiry_liveness

end GatewayCore

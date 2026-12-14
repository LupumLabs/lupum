import Desc.Vave.Funs
import Vav.Funs
import Minerva.Verification.Vave.SequenceCaller

/-! Exact arithmetic observations of every submitted selector in one frozen source, and the
store trace of an actual stopped run.

* `build`, `Profile`, `decode`, `prepared_selected` and `RunReadout`: the selector rows of the
  source, their parity states and the component each actual receipt selects.
* `runCalls`, `cut`, `calls`, `trace` and `trace_eq_iff`: the trace normal form and its
  completeness.
* `runHistory`, `compressFrom` and `runHistory_eq`: a call that reads every earlier cursor parity
  adds nothing.
* `call_outcome`, `run_trace` and `run_epoch_ceiling`: an actual stopped run writes `trace`, and
  over arbitrary states its epoch premise cannot be dropped.
* `EpochRoom`, its preservation lemmas and `run_trace_bounded`: every store operation and every
  lawful invocation keeps `epoch + allowance ≤ U64.max`; that entry bound replaces the epoch
  premise, and the epoch refusal is unreachable from a store with epoch room.
* `run_fenced`, `run_lease_exhausted` and `resume_after_copy`: a resume whose handle is stale,
  foreign, closed or at the last lease pauses at once and leaves the store alone.
* `Rely`, `RelyGap`, `Session`, `run_pause_from`, `session_trace`, `session_trace_same` and
  `session_prefix`: runs that pause, each resumed after other holders' store operations, write
  the unpaused model trace when they stop and its leading writes when they pause.

No native authority, resource, capacity or failure equivalence is asserted. -/

open Aeneas Aeneas.Std Result ControlFlow WP affectio vav_core
open vave.continuation.sequence

namespace Minerva.Verification.Vave.Sequence.Readout

/-- Executable traversal includes unreachable tails and preserves their order. -/
def row (captures : Slice Bool) (tails : List owned.sequence.Tail) (readout : Bool) :
    Result (List Bool) :=
  match tails with
  | [] => ok []
  | tail :: rest => do
    let bit ← owned.continuation.TailView.select
      ⟨tail.operation, tail.template, tail.consumer, captures⟩ () readout
    let bits ← row captures rest readout
    ok (bit :: bits)

/-- Data alone carries no claimed law. Source correspondence requires `build source = ok profile`. -/
structure Profile (source : owned.sequence.Captured) where
  even : List Bool
  odd : List Bool
  deriving DecidableEq

def build (source : owned.sequence.Captured) : Result (Profile source) := do
  let even ← row (alloc.vec.Vec.deref source.captures) source.program.source.tails.val false
  let odd ← row (alloc.vec.Vec.deref source.captures) source.program.source.tails.val true
  ok ⟨even, odd⟩

private theorem bind_ok {A B : Type} (x : Result A) (f : A → Result B) (b : B) :
    (x >>= f) = ok b ↔ ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp

theorem row_length (captures : Slice Bool) (tails : List owned.sequence.Tail)
    (readout : Bool) (bits : List Bool) (actual : row captures tails readout = ok bits) :
    bits.length = tails.length := by
  induction tails generalizing bits with
  | nil =>
    have same : [] = bits := Result.ok.inj actual
    simp [← same]
  | cons tail rest ih =>
    obtain ⟨bit, _, restEq⟩ := (bind_ok _ _ _).mp actual
    obtain ⟨remaining, remainingEq, same⟩ := (bind_ok _ _ _).mp restEq
    have same := Result.ok.inj same
    subst bits
    simpa using ih remaining remainingEq

theorem build_rows (source : owned.sequence.Captured) (profile : Profile source)
    (actual : build source = ok profile) :
    row (alloc.vec.Vec.deref source.captures) source.program.source.tails.val false = ok profile.even ∧
    row (alloc.vec.Vec.deref source.captures) source.program.source.tails.val true = ok profile.odd := by
  obtain ⟨even, he, rest⟩ := (bind_ok _ _ _).mp actual
  obtain ⟨odd, ho, same⟩ := (bind_ok _ _ _).mp rest
  cases Result.ok.inj same
  exact ⟨he, ho⟩

theorem build_lengths (source : owned.sequence.Captured) (profile : Profile source)
    (actual : build source = ok profile) :
    profile.even.length = source.program.source.tails.val.length ∧
    profile.odd.length = source.program.source.tails.val.length := by
  have rows := build_rows source profile actual
  exact ⟨row_length _ _ _ _ rows.1, row_length _ _ _ _ rows.2⟩

private theorem row_total (source : owned.sequence.Captured) (checked : RecordsChecked source)
    (tails : List owned.sequence.Tail) (included : ∀ tail ∈ tails, tail ∈ source.program.source.tails.val)
    (readout : Bool) : ∃ bits, row (alloc.vec.Vec.deref source.captures) tails readout = ok bits := by
  induction tails with
  | nil => exact ⟨[], rfl⟩
  | cons tail rest ih =>
    obtain ⟨recordChecked, values, agree⟩ := checked tail (included tail (by simp))
    obtain ⟨bits, actual⟩ := ih (fun item member => included item (by simp [member]))
    refine ⟨recordChecked.cases.eval
      ((recordChecked.realized.checked.code.recordCode recordChecked.entry).eval values readout) :: bits, ?_⟩
    simp only [row, view_selection_eq tail.operation tail.template tail.consumer recordChecked values
      _ agree () readout, actual, bind_tc_ok]

/-- Checking evidence is eliminated only into a totality proposition, never executable data. -/
theorem build_total (source : owned.sequence.Captured) (checked : RecordsChecked source) :
    ∃ profile, build source = ok profile := by
  obtain ⟨even, he⟩ := row_total source checked _ (fun _ member => member) false
  obtain ⟨odd, ho⟩ := row_total source checked _ (fun _ member => member) true
  exact ⟨⟨even, odd⟩, by simp [build, he, ho]⟩

def odd (n : Nat) : Bool := !(n % 2 == 0)

def output {source : owned.sequence.Captured} (profile : Profile source) (bit : Bool) : List Bool :=
  if bit then profile.odd else profile.even

def observe (source : owned.sequence.Captured) (n : Nat) : Result (List Bool) :=
  row (alloc.vec.Vec.deref source.captures) source.program.source.tails.val (odd n)

theorem observe_eq (source : owned.sequence.Captured) (profile : Profile source)
    (actual : build source = ok profile) (n : Nat) :
    observe source n = ok (output profile (odd n)) := by
  have rows := build_rows source profile actual
  cases value : odd n <;> simp [observe, output, value, rows.1, rows.2]

/-- Equality collapses the entire vector, never an aggregate such as OR. -/
def states {source : owned.sequence.Captured} (profile : Profile source) : Nat :=
  if profile.even = profile.odd then 1 else 2

def State {source : owned.sequence.Captured} (profile : Profile source) := Fin (states profile)

def decode {source : owned.sequence.Captured} (profile : Profile source) (n : Nat) : State profile :=
  ⟨if profile.even = profile.odd then 0 else n % 2, by
    by_cases same : profile.even = profile.odd
    · simp [states, same]
    · simpa [states, same] using Nat.mod_lt n (by decide : 0 < 2)⟩

def step {source : owned.sequence.Captured} (profile : Profile source) (state : State profile)
    (count : Nat) : State profile := decode profile (state.val + count)

def generator {source : owned.sequence.Captured} (profile : Profile source) (state : State profile) :
    State profile := step profile state 1

def out {source : owned.sequence.Captured} (profile : Profile source) (state : State profile) : List Bool :=
  output profile (odd state.val)

theorem decode_value {source : owned.sequence.Captured} (profile : Profile source)
    (state : State profile) : decode profile state.val = state := by
  apply Fin.ext
  have bound := state.isLt
  by_cases same : profile.even = profile.odd
  · simp only [states, same, if_true] at bound
    simp [decode, same, show state.val = 0 by omega]
  · simp only [states, same, if_false] at bound
    simp [decode, same, Nat.mod_eq_of_lt bound]

theorem reachable {source : owned.sequence.Captured} (profile : Profile source)
    (state : State profile) : ∃ n, decode profile n = state :=
  ⟨state.val, decode_value profile state⟩

theorem decode_add {source : owned.sequence.Captured} (profile : Profile source) (n r : Nat) :
    decode profile (n + r) = step profile (decode profile n) r := by
  apply Fin.ext
  by_cases same : profile.even = profile.odd
  · simp [decode, step, same]
  · simp [decode, step, same, Nat.add_mod]

theorem decode_succ {source : owned.sequence.Captured} (profile : Profile source) (n : Nat) :
    decode profile (n + 1) = generator profile (decode profile n) := decode_add profile n 1

theorem step_zero {source : owned.sequence.Captured} (profile : Profile source) (state : State profile) :
    step profile state 0 = state := by simpa [step] using decode_value profile state

theorem step_add {source : owned.sequence.Captured} (profile : Profile source)
    (state : State profile) (r s : Nat) :
    step profile (step profile state r) s = step profile state (r + s) := by
  simpa [step, Nat.add_assoc] using (decode_add profile (state.val + r) s).symm

theorem out_decode {source : owned.sequence.Captured} (profile : Profile source) (n : Nat) :
    out profile (decode profile n) = output profile (odd n) := by
  by_cases same : profile.even = profile.odd
  · simp [out, output, same]
  · simp [out, decode, same, odd]

theorem out_injective {source : owned.sequence.Captured} (profile : Profile source)
    (left right : State profile) : out profile left = out profile right ↔ left = right := by
  have lb := left.isLt
  have rb := right.isLt
  by_cases same : profile.even = profile.odd
  · simp only [states, same, if_true] at lb rb
    have equal : left = right := Fin.ext (by omega)
    simp [equal]
  · simp only [states, same, if_false] at lb rb
    have lc : left.val = 0 ∨ left.val = 1 := by omega
    have rc : right.val = 0 ∨ right.val = 1 := by omega
    constructor
    · intro equal
      apply Fin.ext
      rcases lc with l | l <;> rcases rc with r | r
      · omega
      · exact False.elim (same (by simpa [out, output, odd, l, r] using equal))
      · exact False.elim (same (by simpa [out, output, odd, l, r] using equal.symm))
      · omega
    · rintro rfl
      rfl

/-- Exact for frozen arithmetic addition observations only. -/
theorem decode_exact (source : owned.sequence.Captured) (profile : Profile source)
    (actual : build source = ok profile) (m n : Nat) :
    decode profile m = decode profile n ↔
      ∀ r, observe source (m + r) = observe source (n + r) := by
  constructor
  · intro same r
    rw [observe_eq source profile actual, observe_eq source profile actual,
      ← out_decode, ← out_decode, decode_add, decode_add, same]
  · intro future
    have now := future 0
    simp only [Nat.add_zero, observe_eq source profile actual, Result.ok.injEq,
      ← out_decode] at now
    exact (out_injective profile _ _).mp now

/-- A bounded, first differing component is computed without proof-witness selection. -/
def firstDifference : List Bool → List Bool → Option Nat
  | [], [] => none
  | x :: xs, y :: ys => if x = y then (firstDifference xs ys).map Nat.succ else some 0
  | _, _ => some 0

theorem firstDifference_none (xs ys : List Bool) : firstDifference xs ys = none ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [firstDifference]
  | cons x xs ih =>
    cases ys with
    | nil => simp [firstDifference]
    | cons y ys => by_cases same : x = y <;> simp [firstDifference, same, ih]

theorem firstDifference_some (xs ys : List Bool) (lengths : xs.length = ys.length) (i : Nat)
    (actual : firstDifference xs ys = some i) :
    i < xs.length ∧ xs[i]? ≠ ys[i]? ∧ ∀ j < i, xs[j]? = ys[j]? := by
  induction xs generalizing ys i with
  | nil => cases ys <;> simp_all [firstDifference]
  | cons x xs ih =>
    cases ys with
    | nil => simp at lengths
    | cons y ys =>
      have shorter : xs.length = ys.length := by simpa using lengths
      by_cases same : x = y
      · simp only [firstDifference, if_pos same, Option.map_eq_some_iff] at actual
        obtain ⟨k, found, rfl⟩ := actual
        obtain ⟨bound, differs, prior⟩ := ih ys shorter k found
        refine ⟨by simpa using Nat.succ_lt_succ bound, by simpa using differs, ?_⟩
        intro j before
        cases j with
        | zero => simp [same]
        | succ j => simpa using prior j (by omega)
      · have zero : i = 0 := by simpa [firstDifference, same] using actual.symm
        subst i
        exact ⟨by simp, by simpa using same, by simp⟩

theorem distinguishing_component (source : owned.sequence.Captured) (profile : Profile source)
    (actual : build source = ok profile) (sensitive : profile.even ≠ profile.odd) :
    ∃ i, firstDifference profile.even profile.odd = some i ∧
      i < source.program.source.tails.val.length ∧ profile.even[i]? ≠ profile.odd[i]? ∧
      ∀ j < i, profile.even[j]? = profile.odd[j]? := by
  have lengths := build_lengths source profile actual
  cases found : firstDifference profile.even profile.odd with
  | none => exact False.elim (sensitive ((firstDifference_none _ _).mp found))
  | some i =>
    obtain ⟨bound, different, prior⟩ := firstDifference_some _ _ (lengths.1.trans lengths.2.symm) i found
    exact ⟨i, rfl, by simpa [lengths.1] using bound, different, prior⟩

private theorem row_select (captures : Slice Bool) (tails : List owned.sequence.Tail)
    (readout : Bool) (bits : List Bool) (actual : row captures tails readout = ok bits)
    (index : Nat) (tail : owned.sequence.Tail) (fetched : tails[index]? = some tail) (bit : Bool) :
    owned.continuation.TailView.select
      ⟨tail.operation, tail.template, tail.consumer, captures⟩ () readout = ok bit ↔
      bits[index]? = some bit := by
  induction tails generalizing bits index with
  | nil => simp at fetched
  | cons head rest ih =>
    obtain ⟨selected, selectedEq, restEq⟩ := (bind_ok _ _ _).mp actual
    obtain ⟨remaining, remainingEq, same⟩ := (bind_ok _ _ _).mp restEq
    cases Result.ok.inj same
    cases index with
    | zero =>
      have equal : head = tail := by simpa using fetched
      subst head
      simp [selectedEq]
    | succ index => simpa using ih remaining remainingEq index (by simpa using fetched)

/-- Unit is an executable dummy witness because the generated selector ignores its witness. -/
theorem select_witness {W : Type} (source : owned.sequence.Captured) (checked : RecordsChecked source)
    (tail : owned.sequence.Tail) (member : tail ∈ source.program.source.tails.val)
    (witness : W) (readout : Bool) :
    owned.continuation.TailView.select
      ⟨tail.operation, tail.template, tail.consumer, alloc.vec.Vec.deref source.captures⟩ witness readout =
    owned.continuation.TailView.select
      ⟨tail.operation, tail.template, tail.consumer, alloc.vec.Vec.deref source.captures⟩ () readout := by
  obtain ⟨recordChecked, values, agree⟩ := checked tail member
  rw [view_selection_eq tail.operation tail.template tail.consumer recordChecked values _ agree witness readout,
    view_selection_eq tail.operation tail.template tail.consumer recordChecked values _ agree () readout]

set_option backward.isDefEq.respectTransparency false in
/-- The actual receipt snapshot supplies the Nat count; neither the caller nor the profile chooses it. -/
theorem prepared_selected (prepared : Prepared) (checked : RecordsChecked prepared.source)
    (profile : Profile prepared.source) (built : build prepared.source = ok profile)
    (index : Usize) (receipt : desc.prepared.Receipt) (state : desc.State)
    (within : index.val < prepared.source.program.source.tails.val.length)
    (snapshot : receipt.outcome.resource = some state) (bit : Bool) :
    Prepared.selected prepared index receipt = ok bit ↔
      (out profile (decode profile state.prefix.val.length))[index.val]? = some bit := by
  let tail := prepared.source.program.source.tails.val[index.val]
  have member : tail ∈ prepared.source.program.source.tails.val := List.getElem_mem within
  have fetched := Desc.vec_index prepared.source.program.source.tails index within
  have test : index < alloc.vec.Vec.len prepared.source.program.source.tails := by simpa using within
  have rows := build_rows prepared.source profile built
  have observed : row (alloc.vec.Vec.deref prepared.source.captures)
      prepared.source.program.source.tails.val (odd state.prefix.val.length) =
      ok (output profile (odd state.prefix.val.length)) := by
    cases odd state.prefix.val.length <;> simp [output, rows.1, rows.2]
  have selected := row_select _ _ _ _ observed index.val tail (by simp [tail, within]) bit
  rw [← select_witness prepared.source checked tail member receipt] at selected
  simpa [Prepared.selected, vav.owned.sequence.Captured.tail, owned.sequence.Captured.tail,
    test, if_true, fetched, owned.continuation.TailView.new, bind_tc_ok,
    desc.prepared.Receipt.impl.outcome, snapshot, core.num.Usize.is_multiple_of,
    UScalar.is_multiple_of, vav.owned.continuation.TailView.select, alloc.vec.Vec.len_val,
    out_decode, odd, tail] using selected

set_option backward.isDefEq.respectTransparency false in
/-- An unfinished noninitial cut retains the component selected by its last actual receipt. -/
theorem cut_selected (prepared : Prepared) (checked : RecordsChecked prepared.source)
    (profile : Profile prepared.source) (built : build prepared.source = ok profile)
    (entry : desc.Handle) (history : List desc.prepared.Receipt) (residual : Residual)
    (cut : AtCut prepared entry history residual) (last : desc.prepared.Receipt)
    (latest : history.getLast? = some last) (state : desc.State)
    (snapshot : last.outcome.resource = some state)
    (unfinished : residual.next.val < prepared.tails.val.length + 1) :
    (out profile (decode profile state.prefix.val.length))[residual.next.val - 1]? =
      some residual.selected := by
  have positive : 0 < residual.next.val := by
    have nonempty : history ≠ [] := by intro empty; simp [empty] at latest
    have : 0 < history.length := List.length_pos_iff.mpr nonempty
    have cursor := cut.index
    omega
  obtain ⟨index, subtracted, value⟩ := spec_imp_exists
    (Usize.sub_spec (x := residual.next) (y := 1#usize) (by scalar_tac))
  have value : index.val = residual.next.val - 1 := by simpa using value.1
  have sizes := congrArg List.length cut.compiled.2.2.1
  simp only [List.length_map] at sizes
  have within : index.val < prepared.source.program.source.tails.val.length := by omega
  have selected := cut.selected last latest unfinished
  simp only [subtracted, bind_tc_ok] at selected
  simpa only [value] using (prepared_selected prepared checked profile built index last state within snapshot
    residual.selected).mp selected

/-- This is exactly the selection premise of an eligible `Run.continued` branch.
The final successful call, refusal and fault branches do not promise a new selection. -/
theorem continued_selected (prepared : Prepared) (checked : RecordsChecked prepared.source)
    (profile : Profile prepared.source) (built : build prepared.source = ok profile)
    (cursor advanced count : Usize) (receipt : desc.prepared.Receipt) (state : desc.State)
    (size : count.val = prepared.source.program.source.tails.val.length + 1)
    (distance : advanced.val = cursor.val + 1) (eligible : advanced.val < count.val)
    (snapshot : receipt.outcome.resource = some state) (selected : Bool)
    (selection : advanced.val < count.val → Prepared.selected prepared cursor receipt = ok selected) :
    (out profile (decode profile state.prefix.val.length))[cursor.val]? = some selected := by
  exact (prepared_selected prepared checked profile built cursor receipt state (by omega) snapshot selected).mp
    (selection eligible)

/-- A proposition over the actual run proof. Only eligible continuing nodes select a new component. -/
inductive RunReadout {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} (prepared : Prepared) (profile : Profile prepared.source) :
    {residual : Residual} → {before : desc.Store} → {provider : I} → {progress : Progress E} →
    {after : desc.Store} → {final : I} → {receipts : List desc.prepared.Receipt} → {attempts : Nat} →
    Run invoker limits residual before provider progress after final receipts attempts → Prop
  | completed (residual : Residual) (store : desc.Store) (provider : I) (count : Usize)
      (size : Prepared.invocations residual.prepared = ok count) (finished : ¬ residual.next < count)
      (kept : residual.prepared = prepared) :
      RunReadout prepared profile (Run.completed residual store provider count size finished)
  | denied (residual : Residual) (store : desc.Store) (provider : I)
      (count : Usize) (program : desc.Program) (after : desc.Store) (next : I)
      (error : desc.prepared.PrepareError E)
      (size : Prepared.invocations residual.prepared = ok count) (within : residual.next < count)
      (picked : Residual.pending residual = ok program)
      (call : invoker.invoke provider store program residual.attempted limits = ok (.Err error, next, after))
      (kept : residual.prepared = prepared) :
      RunReadout prepared profile (Run.denied residual store provider count program after next error size within picked call)
  | stopped (residual : Residual) (store : desc.Store) (provider : I)
      (count index : Usize) (program : desc.Program) (after : desc.Store) (next : I)
      (receipt : desc.prepared.Receipt) (stop : Stop)
      (size : Prepared.invocations residual.prepared = ok count) (within : residual.next < count)
      (length : residual.journal.slots.val.length = count.val) (filled : residual.journal.filled = residual.next)
      (advance : residual.next + 1#usize = ok index) (distance : index.val = residual.next.val + 1)
      (picked : Residual.pending residual = ok program)
      (call : invoker.invoke provider store program residual.attempted limits = ok (.Ok receipt, next, after))
      (tagged : (stop = .Refused ∧ receipt.outcome.tag = .Refusal) ∨
        (stop = .Faulted ∧ receipt.outcome.tag = .Fault))
      (kept : residual.prepared = prepared) :
      RunReadout prepared profile (Run.stopped residual store provider count index program after next receipt stop size within length filled advance distance picked call tagged)
  | continued (residual : Residual) (store : desc.Store) (provider : I)
      (count index : Usize) (program : desc.Program) (middle : desc.Store) (next : I)
      (receipt : desc.prepared.Receipt) (owner : desc.Handle) (selected : Bool)
      (progress : Progress E) (after : desc.Store) (final : I)
      (receipts : List desc.prepared.Receipt) (attempts : Nat)
      (size : Prepared.invocations residual.prepared = ok count) (within : residual.next < count)
      (length : residual.journal.slots.val.length = count.val) (filled : residual.journal.filled = residual.next)
      (advance : residual.next + 1#usize = ok index) (distance : index.val = residual.next.val + 1)
      (picked : Residual.pending residual = ok program)
      (call : invoker.invoke provider store program residual.attempted limits = ok (.Ok receipt, next, middle))
      (tagged : receipt.outcome.tag = .Ok) (returned : receipt.owner = some owner)
      (selection : index.val < count.val → Prepared.selected residual.prepared residual.next receipt = ok selected)
      (finished : count.val ≤ index.val → selected = residual.selected)
      (tail : Run invoker limits (nextResidual residual index selected owner receipt) middle next
        progress after final receipts attempts)
      (kept : residual.prepared = prepared)
      (observed : ∀ state, receipt.outcome.resource = some state → index.val < count.val →
        (out profile (decode profile state.prefix.val.length))[residual.next.val]? = some selected)
      (tailReadout : RunReadout prepared profile tail) :
      RunReadout prepared profile (Run.continued residual store provider count index program middle next receipt owner selected progress after final receipts attempts size within length filled advance distance picked call tagged returned selection finished tail)

/-- Every continued node of this actual run has the component computed from its actual snapshot. -/
theorem run_readout {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {residual : Residual} {before after : desc.Store}
    {provider final : I} {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (prepared : Prepared) (compiled : Compiled prepared) (kept : residual.prepared = prepared)
    (checked : RecordsChecked prepared.source) (profile : Profile prepared.source)
    (built : build prepared.source = ok profile) : RunReadout prepared profile run := by
  induction run with
  | completed residual store provider count size finished =>
    exact .completed residual store provider count size finished kept
  | denied residual store provider count program after next error size within picked call =>
    exact .denied residual store provider count program after next error size within picked call kept
  | stopped residual store provider count index program after next receipt stop size within length filled advance distance picked call tagged =>
    exact .stopped residual store provider count index program after next receipt stop size within length filled advance distance picked call tagged kept
  | continued current store provider count index program middle next receipt owner selected
      progress after final receipts attempts size within length filled advance distance picked call tagged
      returned selection finished tail ih =>
    obtain ⟨actualCount, actualSize, countValue, _⟩ := compiled_count prepared compiled
    have counts : actualCount = count := Result.ok.inj
      (actualSize.symm.trans (by simpa only [kept] using size))
    have countValue : count.val = prepared.source.program.source.tails.val.length + 1 := by
      simpa only [counts, compiled.2.2.1, List.length_map] using countValue
    refine .continued current store provider count index program middle next receipt owner selected
      progress after final receipts attempts size within length filled advance distance picked call tagged
      returned selection finished tail kept ?_ (ih (by simpa only [nextResidual] using kept))
    intro state snapshot eligible
    exact continued_selected prepared checked profile built current.next index count receipt state countValue
      distance eligible snapshot selected (by simpa only [kept] using selection)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual returning caller fixes source, captures, prepared plan, run and readout together. -/
theorem caller_readout {S I E : Type} (storage : Storage S) (contents : StorageContents storage)
    (invoker : vave.continuation.protected.Invoker I E) (law : InvocationLaw invoker)
    (raw : owned.sequence.Source) (limit : Usize) (captures : alloc.vec.Vec Bool)
    (checked : RecordsChecked ⟨⟨raw⟩, captures⟩)
    (slot returnedSlot : Option Prepared) (before : desc.Store) (wf : Desc.Wf before)
    (entry : desc.Handle) (limits : desc.prepared.Limits) (initial nextStorage : S)
    (provider final : I) (progress : Progress E) (after : desc.Store)
    (call : sequence_caller_with storage invoker raw limit captures slot before entry limits initial provider =
      ok (.Ok progress, returnedSlot, after, nextStorage, final)) :
    ∃ program captured prepared middle count journal receipts attempts, ∃ profile : Profile prepared.source,
      owned.sequence.Program.admit raw limit = ok (.Ok program) ∧
      owned.sequence.Program.capture program captures = ok (.Ok captured) ∧
      Prepared.new_with storage captured initial = ok (.Ok prepared, middle) ∧
      returnedSlot = some prepared ∧ prepared.source = ⟨⟨raw⟩, captures⟩ ∧
      Compiled prepared ∧ Prepared.invocations prepared = ok count ∧
      Journal.new_with storage count middle = ok (.Ok journal, nextStorage) ∧
      AtCut prepared entry [] ⟨prepared, 0#usize, false, entry, journal⟩ ∧
      (∃ run : Run invoker limits ⟨prepared, 0#usize, false, entry, journal⟩ before provider
        progress after final receipts attempts, RunReadout prepared profile run) ∧
      EndAt prepared entry receipts progress ∧ attempts ≤ count.val ∧
      Desc.Wf after ∧ after.trace.val = before.trace.val ++ receiptTrace receipts ∧
      build prepared.source = ok profile ∧
      (∀ index receipt state, index.val < prepared.source.program.source.tails.val.length →
        receipt.outcome.resource = some state → ∀ bit,
        Prepared.selected prepared index receipt = ok bit ↔
          (out profile (decode profile state.prefix.val.length))[index.val]? = some bit) := by
  obtain ⟨program, captured, prepared, middle, count, journal, receipts, attempts,
    admitted, capturedEq, constructed, slotEq, sourceEq, compiled, size, initialized, cut, run,
    ended, bound, afterWf, trace⟩ := caller_returned storage contents invoker law raw limit captures checked
      slot returnedSlot before wf entry limits initial nextStorage provider final progress after call
  have sourceChecked : RecordsChecked prepared.source := by simpa only [sourceEq] using checked
  obtain ⟨profile, built⟩ := build_total prepared.source sourceChecked
  exact ⟨program, captured, prepared, middle, count, journal, receipts, attempts, profile,
    admitted, capturedEq, constructed, slotEq, sourceEq, compiled, size, initialized, cut,
    ⟨run, run_readout run prepared compiled rfl sourceChecked profile built⟩,
    ended, bound, afterWf, trace, built,
    fun index receipt state within snapshot bit =>
      prepared_selected prepared sourceChecked profile built index receipt state within snapshot bit⟩

/-! ## The trace normal form

What the store sees of a captured source is its first call and, for each tail, the tail's
operation and the two bits it selects, after an even and after an odd cursor. Every call
appends one bit, so tail `i` reads the parity of the start cursor plus `i + 1`. A run stops at
the first call that is not a plain append, or when the allowance is spent. Two sources write
the same word and stop the same way from every start and allowance exactly when their calls
agree through the first stopping call (packet, the trace table). `calls_selected` gives
the bit the model reads for a tail as the component that `RunReadout` records at that snapshot.

`run_trace` states adequacy. An actual run of the generated driver from the initial residual
that stops writes exactly the events of `trace` from the parity and allowance of the entry
state, and stops as that trace ends. Its epoch premise gives the entry epoch room for every
model write; at the ceiling the runtime refuses without writing, which no model result does.
Paused and resumed sessions are covered under `RelyGap` gaps (`session_trace`,
`session_prefix`), and lease exhaustion by `run_lease_exhausted`. Not stated: termination,
wrong-store episodes, the room premise of gaps, and a prefix as long as the epoch. -/

/-- How a run of calls ends. -/
inductive Ending where
  | completed
  | refused
  | faulted
  | exhausted
  deriving DecidableEq

/-- A call as the store sees it: its operation, and the bit it writes after an even and after
an odd cursor. -/
abbrev Call := owned.Operation × Bool × Bool

/-- The model run from a cursor of the given parity with the given allowance: the ending and
the bits written. -/
def runCalls : Bool → Nat → List Call → Ending × List Bool
  | _, _, [] => (.completed, [])
  | _, 0, _ :: _ => (.exhausted, [])
  | parity, allowance + 1, (operation, whenEven, whenOdd) :: rest =>
    match operation with
    | .Append =>
      ((runCalls (!parity) allowance rest).1,
        (if parity then whenOdd else whenEven) :: (runCalls (!parity) allowance rest).2)
    | .RefuseAfterAppend => (.refused, [if parity then whenOdd else whenEven])
    | .FaultAfterAppend => (.faulted, [if parity then whenOdd else whenEven])

/-- The calls through the first that is not a plain append. -/
def cut : List Call → List Call
  | [] => []
  | (operation, whenEven, whenOdd) :: rest =>
    match operation with
    | .Append => (operation, whenEven, whenOdd) :: cut rest
    | .RefuseAfterAppend => [(operation, whenEven, whenOdd)]
    | .FaultAfterAppend => [(operation, whenEven, whenOdd)]

/-- Calls behind the first stopping call never run. -/
theorem runCalls_cut : ∀ (calls : List Call) (parity : Bool) (allowance : Nat),
    runCalls parity allowance (cut calls) = runCalls parity allowance calls
  | [], _, _ => rfl
  | (operation, whenEven, whenOdd) :: rest, parity, 0 => by
    cases operation <;> rfl
  | (operation, whenEven, whenOdd) :: rest, parity, allowance + 1 => by
    cases operation
    · simp only [cut, runCalls, runCalls_cut rest]
    · rfl
    · rfl

/-- The writes are the allowance or the calls through the first stopping call, whichever is
less. -/
theorem runCalls_length : ∀ (calls : List Call) (parity : Bool) (allowance : Nat),
    (runCalls parity allowance calls).2.length = min allowance (cut calls).length
  | [], _, _ => by simp [runCalls, cut]
  | (operation, whenEven, whenOdd) :: rest, parity, 0 => by simp [runCalls]
  | (operation, whenEven, whenOdd) :: rest, parity, allowance + 1 => by
    cases operation
    · simp only [runCalls, cut, List.length_cons, runCalls_length rest]
      omega
    · simp [runCalls, cut]
    · simp [runCalls, cut]

/-- **The normal form is complete.** Two lists of calls run alike from every cursor parity
and allowance exactly when they agree through the first stopping call. -/
theorem runCalls_eq_iff : ∀ (calls calls' : List Call),
    (∀ parity allowance, runCalls parity allowance calls = runCalls parity allowance calls') ↔
      cut calls = cut calls'
  | [], [] => by simp
  | [], _ :: _ => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg Prod.fst (h false 0)
      simp [runCalls] at this
    · rename_i head _
      obtain ⟨operation, whenEven, whenOdd⟩ := head
      cases operation <;> simp [cut] at h
  | _ :: _, [] => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg Prod.fst (h false 0)
      simp [runCalls] at this
    · rename_i head _
      obtain ⟨operation, whenEven, whenOdd⟩ := head
      cases operation <;> simp [cut] at h
  | (operation, whenEven, whenOdd) :: rest, (operation', whenEven', whenOdd') :: rest' => by
    constructor
    · intro h
      have heven := h false 1
      have hodd := h true 1
      have hstep : ∀ parity allowance, runCalls parity (allowance + 1)
          ((operation, whenEven, whenOdd) :: rest) = runCalls parity (allowance + 1)
          ((operation', whenEven', whenOdd') :: rest') := fun parity allowance =>
        h parity (allowance + 1)
      have hz : ∀ (parity : Bool) (l : List Call),
          (runCalls parity 0 l).1 ≠ .refused ∧ (runCalls parity 0 l).1 ≠ .faulted := by
        intro parity l
        cases l <;> simp [runCalls]
      cases operation with
      | Append =>
        cases operation' with
        | Append =>
          simp only [runCalls, Prod.mk.injEq, List.cons.injEq, Bool.false_eq_true, if_false,
            if_true] at heven hodd
          have hrest : ∀ parity allowance,
              runCalls parity allowance rest = runCalls parity allowance rest' := by
            intro parity allowance
            have := hstep (!parity) allowance
            simp only [runCalls, Bool.not_not, Prod.mk.injEq, List.cons.injEq] at this
            exact Prod.ext this.1 this.2.2
          simp only [cut, (runCalls_eq_iff rest rest').mp hrest, heven.2.1, hodd.2.1]
        | RefuseAfterAppend =>
          simp only [runCalls, Prod.mk.injEq] at heven
          exact absurd heven.1 (hz _ _).1
        | FaultAfterAppend =>
          simp only [runCalls, Prod.mk.injEq] at heven
          exact absurd heven.1 (hz _ _).2
      | RefuseAfterAppend =>
        cases operation' with
        | Append =>
          simp only [runCalls, Prod.mk.injEq] at heven
          exact absurd heven.1.symm (hz _ _).1
        | RefuseAfterAppend =>
          simp only [runCalls, Prod.mk.injEq, List.cons.injEq, Bool.false_eq_true, if_false,
            if_true, and_true, true_and] at heven hodd
          simp only [cut, heven, hodd]
        | FaultAfterAppend => simp [runCalls] at heven
      | FaultAfterAppend =>
        cases operation' with
        | Append =>
          simp only [runCalls, Prod.mk.injEq] at heven
          exact absurd heven.1.symm (hz _ _).2
        | RefuseAfterAppend => simp [runCalls] at heven
        | FaultAfterAppend =>
          simp only [runCalls, Prod.mk.injEq, List.cons.injEq, Bool.false_eq_true, if_false,
            if_true, and_true, true_and] at heven hodd
          simp only [cut, heven, hodd]
    · intro h parity allowance
      rw [← runCalls_cut ((operation, whenEven, whenOdd) :: rest), h, runCalls_cut]

/-- The calls of a captured source: the first call, which reads no return and so writes the
same bit after either cursor, then each tail with its two selected bits. -/
def calls {source : owned.sequence.Captured} (profile : Profile source) (first : Bool) :
    List Call :=
  (source.program.source.first.operation, first, first) ::
    List.zipWith (fun (tail : owned.sequence.Tail) (bits : Bool × Bool) => (tail.operation, bits))
      source.program.source.tails.val (profile.even.zip profile.odd)

/-- The model trace of a captured source from a cursor of parity `start`. -/
def trace {source : owned.sequence.Captured} (profile : Profile source) (first start : Bool)
    (allowance : Nat) : Ending × List Bool :=
  runCalls start allowance (calls profile first)

/-- The number of calls through the first stopping call. -/
def effective {source : owned.sequence.Captured} (profile : Profile source) (first : Bool) :
    Nat :=
  (cut (calls profile first)).length

/-- **Writes before running.** A trace writes `min allowance effective` bits, whatever the
start cursor and the inputs behind the profile. -/
theorem trace_length {source : owned.sequence.Captured} (profile : Profile source)
    (first start : Bool) (allowance : Nat) :
    (trace profile first start allowance).2.length = min allowance (effective profile first) :=
  runCalls_length _ _ _

/-- **Equivalence of captured sources.** Two captured sources have the same trace from every
start parity and allowance exactly when their calls agree through the first stopping call:
the same first bit, the same operations, and the same two selector rows up to there. -/
theorem trace_eq_iff {source source' : owned.sequence.Captured} (profile : Profile source)
    (profile' : Profile source') (first first' : Bool) :
    (∀ start allowance,
        trace profile first start allowance = trace profile' first' start allowance) ↔
      cut (calls profile first) = cut (calls profile' first') :=
  runCalls_eq_iff _ _

/-- **The model reads what the run selects.** The bit that the trace gives tail `index` after
a snapshot of `n` written bits is the component that `RunReadout` records for an actual run at
that snapshot. -/
theorem calls_selected {source : owned.sequence.Captured} (profile : Profile source)
    (first : Bool) (n index : Nat) (operation : owned.Operation) (whenEven whenOdd : Bool)
    (member : (calls profile first)[index + 1]? = some (operation, whenEven, whenOdd)) :
    (out profile (decode profile n))[index]? = some (if odd n then whenOdd else whenEven) := by
  rw [out_decode]
  simp only [calls, List.getElem?_cons_succ, List.getElem?_zipWith] at member
  cases htail : source.program.source.tails.val[index]? with
  | none => simp [htail] at member
  | some tail =>
    cases hbits : (profile.even.zip profile.odd)[index]? with
    | none => simp [htail, hbits] at member
    | some bits =>
      simp only [htail, hbits, Option.some.injEq, Prod.mk.injEq] at member
      obtain ⟨-, hb⟩ := member
      have hpair := List.getElem?_zip_eq_some.mp (show (profile.even.zip profile.odd)[index]? =
        some (bits.1, bits.2) from hbits)
      rw [hb] at hpair
      cases odd n <;> simp [output, hpair.1, hpair.2]

/-! ## History adds nothing

A tail of the shipped calculus reads only the parity of the cursor before it. A call that read
the parities of all earlier cursors would gain nothing: every call writes one bit, so those
parities alternate, and its selector is fixed by its depth and the current parity. -/

/-- A call that may read the parities of all earlier cursors, latest first. -/
abbrev HistoryCall := owned.Operation × (List Bool → Bool)

/-- `v, !v, v, ...` of the given length. The cursor parities before a call at depth `d` from a
cursor of parity `v`, latest first, are `alternate (!v) d`. -/
def alternate : Bool → Nat → List Bool
  | _, 0 => []
  | v, n + 1 => v :: alternate (!v) n

/-- The model run in which each call reads the whole history of cursor parities: the current
parity first, then the earlier ones, latest first. Otherwise it is `runCalls`. -/
def runHistory : Bool → List Bool → Nat → List HistoryCall → Ending × List Bool
  | _, _, _, [] => (.completed, [])
  | _, _, 0, _ :: _ => (.exhausted, [])
  | parity, history, allowance + 1, (operation, select) :: rest =>
    match operation with
    | .Append =>
      ((runHistory (!parity) (parity :: history) allowance rest).1,
        select (parity :: history) :: (runHistory (!parity) (parity :: history) allowance rest).2)
    | .RefuseAfterAppend => (.refused, [select (parity :: history)])
    | .FaultAfterAppend => (.faulted, [select (parity :: history)])

/-- Each history call as an ordinary call: its selector at the two alternating histories of its
depth, the call at depth `d` counting from the given depth. -/
def compressFrom : Nat → List HistoryCall → List Call
  | _, [] => []
  | depth, (operation, select) :: rest =>
    (operation, select (false :: alternate true depth), select (true :: alternate false depth)) ::
      compressFrom (depth + 1) rest

/-- **History adds nothing.** At depth `depth` from a cursor of parity `parity` the history is
`alternate (!parity) depth`, and the history run is the ordinary run of the compressed calls. -/
theorem runHistory_eq (calls : List HistoryCall) (parity : Bool) (allowance depth : Nat) :
    runHistory parity (alternate (!parity) depth) allowance calls =
      runCalls parity allowance (compressFrom depth calls) := by
  induction calls generalizing parity allowance depth with
  | nil => simp only [runHistory, compressFrom, runCalls]
  | cons call rest later =>
    obtain ⟨operation, select⟩ := call
    cases allowance with
    | zero => simp only [runHistory, compressFrom, runCalls]
    | succ allowance =>
      have bit : select (parity :: alternate (!parity) depth) =
          if parity then select (true :: alternate false depth)
          else select (false :: alternate true depth) := by
        cases parity <;> rfl
      have tail := later (!parity) allowance (depth + 1)
      simp only [Bool.not_not, alternate] at tail
      cases operation
      · simp only [runHistory, compressFrom, runCalls, tail, bit]
      · simp only [runHistory, compressFrom, runCalls, bit]
      · simp only [runHistory, compressFrom, runCalls, bit]

/-- Two lists of history calls run alike from every start parity and allowance exactly when
their compressed calls agree through the first stopping call. -/
theorem runHistory_eq_iff (calls calls' : List HistoryCall) :
    (∀ parity allowance,
        runHistory parity [] allowance calls = runHistory parity [] allowance calls') ↔
      cut (compressFrom 0 calls) = cut (compressFrom 0 calls') := by
  have start : ∀ (list : List HistoryCall) (parity : Bool) (allowance : Nat),
      runHistory parity [] allowance list = runCalls parity allowance (compressFrom 0 list) :=
    fun list parity allowance => runHistory_eq list parity allowance 0
  simp only [start]
  exact runCalls_eq_iff _ _

/-! ## An actual returning run writes the model trace -/

/-- The store events of a model result on the resource with the given key: one write for each
written bit, then the event of the ending. Completion adds no event. -/
def traceEvents (key : Usize) (result : Ending × List Bool) : List desc.Event :=
  result.2.map (fun bit => .Write key bit) ++
    match result.1 with
    | .completed => []
    | .refused => [.RefuseDomain]
    | .faulted => [.Fault]
    | .exhausted => [.RefuseAllowance]

/-- How the runtime reports a model ending. A refusal after a write and an exhausted allowance
are both `Refused`; the events tell them apart. -/
def endingStop : Ending → Stop
  | .completed => .Completed
  | .refused => .Refused
  | .faulted => .Faulted
  | .exhausted => .Refused

/-- The model run of the calls from position `next` on, at the parity and allowance of the
given state. At position zero it is `trace` from that state. -/
def modelFrom {source : owned.sequence.Captured} (profile : Profile source) (first : Bool)
    (next : Nat) (state : desc.State) : Ending × List Bool :=
  runCalls (odd state.prefix.val.length) state.allowance.val ((calls profile first).drop next)

/-- One more written bit flips the parity. -/
theorem odd_succ (n : Nat) : odd (n + 1) = !odd n := by
  unfold odd
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

/-- Under a successful build there is one call for the first primitive and one for each tail. -/
theorem calls_length {source : owned.sequence.Captured} (profile : Profile source)
    (built : build source = ok profile) (first : Bool) :
    (calls profile first).length = source.program.source.tails.val.length + 1 := by
  have lengths := build_lengths source profile built
  simp [calls, List.length_zipWith, List.length_zip, lengths.1, lengths.2]

/-- A call after the first has the operation of its tail. -/
theorem calls_tail {source : owned.sequence.Captured} (profile : Profile source) (first : Bool)
    (index : Nat) (operation : owned.Operation) (whenEven whenOdd : Bool)
    (member : (calls profile first)[index + 1]? = some (operation, whenEven, whenOdd)) :
    ∃ tail, source.program.source.tails.val[index]? = some tail ∧ tail.operation = operation := by
  simp only [calls, List.getElem?_cons_succ, List.getElem?_zipWith] at member
  cases htail : source.program.source.tails.val[index]? with
  | none => simp [htail] at member
  | some tail =>
    cases hbits : (profile.even.zip profile.odd)[index]? with
    | none => simp [htail, hbits] at member
    | some bits =>
      simp only [htail, hbits, Option.some.injEq, Prod.mk.injEq] at member
      exact ⟨tail, rfl, member.1⟩

/-- An epoch with room for one more increment is below the ceiling. -/
theorem epoch_below (state : desc.State) (room : state.epoch.val + 1 ≤ U64.max) :
    state.epoch ≠ core.num.U64.MAX := by
  intro ceiling
  have value := congrArg UScalar.val ceiling
  simp [core.num.U64.MAX] at value
  have same : U64.max = U64.rMax := by simp [U64.max, U64.rMax, U64.numBits]
  omega

/-- One primitive program, read from its actual provenance: with no allowance it refuses without
writing; at the epoch ceiling it refuses without writing; otherwise it writes its bit, then
returns, refuses or faults as its operation says. -/
theorem primitive_provenance (operation : owned.Operation) (bit : Bool) (state : desc.State)
    (outcome : desc.Outcome)
    (path : Desc.RunProvenance (Desc.Source.primitive operation bit) (Slice.new Bool) state
      outcome) :
    (state.allowance = 0#u64 → outcome.tag = .Refusal ∧ outcome.resource = some state ∧
      outcome.trace.val = [.RefuseAllowance]) ∧
    (state.allowance ≠ 0#u64 → state.epoch = core.num.U64.MAX → outcome.tag = .Refusal ∧
      outcome.resource = some state ∧ outcome.trace.val = [.RefuseEpoch]) ∧
    (state.allowance ≠ 0#u64 → state.epoch ≠ core.num.U64.MAX → ∃ written,
      Desc.AppendTransition state bit written ∧
      (operation = .Append → outcome.tag = .Ok ∧ outcome.resource = some written ∧
        outcome.trace.val = [.Write state.key bit]) ∧
      (operation = .RefuseAfterAppend → outcome.tag = .Refusal ∧ outcome.resource = some written ∧
        outcome.trace.val = [.Write state.key bit, .RefuseDomain]) ∧
      (operation = .FaultAfterAppend → outcome.tag = .Fault ∧ outcome.resource = none ∧
        outcome.trace.val = [.Write state.key bit, .Fault])) := by
  obtain ⟨index, current, prior, stopped, path, complete⟩ := path
  generalize hh : outcome.history.val = history at path
  generalize ht : outcome.trace.val = events at path
  cases path with
  | start => simp [Desc.Source.primitive] at complete
  | returned previous bound action =>
    simp only [Desc.Source.primitive, List.length_singleton, Nat.lt_one_iff] at bound
    cases bound
    cases previous
    obtain ⟨read, readEq, action⟩ := action
    have same : read = bit := by simpa [Desc.Source.primitive, desc.read] using readEq.symm
    subst read
    by_cases zero : state.allowance = 0#u64
    · simp only [zero, ↓reduceIte] at action
      obtain ⟨_, impossible, _⟩ := action
      cases impossible
    · by_cases ceiling : state.epoch = core.num.U64.MAX
      · simp only [zero, ceiling, ↓reduceIte] at action
        obtain ⟨_, impossible, _⟩ := action
        cases impossible
      · simp only [zero, ceiling, ↓reduceIte] at action
        obtain ⟨written, transition, action⟩ := action
        refine ⟨fun h => absurd h zero, fun _ h => absurd h ceiling,
          fun _ _ => ⟨written, transition, ?_⟩⟩
        cases operation with
        | Append =>
          simp only [Desc.Source.primitive, Desc.Source.kind, List.getElem_singleton] at action
          cases action
          refine ⟨fun _ => ⟨complete.2.1, complete.2.2, ?_⟩, nofun, nofun⟩
          simp [Desc.receipt, transition.1]
        | RefuseAfterAppend =>
          simp only [Desc.Source.primitive, Desc.Source.kind, List.getElem_singleton] at action
          obtain ⟨_, impossible, _⟩ := action
          cases impossible
        | FaultAfterAppend =>
          simp only [Desc.Source.primitive, Desc.Source.kind, List.getElem_singleton] at action
          obtain ⟨_, impossible, _⟩ := action
          cases impossible
  | stopped previous bound action =>
    simp only [Desc.Source.primitive, List.length_singleton, Nat.lt_one_iff] at bound
    cases bound
    cases previous
    obtain ⟨tagEq, resourceEq⟩ := complete
    obtain ⟨read, readEq, action⟩ := action
    have same : read = bit := by simpa [Desc.Source.primitive, desc.read] using readEq.symm
    subst read
    by_cases zero : state.allowance = 0#u64
    · simp only [zero, ↓reduceIte] at action
      obtain ⟨terminal, terminalEq, tag, _, resource, trace⟩ := action
      cases terminalEq
      refine ⟨fun _ => ⟨tagEq.trans tag, resourceEq.trans resource, ?_⟩,
        fun h => absurd zero h, fun h => absurd zero h⟩
      simp [trace]
    · by_cases ceiling : state.epoch = core.num.U64.MAX
      · simp only [zero, ceiling, ↓reduceIte] at action
        obtain ⟨terminal, terminalEq, tag, _, resource, trace⟩ := action
        cases terminalEq
        refine ⟨fun h => absurd h zero, fun _ _ => ⟨tagEq.trans tag, resourceEq.trans resource, ?_⟩,
          fun _ h => absurd ceiling h⟩
        simp [trace]
      · simp only [zero, ceiling, ↓reduceIte] at action
        obtain ⟨written, transition, action⟩ := action
        refine ⟨fun h => absurd h zero, fun _ h => absurd h ceiling,
          fun _ _ => ⟨written, transition, ?_⟩⟩
        cases operation with
        | Append =>
          simp only [Desc.Source.primitive, Desc.Source.kind, List.getElem_singleton] at action
          cases action
        | RefuseAfterAppend =>
          simp only [Desc.Source.primitive, Desc.Source.kind, List.getElem_singleton] at action
          obtain ⟨terminal, terminalEq, tag, _, resource, trace⟩ := action
          cases terminalEq
          refine ⟨nofun, fun _ => ⟨tagEq.trans tag, resourceEq.trans resource, ?_⟩,
            nofun⟩
          simp [trace]
        | FaultAfterAppend =>
          simp only [Desc.Source.primitive, Desc.Source.kind, List.getElem_singleton] at action
          obtain ⟨terminal, terminalEq, tag, _, resource, trace⟩ := action
          cases terminalEq
          refine ⟨nofun, nofun,
            fun _ => ⟨tagEq.trans tag, resourceEq.trans resource, ?_⟩⟩
          simp [trace]

/-- **One call.** An actual returning call of a primitive program on a currently owned claim,
read through the existing commit contract and the fresh-ownership frame theorem. -/
theorem call_outcome {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) (provider : I) (before : desc.Store)
    (operation : owned.Operation) (bit : Bool) (origin : Desc.Claim) (frame : List Desc.Claim)
    (limits : desc.prepared.Limits) (receipt : desc.prepared.Receipt) (next : I)
    (after : desc.Store)
    (call : invoker.invoke provider before (Desc.Source.primitive operation bit) origin.handle
      limits = ok (.Ok receipt, next, after))
    (owns : Desc.Owns before (origin :: frame))
    (room : Desc.StoreRunRoom before (Desc.Source.primitive operation bit) origin.state) :
    Desc.RunPost (Desc.Source.primitive operation bit) (Slice.new Bool) origin frame before after
        receipt.outcome receipt.owner ∧
      (origin.state.allowance = 0#u64 → receipt.outcome.tag = .Refusal ∧
        receipt.outcome.resource = some origin.state ∧
        receipt.outcome.trace.val = [.RefuseAllowance]) ∧
      (origin.state.allowance ≠ 0#u64 → origin.state.epoch = core.num.U64.MAX →
        receipt.outcome.tag = .Refusal ∧ receipt.outcome.resource = some origin.state ∧
        receipt.outcome.trace.val = [.RefuseEpoch]) ∧
      (origin.state.allowance ≠ 0#u64 → origin.state.epoch ≠ core.num.U64.MAX → ∃ written,
        Desc.AppendTransition origin.state bit written ∧
        (operation = .Append → receipt.outcome.tag = .Ok ∧
          receipt.outcome.resource = some written ∧
          receipt.outcome.trace.val = [.Write origin.state.key bit]) ∧
        (operation = .RefuseAfterAppend → receipt.outcome.tag = .Refusal ∧
          receipt.outcome.resource = some written ∧
          receipt.outcome.trace.val = [.Write origin.state.key bit, .RefuseDomain]) ∧
        (operation = .FaultAfterAppend → receipt.outcome.tag = .Fault ∧
          receipt.outcome.resource = none ∧
          receipt.outcome.trace.val = [.Write origin.state.key bit, .Fault])) := by
  have post := law.frame provider before owns.invariant.shape (Desc.Source.request operation bit)
    rfl origin frame limits receipt next after call owns
    (Desc.admitted_scoped (Desc.Source.request operation bit).admitted) room
  exact ⟨post, primitive_provenance operation bit origin.state receipt.outcome post.provenance⟩

/-- The run from any residual whose pending call is the model's next call writes the model
run of the remaining calls. -/
theorem run_trace_from {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    {residual : Residual} {before after : desc.Store} {provider final : I} {progress : Progress E}
    {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (prepared : Prepared) (compiled : Compiled prepared) (kept : residual.prepared = prepared)
    (checked : RecordsChecked prepared.source) (profile : Profile prepared.source)
    (built : build prepared.source = ok profile) (first : Bool)
    (origin : Desc.Claim) (frame : List Desc.Claim) (sameOwner : residual.attempted = origin.handle)
    (owns : Desc.Owns before (origin :: frame))
    (room : ResumeRoom prepared residual.next before origin.state)
    (epoch : origin.state.epoch.val + min origin.state.allowance.val
      (cut ((calls profile first).drop residual.next.val)).length ≤ U64.max)
    (pending : ∀ operation whenEven whenOdd rest,
      (calls profile first).drop residual.next.val = (operation, whenEven, whenOdd) :: rest →
      Residual.pending residual = ok (Desc.Source.primitive operation
        (if odd origin.state.prefix.val.length then whenOdd else whenEven)))
    (execution : Execution) (stopped : progress = .Stopped execution) :
    receiptTrace receipts =
        traceEvents origin.state.key (modelFrom profile first residual.next.val origin.state) ∧
      after.trace.val = before.trace.val ++
        traceEvents origin.state.key (modelFrom profile first residual.next.val origin.state) ∧
      execution.stop = endingStop (modelFrom profile first residual.next.val origin.state).1 ∧
      ((modelFrom profile first residual.next.val origin.state).1 = .faulted →
        Desc.Owns after frame ∧ ∃ last, receipts.getLast? = some last ∧ last.owner = none) ∧
      ((modelFrom profile first residual.next.val origin.state).1 ≠ .faulted →
        ∃ owner returned, Desc.Owns after (⟨owner, returned⟩ :: frame) ∧
          returned.prefix.val = origin.state.prefix.val ++
            (modelFrom profile first residual.next.val origin.state).2 ∧
          (receipts = [] → owner = origin.handle ∧ returned = origin.state) ∧
          ∀ last, receipts.getLast? = some last →
            last.owner = some owner ∧ last.outcome.resource = some returned) := by
  obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared compiled
  have callCount : (calls profile first).length = prepared.tails.val.length + 1 := by
    rw [calls_length profile built first, compiled.2.2.1, List.length_map]
  induction run generalizing origin with
  | completed residual store provider count size finished =>
    injection stopped with same
    subst same
    have counts : actual = count :=
      Result.ok.inj (actualSize.symm.trans (by simpa only [kept] using size))
    subst counts
    have empty : (calls profile first).drop residual.next.val = [] :=
      List.drop_eq_nil_iff.mpr (by have : ¬ residual.next.val < actual.val := finished; omega)
    simp only [modelFrom, empty, runCalls, traceEvents, endingStop, receiptTrace, List.map_nil,
      List.flatMap_nil, List.append_nil, List.getLast?_nil]
    exact ⟨trivial, trivial, trivial, nofun, fun _ => ⟨origin.handle, origin.state, owns, rfl,
      fun _ => ⟨rfl, rfl⟩, nofun⟩⟩
  | denied => cases stopped
  | stopped residual store provider count index program after next receipt stop size within length
      filled advance distance picked call tagged =>
    injection stopped with same
    subst same
    have counts : actual = count :=
      Result.ok.inj (actualSize.symm.trans (by simpa only [kept] using size))
    subst counts
    have active : residual.next.val < actual.val := within
    obtain ⟨⟨operation, whenEven, whenOdd⟩, rest, split⟩ :
        ∃ head rest, (calls profile first).drop residual.next.val = head :: rest := by
      cases h : (calls profile first).drop residual.next.val with
      | nil => exact absurd (List.drop_eq_nil_iff.mp h) (by omega)
      | cons head rest => exact ⟨head, rest, rfl⟩
    have sameProgram :=
      Result.ok.inj (picked.symm.trans (pending operation whenEven whenOdd rest split))
    subst sameProgram
    rw [sameOwner] at call
    have localRoom : Desc.StoreRunRoom store (Desc.Source.primitive operation
        (if odd origin.state.prefix.val.length then whenOdd else whenEven)) origin.state := by
      obtain ⟨prefixRoom, traceRoom⟩ := room
      constructor
      · change origin.state.prefix.val.length + 1 ≤ Usize.max
        omega
      · change store.trace.val.length + 2 * 1 ≤ Usize.max
        omega
    obtain ⟨post, zero, _, wrote⟩ := call_outcome law provider store operation _ origin frame
      limits receipt next after call owns localRoom
    simp only [modelFrom, split]
    by_cases exhausted : origin.state.allowance = 0#u64
    · obtain ⟨tag, resource, trace⟩ := zero exhausted
      have none : origin.state.allowance.val = 0 := by simp [exhausted]
      have stopEq : stop = .Refused := by
        rcases tagged with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · rw [tag] at h
          cases h
      let packet := post.returned (.inr tag)
      have claimState : packet.claim.state = origin.state :=
        Option.some.inj (packet.resource.symm.trans resource)
      simp only [none, runCalls, traceEvents, endingStop, stopEq, receiptTrace]
      refine ⟨by simp [trace], by simp [post.trace, trace], trivial, nofun,
        fun _ => ⟨packet.claim.handle, packet.claim.state, (post.returned_owns packet).1,
          by simp [claimState], nofun, ?_⟩⟩
      intro last latest
      simp only [List.getLast?_singleton, Option.some.injEq] at latest
      subst latest
      exact ⟨packet.handle, packet.resource⟩
    · have positive : 0 < origin.state.allowance.val := by
        have : origin.state.allowance.val ≠ 0 :=
          fun h => exhausted (UScalar.eq_of_val_eq (by simpa using h))
        omega
      obtain ⟨remaining, remainingEq⟩ : ∃ r, origin.state.allowance.val = r + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos positive).symm⟩
      have below : origin.state.epoch ≠ core.num.U64.MAX := by
        apply epoch_below
        have : 1 ≤ (cut ((calls profile first).drop residual.next.val)).length := by
          rw [split]
          cases operation <;> simp [cut]
        omega
      obtain ⟨written, transition, appended, refused, faulted⟩ := wrote exhausted below
      rw [remainingEq]
      cases operation with
      | Append =>
        obtain ⟨tag, _, _⟩ := appended rfl
        rcases tagged with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [tag] at h <;> cases h
      | RefuseAfterAppend =>
        obtain ⟨tag, resource, trace⟩ := refused rfl
        have stopEq : stop = .Refused := by
          rcases tagged with ⟨h, _⟩ | ⟨_, h⟩
          · exact h
          · rw [tag] at h
            cases h
        let packet := post.returned (.inr tag)
        have claimState : packet.claim.state = written :=
          Option.some.inj (packet.resource.symm.trans resource)
        simp only [runCalls, traceEvents, endingStop, stopEq, receiptTrace]
        refine ⟨by simp [trace], by simp [post.trace, trace], trivial, nofun,
          fun _ => ⟨packet.claim.handle, packet.claim.state, (post.returned_owns packet).1,
            by simp [claimState, transition.2.2.1], nofun, ?_⟩⟩
        intro last latest
        simp only [List.getLast?_singleton, Option.some.injEq] at latest
        subst latest
        exact ⟨packet.handle, packet.resource⟩
      | FaultAfterAppend =>
        obtain ⟨tag, resource, trace⟩ := faulted rfl
        have stopEq : stop = .Faulted := by
          rcases tagged with ⟨_, h⟩ | ⟨h, _⟩
          · rw [tag] at h
            cases h
          · exact h
        have ownerNone : receipt.owner = none := by
          have runOwns := post.owns
          cases hown : receipt.owner with
          | none => rfl
          | some handle => simp [Desc.RunOwns, resource, hown] at runOwns
        simp only [runCalls, traceEvents, endingStop, stopEq, receiptTrace]
        exact ⟨by simp [trace], by simp [post.trace, trace], trivial,
          fun _ => ⟨post.frame, receipt, rfl, ownerNone⟩, fun h => absurd rfl h⟩
  | continued residual store provider count index program middle next receipt owner selected
      progress after final receipts attempts size within length filled advance distance picked call
      tagged returned selection finished tail ih =>
    have counts : actual = count :=
      Result.ok.inj (actualSize.symm.trans (by simpa only [kept] using size))
    subst counts
    have active : residual.next.val < actual.val := within
    obtain ⟨⟨operation, whenEven, whenOdd⟩, rest, split⟩ :
        ∃ head rest, (calls profile first).drop residual.next.val = head :: rest := by
      cases h : (calls profile first).drop residual.next.val with
      | nil => exact absurd (List.drop_eq_nil_iff.mp h) (by omega)
      | cons head rest => exact ⟨head, rest, rfl⟩
    have sameProgram :=
      Result.ok.inj (picked.symm.trans (pending operation whenEven whenOdd rest split))
    subst sameProgram
    rw [sameOwner] at call
    obtain ⟨prefixRoom, traceRoom⟩ := room
    have localRoom : Desc.StoreRunRoom store (Desc.Source.primitive operation
        (if odd origin.state.prefix.val.length then whenOdd else whenEven)) origin.state := by
      constructor
      · change origin.state.prefix.val.length + 1 ≤ Usize.max
        omega
      · change store.trace.val.length + 2 * 1 ≤ Usize.max
        omega
    obtain ⟨post, zero, ceiling, wrote⟩ := call_outcome law provider store operation _ origin frame
      limits receipt next middle call owns localRoom
    have positive : origin.state.allowance ≠ 0#u64 := by
      intro h
      rw [(zero h).1] at tagged
      cases tagged
    have below : origin.state.epoch ≠ core.num.U64.MAX := by
      intro h
      rw [(ceiling positive h).1] at tagged
      cases tagged
    obtain ⟨written, transition, appended, refused, faulted⟩ := wrote positive below
    have isAppend : operation = .Append := by
      cases operation with
      | Append => rfl
      | RefuseAfterAppend =>
        rw [(refused rfl).1] at tagged
        cases tagged
      | FaultAfterAppend =>
        rw [(faulted rfl).1] at tagged
        cases tagged
    subst isAppend
    obtain ⟨_, resource, trace⟩ := appended rfl
    let packet := post.returned (.inl tagged)
    have claimState : packet.claim.state = written :=
      Option.some.inj (packet.resource.symm.trans resource)
    have claimHandle : packet.claim.handle = owner :=
      Option.some.inj (packet.handle.symm.trans returned)
    have ownsNext : Desc.Owns middle (⟨owner, written⟩ :: frame) := by
      rw [← claimHandle, ← claimState]
      exact (post.returned_owns packet).1
    have prefixEq := transition.2.2.1
    have epochEq := transition.2.2.2.1
    have allowanceEq := transition.2.2.2.2
    have keyEq := transition.1
    have restEq : (calls profile first).drop index.val = rest := by
      rw [distance, ← List.drop_drop, split]
      rfl
    have middleTrace : middle.trace.val = store.trace.val ++
        [.Write origin.state.key
          (if odd origin.state.prefix.val.length then whenOdd else whenEven)] := by
      rw [post.trace, trace]
    have roomNext : ResumeRoom prepared (nextResidual residual index selected owner receipt).next
        middle written := by
      simp only [ResumeRoom, nextResidual]
      have prefixLength := congrArg List.length prefixEq
      have traceLength := congrArg List.length middleTrace
      simp only [List.length_append, List.length_singleton] at prefixLength traceLength
      constructor <;> omega
    have epochNext : written.epoch.val + min written.allowance.val
        (cut ((calls profile first).drop
          (nextResidual residual index selected owner receipt).next.val)).length ≤ U64.max := by
      simp only [nextResidual, restEq]
      rw [split] at epoch
      simp only [cut, List.length_cons] at epoch
      omega
    have pendingNext : ∀ operation whenEven whenOdd later,
        (calls profile first).drop (nextResidual residual index selected owner receipt).next.val =
          (operation, whenEven, whenOdd) :: later →
        Residual.pending (nextResidual residual index selected owner receipt) =
          ok (Desc.Source.primitive operation
            (if odd written.prefix.val.length then whenOdd else whenEven)) := by
      intro operation' whenEven' whenOdd' later split'
      simp only [nextResidual] at split'
      have member : (calls profile first)[residual.next.val + 1]? =
          some (operation', whenEven', whenOdd') := by
        have lookup := congrArg (fun list => list[0]?) split'
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at lookup
        rw [← distance]
        exact lookup
      have more : index.val < actual.val := by
        have bound := (List.getElem?_eq_some_iff.mp member).1
        omega
      have sizes : prepared.tails.val.length = prepared.source.program.source.tails.val.length := by
        rw [compiled.2.2.1, List.length_map]
      have inside : residual.next.val < prepared.source.program.source.tails.val.length := by omega
      have chosen := (prepared_selected prepared checked profile built residual.next receipt
        written inside resource selected).mp (by simpa only [kept] using selection more)
      have modelBit := calls_selected profile first written.prefix.val.length residual.next.val
        operation' whenEven' whenOdd' member
      have selectedEq := Option.some.inj (chosen.symm.trans modelBit)
      obtain ⟨found, foundEq, foundOperation⟩ := calls_tail profile first residual.next.val
        operation' whenEven' whenOdd' member
      have fetched : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice owned.sequence.Tail)
          prepared.source.program.source.tails residual.next = ok found := by
        rw [Desc.vec_index prepared.source.program.source.tails residual.next inside]
        simp only [List.getElem?_eq_some_iff] at foundEq
        rw [foundEq.2]
      have nonzero : index ≠ 0#usize := by
        intro h
        rw [h] at distance
        simp at distance
      have actualPending := pending_source_tail prepared compiled index selected owner
        ⟨residual.journal.slots.set residual.next (some receipt), index⟩ residual.next found nonzero
        (successor_predecessor residual.next index distance) fetched
      simp only [nextResidual, kept]
      rw [actualPending, foundOperation, selectedEq]
    obtain ⟨traceTail, storeTail, stopTail, faultTail, liveTail⟩ := ih
      (by simpa only [nextResidual] using kept) ⟨owner, written⟩ (by simp only [nextResidual])
      ownsNext roomNext epochNext pendingNext stopped
    have tailModel : modelFrom profile first
        (nextResidual residual index selected owner receipt).next.val written =
        runCalls (!odd origin.state.prefix.val.length) written.allowance.val rest := by
      have prefixLength := congrArg List.length prefixEq
      simp only [List.length_append, List.length_singleton] at prefixLength
      simp only [modelFrom, nextResidual, restEq, prefixLength, odd_succ]
    have headModel : modelFrom profile first residual.next.val origin.state =
        ((runCalls (!odd origin.state.prefix.val.length) written.allowance.val rest).1,
          (if odd origin.state.prefix.val.length then whenOdd else whenEven) ::
            (runCalls (!odd origin.state.prefix.val.length) written.allowance.val rest).2) := by
      simp only [modelFrom, split, ← allowanceEq, runCalls]
    simp only [tailModel] at traceTail storeTail stopTail faultTail liveTail
    rw [headModel]
    generalize runCalls (!odd origin.state.prefix.val.length) written.allowance.val rest = model
      at traceTail storeTail stopTail faultTail liveTail ⊢
    refine ⟨?_, ?_, stopTail, ?_, ?_⟩
    · simp only [receiptTrace, List.flatMap_cons] at traceTail ⊢
      rw [trace, traceTail, keyEq]
      simp [traceEvents]
    · rw [storeTail, middleTrace, keyEq]
      simp [traceEvents]
    · intro faultedEnd
      obtain ⟨framed, last, latest, none⟩ := faultTail faultedEnd
      exact ⟨framed, last, by simp [List.getLast?_cons, latest], none⟩
    · intro live
      obtain ⟨owner', returned', owns', prefix', empty', last'⟩ := liveTail live
      refine ⟨owner', returned', owns', by rw [prefix', prefixEq]; simp, nofun, ?_⟩
      intro last latest
      cases hl : receipts.getLast? with
      | none =>
        have emptyList : receipts = [] := List.getLast?_eq_none_iff.mp hl
        obtain ⟨sameOwner', sameState⟩ := empty' emptyList
        simp only [List.getLast?_cons, hl, Option.getD_none, Option.some.injEq] at latest
        subst latest
        rw [sameOwner', sameState]
        exact ⟨returned, resource⟩
      | some found =>
        simp only [List.getLast?_cons, hl, Option.getD_some, Option.some.injEq] at latest
        subst latest
        exact last' found hl

/-- **An actual returning run writes the model trace.** A run of the generated driver from the
initial residual that stops, from an entry handle owning `state`, appends to the store exactly
the events of `trace profile first (odd n₀) a₀`, where `n₀` and `a₀` are the prefix length and
allowance of `state`; it stops as that trace ends; and unless it faulted, the last receipt's
renewed handle owns the resource, whose prefix is the entry prefix followed by the written bits. -/
theorem run_trace {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    (prepared : Prepared) (compiled : Compiled prepared)
    (checked : RecordsChecked prepared.source) (profile : Profile prepared.source)
    (built : build prepared.source = ok profile) (first : Bool)
    (firstCall : owned.sequence.Captured.first prepared.source =
      ok (prepared.source.program.source.first.operation, first))
    (entry : desc.Handle) (journal : Journal) (before : desc.Store) (state : desc.State)
    (frame : List Desc.Claim) (owns : Desc.Owns before (⟨entry, state⟩ :: frame))
    (room : ResumeRoom prepared 0#usize before state)
    (epoch : state.epoch.val + min state.allowance.val (effective profile first) ≤ U64.max)
    {provider final : I} {execution : Execution} {after : desc.Store}
    {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits ⟨prepared, 0#usize, false, entry, journal⟩ before provider
      (.Stopped execution) after final receipts attempts) :
    receiptTrace receipts = traceEvents entry.key
        (trace profile first (odd state.prefix.val.length) state.allowance.val) ∧
      after.trace.val = before.trace.val ++ traceEvents entry.key
        (trace profile first (odd state.prefix.val.length) state.allowance.val) ∧
      execution.stop =
        endingStop (trace profile first (odd state.prefix.val.length) state.allowance.val).1 ∧
      ∃ last, receipts.getLast? = some last ∧
        ((trace profile first (odd state.prefix.val.length) state.allowance.val).1 = .faulted →
          last.owner = none ∧ Desc.Owns after frame) ∧
        ((trace profile first (odd state.prefix.val.length) state.allowance.val).1 ≠ .faulted →
          ∃ owner returned, last.owner = some owner ∧ last.outcome.resource = some returned ∧
            Desc.Owns after (⟨owner, returned⟩ :: frame) ∧
            returned.prefix.val = state.prefix.val ++
              (trace profile first (odd state.prefix.val.length) state.allowance.val).2) := by
  have keyEq : state.key = entry.key := (owns.invariant.view_ok owns.head).1
  have pendingFirst : ∀ operation whenEven whenOdd rest,
      (calls profile first).drop (0#usize : Usize).val = (operation, whenEven, whenOdd) :: rest →
      Residual.pending ⟨prepared, 0#usize, false, entry, journal⟩ =
        ok (Desc.Source.primitive operation
          (if odd state.prefix.val.length then whenOdd else whenEven)) := by
    intro operation whenEven whenOdd rest split
    have zero : (0#usize : Usize).val = 0 := rfl
    simp only [calls, zero, List.drop_zero, List.cons.injEq, Prod.mk.injEq] at split
    obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := split
    obtain ⟨bit, firstEq, programEq⟩ := compiled.2.2.2
    have same : bit = first := by
      have pair := Result.ok.inj (firstEq.symm.trans firstCall)
      simp only [Prod.mk.injEq, true_and] at pair
      exact pair
    rw [pending_first, programEq, same]
    cases odd state.prefix.val.length <;> rfl
  have startEpoch : state.epoch.val + min state.allowance.val
      (cut ((calls profile first).drop (0#usize : Usize).val)).length ≤ U64.max := by
    simpa [effective] using epoch
  obtain ⟨traceEq, storeEq, stopEq, faultClause, liveClause⟩ := run_trace_from law run prepared
    compiled rfl checked profile built first ⟨entry, state⟩ frame rfl owns room startEpoch
    pendingFirst execution rfl
  have model : modelFrom profile first (0#usize : Usize).val state =
      trace profile first (odd state.prefix.val.length) state.allowance.val := by
    simp [modelFrom, trace]
  simp only [model, keyEq] at traceEq storeEq stopEq faultClause liveClause
  have nonempty : receipts ≠ [] := by
    intro empty
    subst empty
    obtain ⟨actual, actualSize, _, positive⟩ := compiled_count prepared compiled
    cases run with
    | completed _ _ _ count size finished =>
      have counts : actual = count := Result.ok.inj (actualSize.symm.trans size)
      subst counts
      exact finished (by change 0 < actual.val; omega)
  obtain ⟨last, latest⟩ : ∃ last, receipts.getLast? = some last := by
    cases h : receipts.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) nonempty
    | some last => exact ⟨last, rfl⟩
  refine ⟨traceEq, storeEq, stopEq, last, latest, ?_, ?_⟩
  · intro faulted
    obtain ⟨framed, found, foundLatest, none⟩ := faultClause faulted
    have same : found = last := Option.some.inj (foundLatest.symm.trans latest)
    subst same
    exact ⟨none, framed⟩
  · intro live
    obtain ⟨owner, returned, ownsAfter, prefixEq, _, lastClause⟩ := liveClause live
    obtain ⟨ownerEq, resourceEq⟩ := lastClause last latest
    exact ⟨owner, returned, ownerEq, resourceEq, ownsAfter, prefixEq⟩

/-- No model result has the store events of an epoch refusal. -/
theorem traceEvents_ne_epoch (key : Usize) (result : Ending × List Bool) :
    traceEvents key result ≠ [.RefuseEpoch] := by
  obtain ⟨ending, bits⟩ := result
  cases bits with
  | nil => cases ending <;> simp [traceEvents]
  | cons bit bits => simp [traceEvents]

/-- **The epoch premise of `run_trace` cannot be dropped.** From an entry state at the epoch
ceiling with allowance left, the run refuses at its first call without writing and records an
epoch refusal, which is the store record of no model result. -/
theorem run_epoch_ceiling {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    (prepared : Prepared) (compiled : Compiled prepared)
    (entry : desc.Handle) (journal : Journal) (before : desc.Store) (state : desc.State)
    (frame : List Desc.Claim) (owns : Desc.Owns before (⟨entry, state⟩ :: frame))
    (room : ResumeRoom prepared 0#usize before state)
    (positive : state.allowance ≠ 0#u64) (ceiling : state.epoch = core.num.U64.MAX)
    {provider final : I} {execution : Execution} {after : desc.Store}
    {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits ⟨prepared, 0#usize, false, entry, journal⟩ before provider
      (.Stopped execution) after final receipts attempts) :
    receiptTrace receipts = [.RefuseEpoch] ∧ execution.stop = .Refused ∧
      ∀ key result, receiptTrace receipts ≠ traceEvents key result := by
  obtain ⟨actual, actualSize, countValue, positiveCount⟩ := compiled_count prepared compiled
  obtain ⟨operation, bit, pendingEq⟩ := pending_primitive ⟨prepared, 0#usize, false, entry, journal⟩
    compiled (by change 0 < prepared.tails.val.length + 1; omega)
  have localRoom : Desc.StoreRunRoom before (Desc.Source.primitive operation bit) state := by
    obtain ⟨prefixRoom, traceRoom⟩ := room
    constructor
    · change state.prefix.val.length + 1 ≤ Usize.max
      have : (0#usize : Usize).val = 0 := rfl
      omega
    · change before.trace.val.length + 2 * 1 ≤ Usize.max
      have : (0#usize : Usize).val = 0 := rfl
      omega
  have refusal : ∀ receipt next middle,
      invoker.invoke provider before (Desc.Source.primitive operation bit) entry limits =
        ok (.Ok receipt, next, middle) →
      receipt.outcome.tag = .Refusal ∧ receipt.outcome.trace.val = [.RefuseEpoch] := by
    intro receipt next middle call
    obtain ⟨_, _, epochClause, _⟩ := call_outcome law provider before operation bit ⟨entry, state⟩
      frame limits receipt next middle call owns localRoom
    obtain ⟨tag, _, trace⟩ := epochClause positive ceiling
    exact ⟨tag, trace⟩
  cases run with
  | completed _ _ _ count size finished =>
    have counts : actual = count := Result.ok.inj (actualSize.symm.trans size)
    subst counts
    exact absurd (by change 0 < actual.val; omega) finished
  | stopped _ _ _ count index program _ _ receipt stop size within length filled advance
      distance picked call tagged =>
    have sameProgram := Result.ok.inj (picked.symm.trans pendingEq)
    subst sameProgram
    obtain ⟨tag, trace⟩ := refusal receipt _ _ call
    have stopEq : stop = .Refused := by
      rcases tagged with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · rw [tag] at h
        cases h
    have events : receiptTrace [receipt] = [.RefuseEpoch] := by simp [receiptTrace, trace]
    refine ⟨events, stopEq, fun key result same => traceEvents_ne_epoch key result ?_⟩
    rw [← same, events]
  | continued _ _ _ count index program middle next receipt owner selected progress after final
      receipts attempts size within length filled advance distance picked call tagged =>
    have sameProgram := Result.ok.inj (picked.symm.trans pendingEq)
    subst sameProgram
    rw [(refusal receipt next middle call).1] at tagged
    cases tagged

/-! ## Accepted store operations

What an accepted call of a generated store operation leaves: the store unchanged, or one slot
edited and its lease raised by one. Only the reading of a run's evaluation needs the scope and
room premises of `Desc.StoreInvariant.run`. -/

/-- Inversion of an accepted bind. -/
private theorem accepted_bind {A B : Type} {x : Result A} {f : A → Result B} {b : B}
    (h : (x >>= f) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, by simpa using h⟩
  | fail _ => cases h
  | div => cases h

/-- An accepted push appends. -/
private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases h
    simp
  · cases h

/-- An accepted mutable index reads the slot and writes it back with `set`. -/
private theorem indexed {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    v.val[i.val]? = some x ∧ back = v.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize alloc.vec.Vec.index_usize at h
  rw [show v[i.val]? = v.val[i.val]? from rfl] at h
  cases hx : v.val[i.val]? with
  | none => simp [hx] at h
  | some y =>
    simp only [hx] at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

/-- An accepted view names the store and the current lease of its slot. -/
private theorem viewed_current {store : desc.Store} {handle : desc.Handle} {state : desc.State}
    (h : desc.Store.view store handle = ok (.Ok state)) :
    handle.store = store.identity ∧ store.leases.val[handle.key.val]? = some handle.lease := by
  by_cases hs : handle.store = store.identity
  · by_cases hl : store.leases.val[handle.key.val]? = some handle.lease
    · exact ⟨hs, hl⟩
    · rw [Desc.view_stale hs hl] at h
      cases h
  · rw [Desc.view_foreign hs] at h
    cases h

/-- The checked lease increment of an accepted advance. -/
private theorem lease_step {lease next : Std.U64} (h : U64.checked_add lease 1#u64 = some next) :
    next.val = lease.val + 1 := by
  by_cases hlt : lease.val < U64.max
  · obtain ⟨other, otherEq, value⟩ := Desc.checked_add_one lease hlt
    rw [otherEq] at h
    cases h
    exact value
  · have hmax : lease.val = U64.max := by
      have : lease.val ≤ U64.max := by scalar_tac
      omega
    rw [Desc.checked_add_one_none lease hmax] at h
    cases h

/-- An accepted advance either keeps the store or raises the lease of a current handle. -/
private theorem advance_shape {store after : desc.Store} {handle : desc.Handle}
    {result : core.result.Result desc.Handle desc.Refusal}
    (call : desc.Store.advance store handle = ok (result, after)) :
    ((∃ refusal, result = .Err refusal) ∧ after = store) ∨
    ∃ (state : desc.State) (lease : Std.U64),
      desc.Store.view store handle = ok (.Ok state) ∧ lease.val = handle.lease.val + 1 ∧
      result = .Ok { store := store.identity, key := handle.key, lease } ∧
      after = { store with leases := store.leases.set handle.key lease } := by
  unfold desc.Store.advance at call
  obtain ⟨view, viewEq, call⟩ := accepted_bind call
  cases view with
  | Err refusal =>
    left
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, ok.injEq, Prod.mk.injEq] at call
    exact ⟨⟨refusal, call.1.symm⟩, call.2.symm⟩
  | Ok state =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift] at call
    split at call
    · left
      simp only [ok.injEq, Prod.mk.injEq] at call
      exact ⟨⟨_, call.1.symm⟩, call.2.symm⟩
    · rename_i lease o
      right
      obtain ⟨⟨old, back⟩, backEq, call⟩ := accepted_bind call
      obtain ⟨_, rfl⟩ := indexed backEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok.inj call)
      exact ⟨state, lease, viewEq, lease_step o, rfl, rfl⟩

/-- An accepted close either keeps the store or clears the live flag of a current slot. -/
private theorem close_shape {store after : desc.Store} {handle : desc.Handle}
    {result : core.result.Result Unit desc.Refusal}
    (call : desc.Store.close store handle = ok (result, after)) :
    after = store ∨ ∃ (viewed slot : desc.State) (lease : Std.U64)
      (trace : alloc.vec.Vec desc.Event),
      desc.Store.view store handle = ok (.Ok viewed) ∧ lease.val = handle.lease.val + 1 ∧
      store.resources.val[handle.key.val]? = some slot ∧
      trace.val = store.trace.val ++ [.Close slot.key (alloc.vec.Vec.len slot.prefix)] ∧
      after =
        { store with
          resources := store.resources.set handle.key { slot with live := false },
          leases := store.leases.set handle.key lease, trace } := by
  unfold desc.Store.close at call
  obtain ⟨⟨advanced, middle⟩, advance, closing⟩ := accepted_bind call
  clear call
  rcases advance_shape advance with ⟨⟨refusal, rfl⟩, rfl⟩ |
    ⟨viewed, lease, viewEq, leaseEq, rfl, rfl⟩
  · left
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at closing
    exact (Prod.mk.inj (ok.inj closing)).2.symm
  · right
    obtain ⟨cf, cfEq, continuing⟩ := accepted_bind closing
    obtain rfl := ok.inj cfEq.symm
    obtain ⟨⟨slot, back⟩, backEq, writing⟩ := accepted_bind continuing
    obtain ⟨slotEq, rfl⟩ := indexed backEq
    obtain ⟨trace, traceEq, done⟩ := accepted_bind writing
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj done)
    exact ⟨viewed, slot, lease, trace, viewEq, leaseEq, slotEq, pushed traceEq, rfl⟩

/-- An accepted run either keeps the store or commits the replayed state of a current live slot,
under the premises of `Desc.StoreInvariant.run`. -/
private theorem run_shape {store after : desc.Store} {program : desc.Program}
    {handle : desc.Handle} {env : Slice Bool}
    {result : core.result.Result (desc.Outcome × Option desc.Handle) desc.Refusal}
    (wf : Desc.Wf store) (scope : Desc.Scoped program)
    (room : ∀ state, desc.Store.view store handle = ok (.Ok state) →
      Desc.StoreRunRoom store program state)
    (call : desc.Store.run store program handle env = ok (result, after)) :
    after = store ∨ ∃ (current : Desc.Current store handle) (outcome : desc.Outcome)
      (stored : desc.State) (next : Std.U64) (trace : alloc.vec.Vec desc.Event),
      (Desc.slot store handle wf current).live = true ∧
      Desc.RunState program env (Desc.slot store handle wf current) outcome stored ∧
      Desc.StateFrame (Desc.slot store handle wf current) stored ∧
      next.val = handle.lease.val + 1 ∧ trace.val = store.trace.val ++ outcome.trace.val ∧
      after =
        { store with
          resources := store.resources.set handle.key stored,
          leases := store.leases.set handle.key next, trace } := by
  obtain ⟨view, viewEq⟩ := Desc.view_total handle wf
  cases view with
  | Err refusal =>
    left
    exact (Prod.mk.inj (ok.inj ((Desc.run_refused program env viewEq).symm.trans call))).2.symm
  | Ok state =>
    by_cases hlen : env.val.length = program.arity.val
    · by_cases hlt : handle.lease.val < U64.max
      · right
        obtain ⟨current, stateEq, live⟩ := Desc.view_ok wf viewEq
        have liveSlot : (Desc.slot store handle wf current).live = true := by
          rw [← stateEq]
          exact live
        have roomSlot : Desc.StoreRunRoom store program (Desc.slot store handle wf current) := by
          rw [← stateEq]
          exact room state viewEq
        obtain ⟨outcome, stored, next, trace, _, _, _, frame, nextEq, traceEq, ran, _,
          runState⟩ :=
          Desc.run_live_spec wf current liveSlot hlen hlt scope roomSlot
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj (ran.symm.trans call))
        exact ⟨current, outcome, stored, next, trace, liveSlot, runState, frame, nextEq, traceEq,
          rfl⟩
      · left
        have hmax : handle.lease.val = U64.max := by
          have : handle.lease.val ≤ U64.max := by scalar_tac
          omega
        exact (Prod.mk.inj (ok.inj ((Desc.run_exhausted viewEq hlen hmax).symm.trans
          call))).2.symm
    · left
      exact (Prod.mk.inj (ok.inj ((Desc.run_env viewEq hlen).symm.trans call))).2.symm

/-! ## Epoch room

A fresh slot has epoch zero. A write raises the epoch by one and spends one allowance; a refusal,
a close or an advance changes neither; the replay after a fault saturates both. So the sum never
exceeds its value at allocation, at most `U64.max`, and the epoch refusal is unreachable from a
store with epoch room. -/

/-- Every slot of the store has epoch room for its whole allowance. -/
def EpochRoom (store : desc.Store) : Prop :=
  ∀ state ∈ store.resources.val, state.epoch.val + state.allowance.val ≤ U64.max

/-- One saturating write keeps epoch room; so does any number of them. -/
private theorem saturating_room : ∀ (bits : List Bool) (epoch allowance : Std.U64),
    epoch.val + allowance.val ≤ U64.max →
    (bits.foldl (fun epoch _ => core.num.U64.saturating_add epoch 1#u64) epoch).val +
      (bits.foldl (fun allowance _ => core.num.U64.saturating_sub allowance 1#u64)
        allowance).val ≤ U64.max
  | [], _, _, room => room
  | _ :: bits, epoch, allowance, room => by
    apply saturating_room bits
    change min (UScalar.max .U64) (epoch.val + 1) % 2 ^ 64 +
      max 0 (allowance.val - 1) % 2 ^ 64 ≤ U64.max
    have hm : UScalar.max .U64 = U64.max := by simp [U64.max]
    have bound : U64.max < 2 ^ 64 := by simp [U64.max, U64.numBits]
    rw [hm, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The saturating replay of `private_after_fault` keeps epoch room, whatever the events. -/
private theorem replay_room {before after : desc.State} {events : List desc.Event}
    (replay : Desc.FaultReplay before after events)
    (room : before.epoch.val + before.allowance.val ≤ U64.max) :
    after.epoch.val + after.allowance.val ≤ U64.max := by
  rw [replay.epoch, replay.allowance]
  exact saturating_room _ _ _ room

/-- An owned claim has epoch room for its whole allowance. -/
theorem EpochRoom.owned {store : desc.Store} {claim : Desc.Claim} {frame : List Desc.Claim}
    (rooms : EpochRoom store) (owns : Desc.Owns store (claim :: frame)) :
    claim.state.epoch.val + claim.state.allowance.val ≤ U64.max := by
  obtain ⟨current, stateEq, _⟩ := Desc.view_ok owns.invariant.shape owns.head
  rw [stateEq]
  exact rooms _ (List.getElem_mem _)

/-- **The epoch refusal is unreachable.** An owned claim with allowance left is below the epoch
ceiling, so `run_epoch_ceiling` describes no state of a store with epoch room. -/
theorem EpochRoom.below_ceiling {store : desc.Store} {claim : Desc.Claim}
    {frame : List Desc.Claim} (rooms : EpochRoom store) (owns : Desc.Owns store (claim :: frame))
    (positive : claim.state.allowance ≠ 0#u64) : claim.state.epoch ≠ core.num.U64.MAX := by
  apply epoch_below
  have room := rooms.owned owns
  have : claim.state.allowance.val ≠ 0 :=
    fun h => positive (UScalar.eq_of_val_eq (by simpa using h))
  omega

/-- The empty store has epoch room. -/
theorem EpochRoom.empty (identity : Std.U32) :
    EpochRoom {
      identity, resources := alloc.vec.Vec.new desc.State,
      leases := alloc.vec.Vec.new Std.U64, trace := alloc.vec.Vec.new desc.Event } := by
  intro state member
  cases member

/-- Allocation keeps epoch room: the fresh slot has epoch zero. -/
theorem EpochRoom.allocate {store after : desc.Store} {allowance : Std.U64}
    {handle : desc.Handle} (rooms : EpochRoom store)
    (call : desc.Store.allocate store allowance = ok (handle, after)) : EpochRoom after := by
  unfold desc.Store.allocate at call
  simp only [desc.State.fresh, bind_tc_ok] at call
  obtain ⟨resources, pushedResources, call⟩ := accepted_bind call
  obtain ⟨leases, _, call⟩ := accepted_bind call
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj call)
  intro state member
  change state ∈ resources.val at member
  rw [pushed pushedResources] at member
  rcases List.mem_append.mp member with old | fresh
  · exact rooms state old
  · simp only [List.mem_singleton] at fresh
    subst fresh
    change 0 + allowance.val ≤ U64.max
    scalar_tac

/-- An advance keeps epoch room: it sets a lease and no slot. -/
theorem EpochRoom.advance {store after : desc.Store} {handle : desc.Handle}
    {result : core.result.Result desc.Handle desc.Refusal} (rooms : EpochRoom store)
    (call : desc.Store.advance store handle = ok (result, after)) : EpochRoom after := by
  rcases advance_shape call with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact rooms
  · exact rooms

/-- A close keeps epoch room: it clears the live flag only. -/
theorem EpochRoom.close {store after : desc.Store} {handle : desc.Handle}
    {result : core.result.Result Unit desc.Refusal} (rooms : EpochRoom store)
    (call : desc.Store.close store handle = ok (result, after)) : EpochRoom after := by
  rcases close_shape call with rfl | ⟨_, slot, _, _, _, _, slotEq, _, rfl⟩
  · exact rooms
  · intro state member
    simp only [Desc.vec_set_val] at member
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact rooms state old
    · exact rooms slot (List.mem_of_getElem? slotEq)

/-- A run keeps epoch room: the stored state replays the outcome trace from the viewed slot. The
scope and room premises are those of `Desc.StoreInvariant.run`. -/
theorem EpochRoom.run {store after : desc.Store} {program : desc.Program}
    {handle : desc.Handle} {env : Slice Bool}
    {result : core.result.Result (desc.Outcome × Option desc.Handle) desc.Refusal}
    (rooms : EpochRoom store) (wf : Desc.Wf store) (scope : Desc.Scoped program)
    (room : ∀ state, desc.Store.view store handle = ok (.Ok state) →
      Desc.StoreRunRoom store program state)
    (call : desc.Store.run store program handle env = ok (result, after)) :
    EpochRoom after := by
  rcases run_shape wf scope room call with
    rfl | ⟨current, _, stored, _, _, _, runState, _, _, _, rfl⟩
  · exact rooms
  · intro state member
    simp only [Desc.vec_set_val] at member
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact rooms state old
    · exact replay_room runState.replay (rooms _ (List.getElem_mem _))

/-- A suspension keeps epoch room. -/
theorem EpochRoom.suspend {store after : desc.Store} {program : desc.Program}
    {handle : desc.Handle} {env : alloc.vec.Vec Bool}
    {result : core.result.Result desc.Once desc.Refusal} (rooms : EpochRoom store)
    (call : desc.Once.suspend store program handle env = ok (result, after)) :
    EpochRoom after := by
  unfold desc.Once.suspend at call
  dsimp only at call
  split at call
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj call)
    exact rooms
  · obtain ⟨⟨advanced, middle⟩, advance, call⟩ := accepted_bind call
    have kept := rooms.advance advance
    cases advanced with
    | Ok renewed =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at call
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj call)
      exact kept
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at call
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj call)
      exact kept

/-- Forcing a suspension keeps epoch room, under the premises of `EpochRoom.run`. -/
theorem EpochRoom.force {store after : desc.Store} {once : desc.Once}
    {result : core.result.Result (desc.Outcome × Option desc.Handle) (desc.Refusal × desc.Once)}
    (rooms : EpochRoom store) (wf : Desc.Wf store) (scope : Desc.Scoped once.program)
    (room : ∀ state, desc.Store.view store once.handle = ok (.Ok state) →
      Desc.StoreRunRoom store once.program state)
    (call : desc.Once.force once store = ok (result, after)) : EpochRoom after := by
  unfold desc.Once.force at call
  obtain ⟨⟨ran, middle⟩, run, call⟩ := accepted_bind call
  have kept := rooms.run wf scope room run
  cases ran <;>
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj call)
      exact kept

/-- Discarding a suspension keeps epoch room. -/
theorem EpochRoom.discard {store after : desc.Store} {once : desc.Once}
    {result : core.result.Result Unit (desc.Refusal × desc.Once)} (rooms : EpochRoom store)
    (call : desc.Once.discard once store = ok (result, after)) : EpochRoom after := by
  unfold desc.Once.discard at call
  obtain ⟨⟨closed, middle⟩, close, call⟩ := accepted_bind call
  have kept := rooms.close close
  cases closed <;>
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj call)
      exact kept

/-- **A lawful invocation keeps epoch room.** A denial leaves the store alone; a receipt is an
actual `Store.run` at the empty environment (`CommitPost.raw`). -/
theorem EpochRoom.invoke {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {provider next : I} {store after : desc.Store}
    {request : Desc.Request} {owner : desc.Handle} {limits : desc.prepared.Limits}
    {result : core.result.Result desc.prepared.Receipt (desc.prepared.PrepareError E)}
    (rooms : EpochRoom store) (wf : Desc.Wf store) (empty : request.env = Slice.new Bool)
    (room : ∀ state, desc.Store.view store owner = ok (.Ok state) →
      Desc.StoreRunRoom store request.program state)
    (call : invoker.invoke provider store request.program owner limits =
      ok (result, next, after)) :
    EpochRoom after := by
  cases result with
  | Err error =>
    rw [law.denied provider store request.program owner limits error next after call]
    exact rooms
  | Ok receipt =>
    obtain ⟨post, _, _⟩ :=
      law.returned provider store request owner limits receipt next after empty wf call
    exact rooms.run wf (Desc.admitted_scoped request.admitted) room post.raw

/-- The primitive call of a resume from an owned claim has the room of `Desc.StoreRunRoom`. -/
private theorem call_room {prepared : Prepared} {next : Usize} {store : desc.Store}
    {origin : Desc.Claim} {frame : List Desc.Claim} {handle : desc.Handle}
    (owns : Desc.Owns store (origin :: frame)) (same : handle = origin.handle)
    (room : ResumeRoom prepared next store origin.state)
    (active : next.val < prepared.tails.val.length + 1) (operation : owned.Operation)
    (bit : Bool) :
    ∀ state, desc.Store.view store handle = ok (.Ok state) →
      Desc.StoreRunRoom store (Desc.Source.primitive operation bit) state := by
  intro state viewed
  rw [same, owns.head] at viewed
  cases core.result.Result.Ok.inj (ok.inj viewed)
  obtain ⟨prefixRoom, traceRoom⟩ := room
  constructor
  · change origin.state.prefix.val.length + 1 ≤ Usize.max
    omega
  · change store.trace.val.length + 2 * 1 ≤ Usize.max
    omega

/-- **A run of the driver keeps epoch room**, under the premises of `Run.frame`. -/
theorem Run.epoch_room {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    {residual : Residual} {before after : desc.Store} {provider final : I}
    {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (prepared : Prepared) (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (cut : AtCut prepared entry history residual)
    (origin : Desc.Claim) (frame : List Desc.Claim) (sameOwner : residual.attempted = origin.handle)
    (owns : Desc.Owns before (origin :: frame))
    (room : ResumeRoom prepared residual.next before origin.state) (rooms : EpochRoom before) :
    EpochRoom after := by
  induction run generalizing history origin with
  | completed => exact rooms
  | denied residual store provider count program after next error size within picked call =>
    rw [law.denied provider store program residual.attempted limits error next after call]
    exact rooms
  | stopped residual store provider count index program after next receipt stop size within length
      filled advance distance picked call tagged =>
    obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared cut.compiled
    have sameCount : actual = count :=
      Result.ok.inj (actualSize.symm.trans (by simpa only [cut.prepared_eq] using size))
    subst actual
    have active : residual.next.val < prepared.tails.val.length + 1 := by
      have : residual.next.val < count.val := within
      omega
    obtain ⟨operation, bit, actualPicked⟩ := pending_primitive residual
      (by simpa only [cut.prepared_eq] using cut.compiled)
      (by simpa only [cut.prepared_eq] using active)
    have sameProgram := Result.ok.inj (picked.symm.trans actualPicked)
    subst program
    exact EpochRoom.invoke (request := Desc.Source.request operation bit) law rooms
      owns.invariant.shape rfl (call_room owns sameOwner room active operation bit) call
  | continued residual store provider count index program middle next receipt owner selected
      progress after final receipts attempts size within length filled advance distance picked call
      tagged returned selection finished tail ih =>
    obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared cut.compiled
    have sameCount : actual = count :=
      Result.ok.inj (actualSize.symm.trans (by simpa only [cut.prepared_eq] using size))
    subst actual
    have active : residual.next.val < prepared.tails.val.length + 1 := by
      have : residual.next.val < count.val := within
      omega
    obtain ⟨operation, bit, actualPicked⟩ := pending_primitive residual
      (by simpa only [cut.prepared_eq] using cut.compiled)
      (by simpa only [cut.prepared_eq] using active)
    have sameProgram := Result.ok.inj (picked.symm.trans actualPicked)
    subst program
    have middleRooms := EpochRoom.invoke (request := Desc.Source.request operation bit) law rooms
      owns.invariant.shape rfl (call_room owns sameOwner room active operation bit) call
    have localRoom := call_room owns rfl room active operation bit origin.state owns.head
    have entered := law.frame provider store owns.invariant.shape
      (Desc.Source.request operation bit) rfl origin frame limits receipt next middle
      (by simpa only [sameOwner, Desc.Source.request] using call)
      owns (Desc.admitted_scoped (Desc.Source.request operation bit).admitted) localRoom
    let packet := entered.returned (.inl tagged)
    have kept := (entered.returned_owns packet).1
    have actualOwner : packet.claim.handle = owner :=
      Option.some.inj (packet.handle.symm.trans returned)
    have lengths := Desc.Source.successful_lengths entered.provenance tagged packet.resource
    simp only [Desc.Source.request, Desc.Source.primitive, List.length_singleton] at lengths
    have traceLength := congrArg List.length entered.trace
    simp only [List.length_append, lengths.1] at traceLength
    have nextRoom : ResumeRoom prepared index middle packet.claim.state := by
      obtain ⟨prefixRoom, traceRoom⟩ := room
      constructor <;> omega
    have advancedCut := cut_advanced prepared entry history residual cut receipt index owner
      selected active distance tagged returned
      (by simpa only [cut.prepared_eq, countValue] using selection)
    have equal : nextResidual residual index selected owner receipt =
        ⟨prepared, index, selected, owner,
          ⟨residual.journal.slots.set residual.next (some receipt), index⟩⟩ := by
      simp only [nextResidual, cut.prepared_eq]
    rw [← equal] at advancedCut
    exact ih (history ++ [receipt]) advancedCut packet.claim
      (by simpa only [nextResidual] using actualOwner.symm) kept nextRoom middleRooms

/-! ## `run_trace` from the entry bound -/

/-- **`run_trace` without the epoch premise.** The entry bound `epoch + allowance ≤ U64.max`
replaces `epoch + min allowance effective ≤ U64.max`; the conclusion is that of `run_trace`. -/
theorem run_trace_bounded {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    (prepared : Prepared) (compiled : Compiled prepared)
    (checked : RecordsChecked prepared.source) (profile : Profile prepared.source)
    (built : build prepared.source = ok profile) (first : Bool)
    (firstCall : owned.sequence.Captured.first prepared.source =
      ok (prepared.source.program.source.first.operation, first))
    (entry : desc.Handle) (journal : Journal) (before : desc.Store) (state : desc.State)
    (frame : List Desc.Claim) (owns : Desc.Owns before (⟨entry, state⟩ :: frame))
    (room : ResumeRoom prepared 0#usize before state)
    (bound : state.epoch.val + state.allowance.val ≤ U64.max)
    {provider final : I} {execution : Execution} {after : desc.Store}
    {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits ⟨prepared, 0#usize, false, entry, journal⟩ before provider
      (.Stopped execution) after final receipts attempts) :
    receiptTrace receipts = traceEvents entry.key
        (trace profile first (odd state.prefix.val.length) state.allowance.val) ∧
      after.trace.val = before.trace.val ++ traceEvents entry.key
        (trace profile first (odd state.prefix.val.length) state.allowance.val) ∧
      execution.stop =
        endingStop (trace profile first (odd state.prefix.val.length) state.allowance.val).1 ∧
      ∃ last, receipts.getLast? = some last ∧
        ((trace profile first (odd state.prefix.val.length) state.allowance.val).1 = .faulted →
          last.owner = none ∧ Desc.Owns after frame) ∧
        ((trace profile first (odd state.prefix.val.length) state.allowance.val).1 ≠ .faulted →
          ∃ owner returned, last.owner = some owner ∧ last.outcome.resource = some returned ∧
            Desc.Owns after (⟨owner, returned⟩ :: frame) ∧
            returned.prefix.val = state.prefix.val ++
              (trace profile first (odd state.prefix.val.length) state.allowance.val).2) :=
  run_trace law prepared compiled checked profile built first firstCall entry journal before state
    frame owns room
    (by have := Nat.min_le_left state.allowance.val (effective profile first); omega)
    run

/-! ## The fence

A lawful call that returns a receipt viewed its handle and could raise its lease. So a resume
whose handle is stale, foreign, closed or at the last lease pauses at its first call and leaves
the store alone. -/

/-- A lawful accepted call viewed its handle and could raise its lease. -/
private theorem accepted_current {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {provider next : I} {before after : desc.Store}
    {request : Desc.Request} {owner : desc.Handle} {limits : desc.prepared.Limits}
    {receipt : desc.prepared.Receipt} (empty : request.env = Slice.new Bool)
    (wf : Desc.Wf before)
    (call : invoker.invoke provider before request.program owner limits =
      ok (.Ok receipt, next, after)) :
    desc.Store.view before owner = ok (.Ok receipt.retired_state) ∧
      owner.lease.val < U64.max := by
  obtain ⟨post, _, _⟩ :=
    law.returned provider before request owner limits receipt next after empty wf call
  refine ⟨post.prior, ?_⟩
  have raw := post.raw
  have viewed := post.prior
  by_contra exhausted
  have hmax : owner.lease.val = U64.max := by
    have : owner.lease.val ≤ U64.max := by scalar_tac
    omega
  by_cases hlen : (Slice.new Bool).val.length = request.program.arity.val
  · have := (Desc.run_exhausted viewed hlen hmax).symm.trans raw
    simp at this
  · have := (Desc.run_env viewed hlen).symm.trans raw
    simp at this

/-- The first call of an unfinished run is denied, which ends the run unchanged, or accepted. -/
private theorem run_first {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    {residual : Residual} {before after : desc.Store} {provider final : I}
    {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (compiled : Compiled residual.prepared)
    (unfinished : residual.next.val < residual.prepared.tails.val.length + 1) :
    ((∃ error, progress = .Paused error residual) ∧ after = before ∧ receipts = [] ∧
      attempts = 1) ∨
    ∃ (request : Desc.Request) (receipt : desc.prepared.Receipt) (next : I)
      (middle : desc.Store), request.env = Slice.new Bool ∧
      invoker.invoke provider before request.program residual.attempted limits =
        ok (.Ok receipt, next, middle) := by
  obtain ⟨count, size, countValue, _⟩ := compiled_count residual.prepared compiled
  obtain ⟨request, empty, actualPicked⟩ := pending_request residual compiled unfinished
  cases run with
  | completed _ _ _ other otherSize finished =>
    have same : count = other := Result.ok.inj (size.symm.trans otherSize)
    subst same
    exact absurd (by change residual.next.val < count.val; omega) finished
  | denied _ _ _ _ program _ next error _ _ picked call =>
    exact .inl ⟨⟨error, rfl⟩, law.denied _ _ _ _ _ _ _ _ call, rfl, rfl⟩
  | stopped _ _ _ _ _ program _ _ receipt _ _ _ _ _ _ _ picked call =>
    have same := Result.ok.inj (picked.symm.trans actualPicked)
    subst same
    exact .inr ⟨request, receipt, _, _, empty, call⟩
  | continued _ _ _ _ _ program middle next receipt _ _ _ _ _ _ _ _ _ _ _ _ _ picked call =>
    have same := Result.ok.inj (picked.symm.trans actualPicked)
    subst same
    exact .inr ⟨request, receipt, next, middle, empty, call⟩

/-- **The fence.** A resume whose attempted handle no longer views a live resource of the store,
stale, foreign or closed, pauses at its first call with the same residual and leaves the store
unchanged: an accepted call would have viewed the handle (`CommitPost.prior`). -/
theorem run_fenced {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    {residual : Residual} {before after : desc.Store} {provider final : I}
    {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (compiled : Compiled residual.prepared)
    (unfinished : residual.next.val < residual.prepared.tails.val.length + 1)
    (wf : Desc.Wf before) (refusal : desc.Refusal)
    (fenced : desc.Store.view before residual.attempted = ok (.Err refusal)) :
    (∃ error, progress = .Paused error residual) ∧ after = before ∧ receipts = [] ∧
      attempts = 1 := by
  rcases run_first law run compiled unfinished with denied | ⟨request, _, _, _, empty, call⟩
  · exact denied
  · have := (accepted_current law empty wf call).1.symm.trans fenced
    simp at this

/-- **Lease exhaustion is a permanent pause.** A resume whose attempted handle has the largest
lease pauses at its first call with the same residual and leaves the store unchanged, so a
session that reaches such a handle never stops. -/
theorem run_lease_exhausted {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    {residual : Residual} {before after : desc.Store} {provider final : I}
    {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (compiled : Compiled residual.prepared)
    (unfinished : residual.next.val < residual.prepared.tails.val.length + 1)
    (wf : Desc.Wf before) (exhausted : residual.attempted.lease.val = U64.max) :
    (∃ error, progress = .Paused error residual) ∧ after = before ∧ receipts = [] ∧
      attempts = 1 := by
  rcases run_first law run compiled unfinished with denied | ⟨request, _, _, _, empty, call⟩
  · exact denied
  · have := (accepted_current law empty wf call).2
    omega

/-- **Interference through a copied handle.** If at a pause the caller runs a program through a
copy of the residual's attempted handle and the store accepts it, that handle is stale, and a
resume of the residual at the resulting store pauses at once without changing it. -/
theorem resume_after_copy {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    {paused : Residual} {middle interfered after : desc.Store} {provider final : I}
    {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (compiled : Compiled paused.prepared)
    (unfinished : paused.next.val < paused.prepared.tails.val.length + 1)
    (wf : Desc.Wf middle) (program : desc.Program) (env : Slice Bool)
    (scope : Desc.Scoped program)
    (room : ∀ state, desc.Store.view middle paused.attempted = ok (.Ok state) →
      Desc.StoreRunRoom middle program state)
    (outcome : desc.Outcome) (renewed : Option desc.Handle)
    (copied : desc.Store.run middle program paused.attempted env =
      ok (.Ok (outcome, renewed), interfered))
    (run : Run invoker limits paused interfered provider progress after final receipts
      attempts) :
    desc.Store.view interfered paused.attempted = ok (.Err .Stale) ∧
      (∃ error, progress = .Paused error paused) ∧ after = interfered ∧ receipts = [] := by
  obtain ⟨result, store, ran, wfAfter, shape⟩ :=
    Desc.store_run_total middle paused.attempted program env wf scope room
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok.inj (ran.symm.trans copied))
  obtain ⟨_, _, _, stale⟩ := shape
  obtain ⟨pausedHere, same, none, _⟩ :=
    run_fenced law run compiled unfinished wfAfter .Stale stale
  exact ⟨stale, pausedHere, same, none⟩

/-! ## Other holders' steps

Between a pause and its resume the caller may run any store operation. Seen from the session's
slot each is a `Rely` step: one that keeps the slot's lease keeps the slot, and one that raises it
fences the residual for good. -/

/-- One step of other holders' use of the store, seen from the slot `key`: the identity stays,
the store invariant is kept, the lease at `key` never falls, a lease that stays keeps the slot,
and the trace only grows. Every extracted store operation is such a step. -/
structure Rely (key : Usize) (before after : desc.Store) : Prop where
  identity : after.identity = before.identity
  invariant : Desc.StoreInvariant before → Desc.StoreInvariant after
  monotone : ∀ lease, before.leases.val[key.val]? = some lease →
    ∃ newer, after.leases.val[key.val]? = some newer ∧ lease.val ≤ newer.val
  stable : after.leases.val[key.val]? = before.leases.val[key.val]? →
    after.resources.val[key.val]? = before.resources.val[key.val]?
  grows : ∃ others, after.trace.val = before.trace.val ++ others

/-- An unchanged store is a `Rely` step. -/
private theorem Rely.refl (key : Usize) (store : desc.Store) : Rely key store store :=
  ⟨rfl, id, fun lease h => ⟨lease, h, Nat.le_refl _⟩, fun _ => rfl, ⟨[], by simp⟩⟩

/-- `Rely` steps compose. -/
private theorem Rely.trans {key : Usize} {first middle last : desc.Store}
    (left : Rely key first middle) (right : Rely key middle last) : Rely key first last where
  identity := right.identity.trans left.identity
  invariant := fun h => right.invariant (left.invariant h)
  monotone := fun lease h => by
    obtain ⟨lease₁, h₁, le₁⟩ := left.monotone lease h
    obtain ⟨lease₂, h₂, le₂⟩ := right.monotone lease₁ h₁
    exact ⟨lease₂, h₂, Nat.le_trans le₁ le₂⟩
  stable := fun same => by
    have both : middle.leases.val[key.val]? = first.leases.val[key.val]? ∧
        last.leases.val[key.val]? = middle.leases.val[key.val]? := by
      cases hf : first.leases.val[key.val]? with
      | none =>
        cases hm : middle.leases.val[key.val]? with
        | none => exact ⟨rfl, by rw [same, hf]⟩
        | some lease₁ =>
          obtain ⟨lease₂, h₂, _⟩ := right.monotone lease₁ hm
          rw [h₂, hf] at same
          cases same
      | some lease =>
        obtain ⟨lease₁, h₁, le₁⟩ := left.monotone lease hf
        obtain ⟨lease₂, h₂, le₂⟩ := right.monotone lease₁ h₁
        rw [h₂, hf] at same
        have back : lease₂ = lease := Option.some.inj same
        subst back
        have equal : lease₁ = lease₂ := UScalar.eq_of_val_eq (by omega)
        subst equal
        exact ⟨h₁, h₂.trans h₁.symm⟩
    rw [right.stable both.2, left.stable both.1]
  grows := by
    obtain ⟨added, addedEq⟩ := left.grows
    obtain ⟨more, moreEq⟩ := right.grows
    exact ⟨added ++ more, by rw [moreEq, addedEq, List.append_assoc]⟩

/-- Steps compose: `Rely` is its own reflexive transitive closure. -/
private theorem Rely.closure {key : Usize} {before after : desc.Store}
    (steps : Relation.ReflTransGen (Rely key) before after) : Rely key before after := by
  induction steps with
  | refl => exact Rely.refl key before
  | tail _ step earlier => exact earlier.trans step

/-- A view reads only the identity, the lease and the slot at its key. -/
private theorem view_congr {before after : desc.Store} {handle : desc.Handle}
    (identity : after.identity = before.identity)
    (leases : after.leases.val[handle.key.val]? = before.leases.val[handle.key.val]?)
    (resources : after.resources.val[handle.key.val]? = before.resources.val[handle.key.val]?) :
    desc.Store.view after handle = desc.Store.view before handle := by
  have lookup : ∀ (v : alloc.vec.Vec desc.State) (i : Nat), v[i]? = v.val[i]? := fun _ _ => rfl
  simp only [desc.Store.view, identity, Desc.slice_get, Desc.deref_val, leases,
    alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, lookup, resources]

/-- A raised lease at one slot and an edit of that slot only is a `Rely` step. -/
private theorem raised_rely {key : Usize} {store : desc.Store} {handle : desc.Handle}
    {lease : Std.U64} {resources : alloc.vec.Vec desc.State} {trace : alloc.vec.Vec desc.Event}
    (current : store.leases.val[handle.key.val]? = some handle.lease)
    (raised : lease.val = handle.lease.val + 1)
    (others : ∀ index, index ≠ handle.key.val →
      resources.val[index]? = store.resources.val[index]?)
    (invariant : Desc.StoreInvariant store → Desc.StoreInvariant
      { store with resources, leases := store.leases.set handle.key lease, trace })
    (grows : ∃ added, trace.val = store.trace.val ++ added) :
    Rely key store
      { store with resources, leases := store.leases.set handle.key lease, trace } where
  identity := rfl
  invariant := invariant
  monotone := fun old h => by
    show ∃ next, (store.leases.set handle.key lease).val[key.val]? = some next ∧
      old.val ≤ next.val
    rw [Desc.vec_set_val]
    by_cases same : handle.key.val = key.val
    · rw [← same] at h ⊢
      rw [current] at h
      cases h
      exact ⟨lease, List.getElem?_set_self (List.getElem?_eq_some_iff.mp current).1, by omega⟩
    · rw [List.getElem?_set_ne same]
      exact ⟨old, h, Nat.le_refl _⟩
  stable := fun same => by
    change (store.leases.set handle.key lease).val[key.val]? = _ at same
    rw [Desc.vec_set_val] at same
    by_cases hit : handle.key.val = key.val
    · rw [← hit, List.getElem?_set_self (List.getElem?_eq_some_iff.mp current).1,
        current] at same
      have := congrArg UScalar.val (Option.some.inj same)
      omega
    · exact others key.val (Ne.symm hit)
  grows := grows

/-- Allocation is a `Rely` step at every key of a well-formed store: on a store whose leases
outrun its resources it would fill a slot under an unchanged lease. -/
theorem Rely.allocate {store after : desc.Store} {allowance : Std.U64} {handle : desc.Handle}
    (key : Usize) (wf : Desc.Wf store)
    (call : desc.Store.allocate store allowance = ok (handle, after)) :
    Rely key store after := by
  unfold desc.Store.allocate at call
  simp only [desc.State.fresh, bind_tc_ok] at call
  obtain ⟨resources, pushedResources, rest⟩ := accepted_bind call
  obtain ⟨leases, pushedLeases, done⟩ := accepted_bind rest
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj done)
  have resourcesEq := pushed pushedResources
  have leasesEq := pushed pushedLeases
  have lengths : store.leases.val.length = store.resources.val.length := wf
  refine ⟨rfl, fun invariant => ⟨?_, ?_⟩, fun old h => ?_, fun same => ?_,
    ⟨[], by simp⟩⟩
  · change leases.val.length = resources.val.length
    simp [resourcesEq, leasesEq, lengths]
  · intro index bound
    change index < resources.val.length at bound
    change resources.val[index].key.val = index
    simp only [resourcesEq, List.length_append, List.length_singleton] at bound ⊢
    by_cases old : index < store.resources.val.length
    · rw [List.getElem_append_left old]
      exact invariant.keys index old
    · have last : index = store.resources.val.length := by omega
      subst last
      simp
  · have bound := (List.getElem?_eq_some_iff.mp h).1
    refine ⟨old, ?_, Nat.le_refl _⟩
    change leases.val[key.val]? = some old
    rw [leasesEq, List.getElem?_append_left bound]
    exact h
  · change leases.val[key.val]? = store.leases.val[key.val]? at same
    change resources.val[key.val]? = store.resources.val[key.val]?
    rw [leasesEq] at same
    rw [resourcesEq]
    by_cases inside : key.val < store.resources.val.length
    · exact List.getElem?_append_left inside
    · rw [List.getElem?_append_right (by omega)]
      rw [List.getElem?_append_right (by omega)] at same
      rw [List.getElem?_eq_none (by omega : store.leases.val.length ≤ key.val)] at same
      rw [List.getElem?_eq_none (by omega : store.resources.val.length ≤ key.val)]
      have far : key.val - store.leases.val.length ≠ 0 := by
        intro zero
        rw [zero] at same
        simp at same
      rw [List.getElem?_eq_none (by simp; omega)]

/-- An advance is a `Rely` step at every key. -/
theorem Rely.advance {store after : desc.Store} {handle : desc.Handle}
    {result : core.result.Result desc.Handle desc.Refusal} (key : Usize)
    (call : desc.Store.advance store handle = ok (result, after)) : Rely key store after := by
  rcases advance_shape call with ⟨_, rfl⟩ | ⟨_, lease, viewEq, raised, _, rfl⟩
  · exact Rely.refl key _
  · exact raised_rely (viewed_current viewEq).2 raised (fun _ _ => rfl)
      (fun h => h.set_lease handle.key lease) ⟨[], by simp⟩

/-- A close is a `Rely` step at every key. -/
theorem Rely.close {store after : desc.Store} {handle : desc.Handle}
    {result : core.result.Result Unit desc.Refusal} (key : Usize)
    (call : desc.Store.close store handle = ok (result, after)) : Rely key store after := by
  rcases close_shape call with
    rfl | ⟨_, slot, lease, trace, viewEq, raised, slotEq, traceEq, rfl⟩
  · exact Rely.refl key _
  · refine raised_rely (viewed_current viewEq).2 raised ?_ ?_ ⟨_, traceEq⟩
    · intro index other
      rw [Desc.vec_set_val, List.getElem?_set_ne (Ne.symm other)]
    · intro invariant
      apply invariant.commit handle.key _ lease trace
      obtain ⟨bound, slotIs⟩ := List.getElem?_eq_some_iff.mp slotEq
      have keyed := invariant.keys handle.key.val bound
      rw [slotIs] at keyed
      exact UScalar.eq_of_val_eq keyed

/-- A run is a `Rely` step at every key, under the premises of `Desc.StoreInvariant.run`. -/
theorem Rely.run {store after : desc.Store} {program : desc.Program}
    {handle : desc.Handle} {env : Slice Bool}
    {result : core.result.Result (desc.Outcome × Option desc.Handle) desc.Refusal}
    (key : Usize) (wf : Desc.Wf store) (scope : Desc.Scoped program)
    (room : ∀ state, desc.Store.view store handle = ok (.Ok state) →
      Desc.StoreRunRoom store program state)
    (call : desc.Store.run store program handle env = ok (result, after)) :
    Rely key store after := by
  rcases run_shape wf scope room call with
    rfl | ⟨current, outcome, stored, next, trace, _, _, frame, raised, traceEq, rfl⟩
  · exact Rely.refl key _
  · refine raised_rely current.lease raised ?_ ?_ ⟨_, traceEq⟩
    · intro index other
      rw [Desc.vec_set_val, List.getElem?_set_ne (Ne.symm other)]
    · intro invariant
      exact invariant.commit handle.key stored next trace
        (frame.1.trans (invariant.slot_key current))

/-- A suspension is a `Rely` step at every key. -/
theorem Rely.suspend {store after : desc.Store} {program : desc.Program}
    {handle : desc.Handle} {env : alloc.vec.Vec Bool}
    {result : core.result.Result desc.Once desc.Refusal} (key : Usize)
    (call : desc.Once.suspend store program handle env = ok (result, after)) :
    Rely key store after := by
  unfold desc.Once.suspend at call
  dsimp only at call
  split at call
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj call)
    exact Rely.refl key _
  · obtain ⟨⟨advanced, middle⟩, advance, rest⟩ := accepted_bind call
    have step := Rely.advance key advance
    cases advanced with
    | Ok renewed =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at rest
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj rest)
      exact step
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at rest
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj rest)
      exact step

/-- Forcing a suspension is a `Rely` step at every key, under the premises of `Rely.run`. -/
theorem Rely.force {store after : desc.Store} {once : desc.Once}
    {result : core.result.Result (desc.Outcome × Option desc.Handle) (desc.Refusal × desc.Once)}
    (key : Usize) (wf : Desc.Wf store) (scope : Desc.Scoped once.program)
    (room : ∀ state, desc.Store.view store once.handle = ok (.Ok state) →
      Desc.StoreRunRoom store once.program state)
    (call : desc.Once.force once store = ok (result, after)) : Rely key store after := by
  unfold desc.Once.force at call
  obtain ⟨⟨ran, middle⟩, run, rest⟩ := accepted_bind call
  have step := Rely.run key wf scope room run
  cases ran <;>
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj rest)
      exact step

/-- Discarding a suspension is a `Rely` step at every key. -/
theorem Rely.discard {store after : desc.Store} {once : desc.Once}
    {result : core.result.Result Unit (desc.Refusal × desc.Once)} (key : Usize)
    (call : desc.Once.discard once store = ok (result, after)) : Rely key store after := by
  unfold desc.Once.discard at call
  obtain ⟨⟨closed, middle⟩, close, rest⟩ := accepted_bind call
  have step := Rely.close key close
  cases closed <;>
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok.inj rest)
      exact step

/-- A lawful invocation, by another holder or the driver, is a `Rely` step at every key. -/
theorem Rely.invoke {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {provider next : I} {store after : desc.Store}
    {request : Desc.Request} {owner : desc.Handle} {limits : desc.prepared.Limits}
    {result : core.result.Result desc.prepared.Receipt (desc.prepared.PrepareError E)}
    (key : Usize) (wf : Desc.Wf store) (empty : request.env = Slice.new Bool)
    (room : ∀ state, desc.Store.view store owner = ok (.Ok state) →
      Desc.StoreRunRoom store request.program state)
    (call : invoker.invoke provider store request.program owner limits =
      ok (result, next, after)) :
    Rely key store after := by
  cases result with
  | Err error =>
    rw [law.denied provider store request.program owner limits error next after call]
    exact Rely.refl key _
  | Ok receipt =>
    obtain ⟨post, _, _⟩ :=
      law.returned provider store request owner limits receipt next after empty wf call
    exact Rely.run key wf (Desc.admitted_scoped request.admitted) room post.raw

/-- A handle on `key` that the store does not accept: same identity, a lease below the slot's. -/
def Fenced (key : Usize) (store : desc.Store) (handle : desc.Handle) : Prop :=
  handle.key = key ∧ handle.store = store.identity ∧
    ∃ lease, store.leases.val[key.val]? = some lease ∧ handle.lease.val < lease.val

/-- A fenced handle views `Stale`. -/
private theorem Fenced.stale {key : Usize} {store : desc.Store} {handle : desc.Handle}
    (fenced : Fenced key store handle) :
    desc.Store.view store handle = ok (.Err .Stale) := by
  obtain ⟨keyed, home, lease, leaseEq, below⟩ := fenced
  apply Desc.view_stale home
  rw [keyed, leaseEq]
  intro same
  have := congrArg UScalar.val (Option.some.inj same)
  omega

/-- A fenced handle stays fenced across other holders' operations. -/
private theorem Fenced.rely {key : Usize} {before after : desc.Store} {handle : desc.Handle}
    (fenced : Fenced key before handle) (rely : Rely key before after) :
    Fenced key after handle := by
  obtain ⟨keyed, home, lease, leaseEq, below⟩ := fenced
  obtain ⟨newer, newerEq, le⟩ := rely.monotone lease leaseEq
  exact ⟨keyed, home.trans rely.identity.symm, newer, newerEq, by omega⟩

/-- **Current or fenced.** Across other holders' operations, a handle on `key` that views a state
either views the same state or is fenced. -/
private theorem Rely.current_or_fenced {key : Usize} {before after : desc.Store}
    {handle : desc.Handle} {state : desc.State} (rely : Rely key before after)
    (keyed : handle.key = key)
    (viewed : desc.Store.view before handle = ok (.Ok state)) :
    desc.Store.view after handle = ok (.Ok state) ∨ Fenced key after handle := by
  obtain ⟨home, current⟩ := viewed_current viewed
  rw [keyed] at current
  obtain ⟨newer, newerEq, le⟩ := rely.monotone handle.lease current
  by_cases same : newer.val = handle.lease.val
  · left
    have leases : after.leases.val[key.val]? = before.leases.val[key.val]? := by
      rw [newerEq, current, UScalar.eq_of_val_eq same]
    have resources := rely.stable leases
    rw [← viewed]
    subst keyed
    exact view_congr rely.identity leases resources
  · right
    exact ⟨keyed, home.trans rely.identity.symm, newer, newerEq, by omega⟩

/-! ## Sessions

A pause is `Run.denied`: the invoker answers a preparation error, `InvocationLaw.denied` keeps
the store, and the residual comes back unchanged, so a pause writes no event. A session chains
runs through the residuals they return. Each resume has its own limits and provider; with a
deterministic invoker, a resume at an unchanged store with the same provider and limits pauses
again. -/

/-- The pending call of `residual` is the model's next call, at the parity of `state`. This is
the `pending` premise of `run_trace_from`. -/
def Pending {source : owned.sequence.Captured} (profile : Profile source) (first : Bool)
    (residual : Residual) (state : desc.State) : Prop :=
  ∀ operation whenEven whenOdd rest,
    (calls profile first).drop residual.next.val = (operation, whenEven, whenOdd) :: rest →
    Residual.pending residual = ok (Desc.Source.primitive operation
      (if odd state.prefix.val.length then whenOdd else whenEven))

/-- The continued step of `run_trace_from`: a returning Ok call on the model's next call wrote
its bit, the renewed handle owns the written state with room and the model's next pending call,
and the model run is that bit followed by the model run from the next position. -/
private theorem continued_step {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    {residual : Residual} {store middle : desc.Store} {provider next : I}
    {count index : Usize} {program : desc.Program} {receipt : desc.prepared.Receipt}
    {owner : desc.Handle} {selected : Bool}
    (size : Prepared.invocations residual.prepared = ok count) (within : residual.next < count)
    (distance : index.val = residual.next.val + 1)
    (picked : Residual.pending residual = ok program)
    (call : invoker.invoke provider store program residual.attempted limits =
      ok (.Ok receipt, next, middle))
    (tagged : receipt.outcome.tag = .Ok) (returned : receipt.owner = some owner)
    (selection : index.val < count.val →
      Prepared.selected residual.prepared residual.next receipt = ok selected)
    (prepared : Prepared) (compiled : Compiled prepared) (kept : residual.prepared = prepared)
    (checked : RecordsChecked prepared.source) (profile : Profile prepared.source)
    (built : build prepared.source = ok profile) (first : Bool)
    (origin : Desc.Claim) (frame : List Desc.Claim) (sameOwner : residual.attempted = origin.handle)
    (owns : Desc.Owns store (origin :: frame))
    (room : ResumeRoom prepared residual.next store origin.state)
    (pending : Pending profile first residual origin.state) :
    ∃ (written : desc.State) (whenEven whenOdd : Bool),
      (calls profile first).drop residual.next.val =
        (.Append, whenEven, whenOdd) :: (calls profile first).drop index.val ∧
      Desc.AppendTransition origin.state
        (if odd origin.state.prefix.val.length then whenOdd else whenEven) written ∧
      receipt.outcome.resource = some written ∧
      receipt.outcome.trace.val = [.Write origin.state.key
        (if odd origin.state.prefix.val.length then whenOdd else whenEven)] ∧
      middle.trace.val = store.trace.val ++ [.Write origin.state.key
        (if odd origin.state.prefix.val.length then whenOdd else whenEven)] ∧
      Desc.Owns middle (⟨owner, written⟩ :: frame) ∧
      ResumeRoom prepared index middle written ∧
      Pending profile first (nextResidual residual index selected owner receipt) written ∧
      modelFrom profile first residual.next.val origin.state =
        ((modelFrom profile first index.val written).1,
          (if odd origin.state.prefix.val.length then whenOdd else whenEven) ::
            (modelFrom profile first index.val written).2) := by
  obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared compiled
  have callCount : (calls profile first).length = prepared.tails.val.length + 1 := by
    rw [calls_length profile built first, compiled.2.2.1, List.length_map]
  have counts : actual = count :=
    Result.ok.inj (actualSize.symm.trans (by simpa only [kept] using size))
  subst counts
  have active : residual.next.val < actual.val := within
  obtain ⟨⟨operation, whenEven, whenOdd⟩, rest, split⟩ :
      ∃ head rest, (calls profile first).drop residual.next.val = head :: rest := by
    cases h : (calls profile first).drop residual.next.val with
    | nil => exact absurd (List.drop_eq_nil_iff.mp h) (by omega)
    | cons head rest => exact ⟨head, rest, rfl⟩
  have sameProgram :=
    Result.ok.inj (picked.symm.trans (pending operation whenEven whenOdd rest split))
  subst sameProgram
  rw [sameOwner] at call
  obtain ⟨prefixRoom, traceRoom⟩ := room
  have localRoom : Desc.StoreRunRoom store (Desc.Source.primitive operation
      (if odd origin.state.prefix.val.length then whenOdd else whenEven)) origin.state := by
    constructor
    · change origin.state.prefix.val.length + 1 ≤ Usize.max
      omega
    · change store.trace.val.length + 2 * 1 ≤ Usize.max
      omega
  obtain ⟨post, zero, ceiling, wrote⟩ := call_outcome law provider store operation _ origin
    frame limits receipt next middle call owns localRoom
  have positive : origin.state.allowance ≠ 0#u64 := by
    intro h
    rw [(zero h).1] at tagged
    cases tagged
  have below : origin.state.epoch ≠ core.num.U64.MAX := by
    intro h
    rw [(ceiling positive h).1] at tagged
    cases tagged
  obtain ⟨written, transition, appended, refused, faulted⟩ := wrote positive below
  have isAppend : operation = .Append := by
    cases operation with
    | Append => rfl
    | RefuseAfterAppend =>
      rw [(refused rfl).1] at tagged
      cases tagged
    | FaultAfterAppend =>
      rw [(faulted rfl).1] at tagged
      cases tagged
  subst isAppend
  obtain ⟨_, resource, trace⟩ := appended rfl
  let packet := post.returned (.inl tagged)
  have claimState : packet.claim.state = written :=
    Option.some.inj (packet.resource.symm.trans resource)
  have claimHandle : packet.claim.handle = owner :=
    Option.some.inj (packet.handle.symm.trans returned)
  have ownsNext : Desc.Owns middle (⟨owner, written⟩ :: frame) := by
    rw [← claimHandle, ← claimState]
    exact (post.returned_owns packet).1
  have prefixEq := transition.2.2.1
  have allowanceEq := transition.2.2.2.2
  have restEq : (calls profile first).drop index.val = rest := by
    rw [distance, ← List.drop_drop, split]
    rfl
  have middleTrace : middle.trace.val = store.trace.val ++
      [.Write origin.state.key
        (if odd origin.state.prefix.val.length then whenOdd else whenEven)] := by
    rw [post.trace, trace]
  have roomNext : ResumeRoom prepared index middle written := by
    have prefixLength := congrArg List.length prefixEq
    have traceLength := congrArg List.length middleTrace
    simp only [List.length_append, List.length_singleton] at prefixLength traceLength
    constructor <;> omega
  have pendingNext : Pending profile first (nextResidual residual index selected owner receipt)
      written := by
    intro operation' whenEven' whenOdd' later split'
    simp only [nextResidual] at split'
    have member : (calls profile first)[residual.next.val + 1]? =
        some (operation', whenEven', whenOdd') := by
      have lookup := congrArg (fun list => list[0]?) split'
      simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at lookup
      rw [← distance]
      exact lookup
    have more : index.val < actual.val := by
      have bound := (List.getElem?_eq_some_iff.mp member).1
      omega
    have sizes : prepared.tails.val.length = prepared.source.program.source.tails.val.length := by
      rw [compiled.2.2.1, List.length_map]
    have inside : residual.next.val < prepared.source.program.source.tails.val.length := by omega
    have chosen := (prepared_selected prepared checked profile built residual.next receipt
      written inside resource selected).mp (by simpa only [kept] using selection more)
    have modelBit := calls_selected profile first written.prefix.val.length residual.next.val
      operation' whenEven' whenOdd' member
    have selectedEq := Option.some.inj (chosen.symm.trans modelBit)
    obtain ⟨found, foundEq, foundOperation⟩ := calls_tail profile first residual.next.val
      operation' whenEven' whenOdd' member
    have fetched : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice owned.sequence.Tail)
        prepared.source.program.source.tails residual.next = ok found := by
      rw [Desc.vec_index prepared.source.program.source.tails residual.next inside]
      simp only [List.getElem?_eq_some_iff] at foundEq
      rw [foundEq.2]
    have nonzero : index ≠ 0#usize := by
      intro h
      rw [h] at distance
      simp at distance
    have actualPending := pending_source_tail prepared compiled index selected owner
      ⟨residual.journal.slots.set residual.next (some receipt), index⟩ residual.next found
      nonzero (successor_predecessor residual.next index distance) fetched
    simp only [nextResidual, kept]
    rw [actualPending, foundOperation, selectedEq]
  have tailModel : modelFrom profile first index.val written =
      runCalls (!odd origin.state.prefix.val.length) written.allowance.val rest := by
    have prefixLength := congrArg List.length prefixEq
    simp only [List.length_append, List.length_singleton] at prefixLength
    simp only [modelFrom, restEq, prefixLength, odd_succ]
  have headModel : modelFrom profile first residual.next.val origin.state =
      ((runCalls (!odd origin.state.prefix.val.length) written.allowance.val rest).1,
        (if odd origin.state.prefix.val.length then whenOdd else whenEven) ::
          (runCalls (!odd origin.state.prefix.val.length) written.allowance.val rest).2) := by
    simp only [modelFrom, split, ← allowanceEq, runCalls]
  refine ⟨written, whenEven, whenOdd, by rw [split, restEq], transition, resource, trace,
    middleTrace, ownsNext, roomNext, pendingNext, ?_⟩
  rw [headModel, tailModel]

/-- The gap between a pause and its resume: finitely many `Rely` steps at the session's slot,
which leave the views of the frame's claims alone and keep the logical room of the remaining
calls. With `frame = []` only the slot's own lease relation constrains the gap. -/
structure RelyGap (key : Usize) (frame : List Desc.Claim) (middle : desc.Store)
    (paused : Residual) (resumed : desc.Store) : Prop where
  steps : Relation.ReflTransGen (Rely key) middle resumed
  framed : ∀ claim ∈ frame,
    desc.Store.view resumed claim.handle = desc.Store.view middle claim.handle
  room : ∀ state, ResumeRoom paused.prepared paused.next middle state →
    ResumeRoom paused.prepared paused.next resumed state

/-- Nothing happens between a pause and its resume: the resume starts at the store the pause
left. -/
def Same (middle : desc.Store) (_paused : Residual) (resumed : desc.Store) : Prop :=
  resumed = middle

/-- An empty gap is a `RelyGap` for every key and frame. -/
private theorem RelyGap.same {key : Usize} {frame : List Desc.Claim} {middle resumed : desc.Store}
    {paused : Residual} (same : Same middle paused resumed) :
    RelyGap key frame middle paused resumed := by
  unfold Same at same
  subst same
  exact ⟨.refl, fun _ _ => rfl, fun _ room => room⟩

/-- A history of one residual chain: runs that pause, each followed by a resume of the residual
it returned at a store that `Gap` relates to the store it left, then a last run that stops or
pauses. Limits and providers are free at every resume. The index collects the receipts of all
runs in order. -/
inductive Session {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (Gap : desc.Store → Residual → desc.Store → Prop) :
    Residual → desc.Store → Progress E → desc.Store → List desc.prepared.Receipt → Prop
  | last {limits : desc.prepared.Limits} {residual : Residual} {before after : desc.Store}
      {provider final : I} {progress : Progress E} {receipts : List desc.prepared.Receipt}
      {attempts : Nat}
      (run : Run invoker limits residual before provider progress after final receipts
        attempts) :
      Session invoker Gap residual before progress after receipts
  | pause {limits : desc.prepared.Limits} {residual paused : Residual}
      {before middle resumed after : desc.Store} {provider final : I}
      {error : desc.prepared.PrepareError E} {progress : Progress E}
      {receipts later : List desc.prepared.Receipt} {attempts : Nat}
      (run : Run invoker limits residual before provider (.Paused error paused) middle final
        receipts attempts)
      (gap : Gap middle paused resumed)
      (rest : Session invoker Gap paused resumed progress after later) :
      Session invoker Gap residual before progress after (receipts ++ later)

/-- A session under a gap is a session under any weaker gap. -/
private theorem Session.mono {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {Gap Gap' : desc.Store → Residual → desc.Store → Prop}
    (weaker : ∀ middle paused resumed, Gap middle paused resumed → Gap' middle paused resumed)
    {residual : Residual} {before after : desc.Store} {progress : Progress E}
    {receipts : List desc.prepared.Receipt}
    (session : Session invoker Gap residual before progress after receipts) :
    Session invoker Gap' residual before progress after receipts := by
  induction session with
  | last run => exact .last run
  | pause run gap _ later => exact .pause run (weaker _ _ _ gap) later

/-- A paused run keeps its plan and pauses before the end. -/
private theorem run_paused {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {residual paused : Residual} {before after : desc.Store}
    {provider final : I} {error : desc.prepared.PrepareError E}
    {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider (.Paused error paused) after final
      receipts attempts) :
    paused.prepared = residual.prepared ∧
      ∃ count, Prepared.invocations residual.prepared = ok count ∧ paused.next < count := by
  generalize hp : (Progress.Paused error paused : Progress E) = progress at run
  induction run with
  | completed => cases hp
  | stopped => cases hp
  | denied residual store provider count program after next error' size within picked call =>
    injection hp with _ same
    subst same
    exact ⟨rfl, count, size, within⟩
  | continued _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ later =>
    exact later hp

/-- A run appends its receipts' events to the store, given a compiled plan. -/
private theorem run_store_trace {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    {residual : Residual} {before after : desc.Store} {provider final : I}
    {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (prepared : Prepared) (compiled : Compiled prepared) (kept : residual.prepared = prepared)
    (wf : Desc.Wf before) :
    Desc.Wf after ∧ after.trace.val = before.trace.val ++ receiptTrace receipts := by
  obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared compiled
  induction run with
  | completed => exact ⟨wf, by simp [receiptTrace]⟩
  | denied residual store provider count program after next error size within picked call =>
    have same := law.denied provider store program residual.attempted limits error next after call
    subst after
    exact ⟨wf, by simp [receiptTrace]⟩
  | stopped residual store provider count index program after next receipt stop size within
      length filled advance distance picked call tagged =>
    have sameCount : actual = count :=
      Result.ok.inj (actualSize.symm.trans (by simpa only [kept] using size))
    subst sameCount
    have active : residual.next.val < residual.prepared.tails.val.length + 1 := by
      have : residual.next.val < actual.val := within
      rw [kept]
      omega
    obtain ⟨request, empty, actualPicked⟩ :=
      pending_request residual (by rw [kept]; exact compiled) active
    have sameProgram := Result.ok.inj (picked.symm.trans actualPicked)
    subst program
    obtain ⟨post, trace, _⟩ :=
      law.returned provider store request residual.attempted limits receipt next after empty wf call
    exact ⟨post.wf, by simpa [receiptTrace] using trace⟩
  | continued residual store provider count index program middle next receipt owner selected
      progress after final receipts attempts size within length filled advance distance picked call
      tagged returned selection finished tail ih =>
    have sameCount : actual = count :=
      Result.ok.inj (actualSize.symm.trans (by simpa only [kept] using size))
    subst sameCount
    have active : residual.next.val < residual.prepared.tails.val.length + 1 := by
      have : residual.next.val < actual.val := within
      rw [kept]
      omega
    obtain ⟨request, empty, actualPicked⟩ :=
      pending_request residual (by rw [kept]; exact compiled) active
    have sameProgram := Result.ok.inj (picked.symm.trans actualPicked)
    subst program
    obtain ⟨post, trace, _⟩ :=
      law.returned provider store request residual.attempted limits receipt next middle empty wf
        call
    obtain ⟨afterWf, laterTrace⟩ := ih (by simpa only [nextResidual] using kept) post.wf
    exact ⟨afterWf, by rw [laterTrace, trace]; simp [receiptTrace, List.append_assoc]⟩

/-- With empty gaps the store receives exactly the receipts' events. -/
private theorem Session.same_trace {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {residual : Residual} {before after : desc.Store}
    {progress : Progress E} {receipts : List desc.prepared.Receipt}
    (session : Session invoker Same residual before progress after receipts)
    (prepared : Prepared) (compiled : Compiled prepared) (kept : residual.prepared = prepared)
    (wf : Desc.Wf before) :
    after.trace.val = before.trace.val ++ receiptTrace receipts := by
  induction session with
  | last run => exact (run_store_trace law run prepared compiled kept wf).2
  | pause run gap rest later =>
    obtain ⟨middleWf, middleTrace⟩ := run_store_trace law run prepared compiled kept wf
    unfold Same at gap
    subst gap
    obtain ⟨preparedEq, _⟩ := run_paused run
    rw [later (preparedEq.trans kept) middleWf, middleTrace]
    simp [receiptTrace, List.append_assoc]

/-- **A paused run follows the model**. A run from a residual whose pending
call is the model's next call, that pauses, wrote the model's leading bits, one per committed
call; the returned residual's handle owns the written state; its pending call is the model's
next call there; and the model run from the start is those bits followed by the model run from
the pause. -/
theorem run_pause_from {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    {residual paused : Residual} {before after : desc.Store} {provider final : I}
    {error : desc.prepared.PrepareError E} {receipts : List desc.prepared.Receipt}
    {attempts : Nat}
    (run : Run invoker limits residual before provider (.Paused error paused) after final
      receipts attempts)
    (prepared : Prepared) (compiled : Compiled prepared) (kept : residual.prepared = prepared)
    (checked : RecordsChecked prepared.source) (profile : Profile prepared.source)
    (built : build prepared.source = ok profile) (first : Bool)
    (origin : Desc.Claim) (frame : List Desc.Claim) (sameOwner : residual.attempted = origin.handle)
    (owns : Desc.Owns before (origin :: frame))
    (room : ResumeRoom prepared residual.next before origin.state)
    (pending : Pending profile first residual origin.state) :
    ∃ (resumed : Desc.Claim) (bits : List Bool),
      paused.prepared = prepared ∧ paused.attempted = resumed.handle ∧
      paused.next.val = residual.next.val + bits.length ∧
      paused.next.val < prepared.tails.val.length + 1 ∧
      Desc.Owns after (resumed :: frame) ∧
      ResumeRoom prepared paused.next after resumed.state ∧
      Pending profile first paused resumed.state ∧
      resumed.handle.key = origin.handle.key ∧ resumed.state.key = origin.state.key ∧
      resumed.state.epoch.val + resumed.state.allowance.val =
        origin.state.epoch.val + origin.state.allowance.val ∧
      resumed.state.prefix.val = origin.state.prefix.val ++ bits ∧
      receipts.length = bits.length ∧
      receiptTrace receipts = bits.map (desc.Event.Write origin.state.key) ∧
      after.trace.val = before.trace.val ++ receiptTrace receipts ∧
      modelFrom profile first residual.next.val origin.state =
        ((modelFrom profile first paused.next.val resumed.state).1,
          bits ++ (modelFrom profile first paused.next.val resumed.state).2) ∧
      (receipts = [] → resumed = origin) ∧
      ∀ last, receipts.getLast? = some last →
        last.owner = some resumed.handle ∧ last.outcome.resource = some resumed.state := by
  obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared compiled
  generalize hp : (Progress.Paused error paused : Progress E) = progress at run
  induction run generalizing origin with
  | completed => cases hp
  | stopped => cases hp
  | denied residual store provider count program after next error' size within picked call =>
    injection hp with _ same
    subst same
    have unchanged := law.denied _ _ _ _ _ _ _ _ call
    subst unchanged
    have counts : actual = count :=
      Result.ok.inj (actualSize.symm.trans (by simpa only [kept] using size))
    subst counts
    have bound : paused.next.val < actual.val := within
    refine ⟨origin, [], kept, sameOwner, by simp, by omega, owns, room, pending, rfl, rfl, rfl,
      by simp, rfl, by simp [receiptTrace], by simp [receiptTrace], by simp, fun _ => rfl,
      by simp⟩
  | continued residual store provider count index program middle next receipt owner selected
      progress after final receipts attempts size within length filled advance distance picked call
      tagged returned selection finished tail ih =>
    obtain ⟨written, whenEven, whenOdd, _, transition, resource, trace, middleTrace, ownsNext,
      roomNext, pendingNext, headModel⟩ := continued_step law size within distance picked call
      tagged returned selection prepared compiled kept checked profile built first origin frame
      sameOwner owns room pending
    obtain ⟨resumed, bits, preparedEq, attemptedEq, nextEq, unfinished, ownsAfter, roomAfter,
      pendingAfter, handleKey, stateKey, conserved, prefixEq, lengthEq, eventsEq, afterTrace,
      modelEq, emptyClause, lastClause⟩ := ih (by simpa only [nextResidual] using kept)
      ⟨owner, written⟩ (by simp only [nextResidual]) ownsNext roomNext pendingNext hp
    have writtenKey : written.key = origin.state.key := transition.1
    have ownerKey : owner.key = origin.handle.key := by
      have ownerView := (ownsNext.invariant.view_ok ownsNext.head).1
      have originView := (owns.invariant.view_ok owns.head).1
      simp only at ownerView
      rw [← ownerView, writtenKey, originView]
    simp only [nextResidual] at nextEq modelEq
    refine ⟨resumed, (if odd origin.state.prefix.val.length then whenOdd else whenEven) :: bits,
      preparedEq, attemptedEq, by simp only [List.length_cons]; omega, unfinished, ownsAfter,
      roomAfter, pendingAfter, by rw [handleKey]; exact ownerKey,
      by rw [stateKey]; exact writtenKey,
      by have := transition.2.2.2.1; have := transition.2.2.2.2; simp only at conserved; omega,
      by rw [prefixEq, transition.2.2.1]; simp, by simp [lengthEq], ?_, ?_, ?_, nofun, ?_⟩
    · have split : receiptTrace (receipt :: receipts) =
          receipt.outcome.trace.val ++ receiptTrace receipts := by
        simp [receiptTrace]
      simp only at eventsEq
      rw [split, trace, eventsEq, writtenKey]
      simp
    · rw [afterTrace, middleTrace]
      simp [receiptTrace, List.append_assoc, trace]
    · rw [headModel, modelEq]
      simp
    · intro last latest
      cases hl : receipts.getLast? with
      | none =>
        have emptyList : receipts = [] := List.getLast?_eq_none_iff.mp hl
        have same := emptyClause emptyList
        simp only [List.getLast?_cons, hl, Option.getD_none, Option.some.injEq] at latest
        subst latest
        rw [same]
        exact ⟨returned, resource⟩
      | some found =>
        simp only [List.getLast?_cons, hl, Option.getD_some, Option.some.injEq] at latest
        subst latest
        exact lastClause found hl

/-- **A fenced session commits nothing.** From a residual whose handle is fenced at its slot,
every run of a session under `RelyGap` gaps pauses at once with that residual. -/
theorem session_fenced {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {key : Usize} {frame : List Desc.Claim}
    {residual : Residual} {before after : desc.Store} {progress : Progress E}
    {receipts : List desc.prepared.Receipt}
    (session : Session invoker (RelyGap key frame) residual before progress after receipts)
    (compiled : Compiled residual.prepared)
    (unfinished : residual.next.val < residual.prepared.tails.val.length + 1)
    (invariant : Desc.StoreInvariant before) (fenced : Fenced key before residual.attempted) :
    (∃ error, progress = .Paused error residual) ∧ receipts = [] := by
  induction session with
  | last run =>
    obtain ⟨paused, _, none, _⟩ :=
      run_fenced law run compiled unfinished invariant.shape .Stale fenced.stale
    exact ⟨paused, none⟩
  | pause run gap rest later =>
    obtain ⟨⟨error, same⟩, middleEq, none, _⟩ :=
      run_fenced law run compiled unfinished invariant.shape .Stale fenced.stale
    injection same with _ pausedEq
    subst pausedEq
    subst middleEq
    have rely := Rely.closure gap.steps
    obtain ⟨progressEq, laterNone⟩ :=
      later compiled unfinished (rely.invariant invariant) (fenced.rely rely)
    exact ⟨progressEq, by simp [none, laterNone]⟩

/-- Model events of some bits followed by a model result. -/
private theorem traceEvents_bits (key : Usize) (bits : List Bool) (model : Ending × List Bool) :
    traceEvents key (model.1, bits ++ model.2) =
      bits.map (desc.Event.Write key) ++ traceEvents key model := by
  simp [traceEvents, List.map_append, List.append_assoc]

/-- Receipt events of a concatenation. -/
private theorem receiptTrace_append (left right : List desc.prepared.Receipt) :
    receiptTrace (left ++ right) = receiptTrace left ++ receiptTrace right := by
  simp [receiptTrace, List.flatMap_append]

/-- **A stopped session follows the model from any residual.** The induction behind T3, carrying
current or fenced: each current pause contributes its bits, a gap either keeps the slot or fences
the residual, a fenced residual never stops, and the last run is `run_trace_from`. -/
private theorem session_from {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) (key : Usize) (frame : List Desc.Claim)
    {residual : Residual} {before after : desc.Store} {execution : Execution}
    {receipts : List desc.prepared.Receipt}
    (session : Session invoker (RelyGap key frame) residual before (.Stopped execution) after
      receipts)
    (prepared : Prepared) (compiled : Compiled prepared) (kept : residual.prepared = prepared)
    (checked : RecordsChecked prepared.source) (profile : Profile prepared.source)
    (built : build prepared.source = ok profile) (first : Bool)
    (origin : Desc.Claim) (sameOwner : residual.attempted = origin.handle)
    (keyed : origin.handle.key = key) (owns : Desc.Owns before (origin :: frame))
    (room : ResumeRoom prepared residual.next before origin.state)
    (bound : origin.state.epoch.val + origin.state.allowance.val ≤ U64.max)
    (pending : Pending profile first residual origin.state) :
    receiptTrace receipts =
        traceEvents origin.state.key (modelFrom profile first residual.next.val origin.state) ∧
      (∃ others, after.trace.val = before.trace.val ++ others ∧
        (traceEvents origin.state.key
          (modelFrom profile first residual.next.val origin.state)).Sublist others) ∧
      execution.stop = endingStop (modelFrom profile first residual.next.val origin.state).1 ∧
      ((modelFrom profile first residual.next.val origin.state).1 = .faulted →
        Desc.Owns after frame ∧ ∃ last, receipts.getLast? = some last ∧ last.owner = none) ∧
      ((modelFrom profile first residual.next.val origin.state).1 ≠ .faulted →
        ∃ owner returned, Desc.Owns after (⟨owner, returned⟩ :: frame) ∧
          returned.prefix.val = origin.state.prefix.val ++
            (modelFrom profile first residual.next.val origin.state).2 ∧
          (receipts = [] → owner = origin.handle ∧ returned = origin.state) ∧
          ∀ last, receipts.getLast? = some last →
            last.owner = some owner ∧ last.outcome.resource = some returned) := by
  generalize hp : (Progress.Stopped execution : Progress E) = progress at session
  induction session generalizing origin with
  | @last limits residual before after provider final progress receipts attempts run =>
    subst hp
    have epoch : origin.state.epoch.val + min origin.state.allowance.val
        (cut ((calls profile first).drop residual.next.val)).length ≤ U64.max := by
      have := Nat.min_le_left origin.state.allowance.val
        (cut ((calls profile first).drop residual.next.val)).length
      omega
    obtain ⟨traceEq, storeEq, stopEq, faultClause, liveClause⟩ := run_trace_from law run
      prepared compiled kept checked profile built first origin frame sameOwner owns room epoch
      pending execution rfl
    exact ⟨traceEq, ⟨_, storeEq, List.Sublist.refl _⟩, stopEq, faultClause, liveClause⟩
  | @pause limits residual paused before middle resumedStore after provider final error progress
      receipts tail attempts run gap rest later =>
    obtain ⟨resumed, bits, preparedEq, attemptedEq, _, unfinished, ownsMiddle, roomMiddle,
      pendingPaused, handleKey, stateKey, conserved, prefixEq, _, eventsEq, middleTrace, modelEq,
      emptyClause, lastClause⟩ := run_pause_from law run prepared compiled kept checked profile
      built first origin frame sameOwner owns room pending
    have rely := Rely.closure gap.steps
    have viewed : desc.Store.view middle paused.attempted = ok (.Ok resumed.state) := by
      rw [attemptedEq]
      exact ownsMiddle.head
    rcases Rely.current_or_fenced rely (by rw [attemptedEq, handleKey, keyed]) viewed with
      current | fenced
    · have ownsResumed : Desc.Owns resumedStore (resumed :: frame) := by
        apply ownsMiddle.transport (rely.invariant ownsMiddle.invariant)
        intro claim member
        rcases List.mem_cons.mp member with rfl | inFrame
        · rw [← attemptedEq, current, viewed]
        · exact gap.framed claim inFrame
      have roomResumed : ResumeRoom prepared paused.next resumedStore resumed.state := by
        have := gap.room resumed.state (by rw [preparedEq]; exact roomMiddle)
        rwa [preparedEq] at this
      obtain ⟨traceTail, ⟨others, afterTrace, sublist⟩, stopTail, faultTail, liveTail⟩ :=
        later preparedEq resumed attemptedEq (by rw [handleKey, keyed]) ownsResumed roomResumed
          (by omega) pendingPaused hp
      obtain ⟨added, addedEq⟩ := rely.grows
      rw [modelEq]
      generalize modelFrom profile first paused.next.val resumed.state = model at *
      rw [stateKey] at traceTail sublist
      refine ⟨?_, ⟨receiptTrace receipts ++ (added ++ others), ?_, ?_⟩, stopTail, ?_, ?_⟩
      · rw [receiptTrace_append, eventsEq, traceTail, traceEvents_bits]
      · rw [afterTrace, addedEq, middleTrace]
        simp [List.append_assoc]
      · rw [traceEvents_bits, ← eventsEq]
        exact List.Sublist.append (List.Sublist.refl _)
          (sublist.trans (List.sublist_append_right _ _))
      · intro faulted
        obtain ⟨framed, last, latest, none⟩ := faultTail faulted
        exact ⟨framed, last, by rw [List.getLast?_append, latest]; rfl, none⟩
      · intro live
        obtain ⟨owner, returned, ownsAfter, prefixTail, emptyTail, lastTail⟩ := liveTail live
        refine ⟨owner, returned, ownsAfter,
          by rw [prefixTail, prefixEq, List.append_assoc], ?_, ?_⟩
        · intro empty
          obtain ⟨none, laterNone⟩ := List.append_eq_nil_iff.mp empty
          obtain ⟨ownerEq, returnedEq⟩ := emptyTail laterNone
          rw [emptyClause none] at ownerEq returnedEq
          exact ⟨ownerEq, returnedEq⟩
        · intro last latest
          rw [List.getLast?_append] at latest
          cases hl : tail.getLast? with
          | some found =>
            rw [hl] at latest
            have same : found = last := by simpa using latest
            subst same
            exact lastTail found hl
          | none =>
            rw [hl] at latest
            obtain ⟨ownerEq, returnedEq⟩ := emptyTail (List.getLast?_eq_none_iff.mp hl)
            rw [ownerEq, returnedEq]
            exact lastClause last (by simpa using latest)
    · exfalso
      obtain ⟨⟨error, progressEq⟩, _⟩ := session_fenced law rest
        (by rw [preparedEq]; exact compiled) (by rw [preparedEq]; exact unfinished)
        (rely.invariant ownsMiddle.invariant) (by rw [attemptedEq] at fenced ⊢; exact fenced)
      rw [← hp] at progressEq
      cases progressEq

/-- A stopped session from an unfinished residual commits a receipt. -/
private theorem Session.receipts_ne_nil {I E : Type}
    {invoker : vave.continuation.protected.Invoker I E}
    {Gap : desc.Store → Residual → desc.Store → Prop} {residual : Residual}
    {before after : desc.Store} {execution : Execution} {receipts : List desc.prepared.Receipt}
    (session : Session invoker Gap residual before (.Stopped execution) after receipts)
    (count : Usize) (size : Prepared.invocations residual.prepared = ok count)
    (within : residual.next < count) : receipts ≠ [] := by
  generalize hp : (Progress.Stopped execution : Progress E) = progress at session
  induction session with
  | @last limits residual before after provider final progress receipts attempts run =>
    subst hp
    cases run with
    | completed _ _ _ other otherSize finished =>
      have same : count = other := Result.ok.inj (size.symm.trans otherSize)
      subst same
      exact absurd within finished
    | stopped => simp
    | continued => simp
  | @pause limits residual paused before middle resumed after provider final error progress
      receipts tail attempts run gap rest later =>
    obtain ⟨preparedEq, other, otherSize, otherWithin⟩ := run_paused run
    have same : other = count := ok.inj (otherSize.symm.trans size)
    subst same
    have nonempty := later (by rw [preparedEq]; exact otherSize) otherWithin hp
    intro empty
    exact nonempty (List.append_eq_nil_iff.mp empty).2

/-- The initial residual's pending call is the model's first call. -/
private theorem pending_initial (prepared : Prepared) (compiled : Compiled prepared)
    (profile : Profile prepared.source) (first : Bool)
    (firstCall : owned.sequence.Captured.first prepared.source =
      ok (prepared.source.program.source.first.operation, first))
    (entry : desc.Handle) (journal : Journal) (state : desc.State) :
    Pending profile first ⟨prepared, 0#usize, false, entry, journal⟩ state := by
  intro operation whenEven whenOdd rest split
  have zero : (0#usize : Usize).val = 0 := rfl
  simp only [calls, zero, List.drop_zero, List.cons.injEq, Prod.mk.injEq] at split
  obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := split
  obtain ⟨bit, firstEq, programEq⟩ := compiled.2.2.2
  have same : bit = first := by
    have pair := Result.ok.inj (firstEq.symm.trans firstCall)
    simp only [Prod.mk.injEq, true_and] at pair
    exact pair
  rw [pending_first, programEq, same]
  cases odd state.prefix.val.length <;> rfl

/-- The model from the initial position is the trace of the entry state. -/
private theorem model_initial {source : owned.sequence.Captured} (profile : Profile source)
    (first : Bool) (state : desc.State) :
    modelFrom profile first (0#usize : Usize).val state =
      trace profile first (odd state.prefix.val.length) state.allowance.val := by
  simp [modelFrom, trace]

/-- **Session adequacy**. A session from the initial residual
that stops, with other holders' store operations between its pauses and resumes, writes exactly
the trace of the unpaused model: the receipts of all runs, in order, record the events of
`trace profile first (odd n) a`, where `n` and `a` are the prefix length and allowance of the
entry state; the store trace extends the entry trace by a list in which those events occur in
order; the session stops as the trace ends; and unless it faulted, the last receipt's handle
owns the entry prefix followed by the model bits. No premise keeps other holders off the slot,
and no epoch premise is assumed beyond the entry bound. -/
theorem session_trace {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker)
    (prepared : Prepared) (compiled : Compiled prepared)
    (checked : RecordsChecked prepared.source) (profile : Profile prepared.source)
    (built : build prepared.source = ok profile) (first : Bool)
    (firstCall : owned.sequence.Captured.first prepared.source =
      ok (prepared.source.program.source.first.operation, first))
    (entry : desc.Handle) (journal : Journal) (before : desc.Store) (state : desc.State)
    (frame : List Desc.Claim) (owns : Desc.Owns before (⟨entry, state⟩ :: frame))
    (room : ResumeRoom prepared 0#usize before state)
    (bound : state.epoch.val + state.allowance.val ≤ U64.max)
    {execution : Execution} {after : desc.Store} {receipts : List desc.prepared.Receipt}
    (session : Session invoker (RelyGap entry.key frame)
      ⟨prepared, 0#usize, false, entry, journal⟩ before (.Stopped execution) after receipts) :
    receiptTrace receipts = traceEvents entry.key
        (trace profile first (odd state.prefix.val.length) state.allowance.val) ∧
      (∃ others, after.trace.val = before.trace.val ++ others ∧
        (traceEvents entry.key
          (trace profile first (odd state.prefix.val.length) state.allowance.val)).Sublist
          others) ∧
      execution.stop =
        endingStop (trace profile first (odd state.prefix.val.length) state.allowance.val).1 ∧
      ∃ last, receipts.getLast? = some last ∧
        ((trace profile first (odd state.prefix.val.length) state.allowance.val).1 = .faulted →
          last.owner = none ∧ Desc.Owns after frame) ∧
        ((trace profile first (odd state.prefix.val.length) state.allowance.val).1 ≠ .faulted →
          ∃ owner returned, last.owner = some owner ∧ last.outcome.resource = some returned ∧
            Desc.Owns after (⟨owner, returned⟩ :: frame) ∧
            returned.prefix.val = state.prefix.val ++
              (trace profile first (odd state.prefix.val.length) state.allowance.val).2) := by
  have keyEq : state.key = entry.key := (owns.invariant.view_ok owns.head).1
  obtain ⟨traceEq, storeClause, stopEq, faultClause, liveClause⟩ := session_from law entry.key
    frame session prepared compiled rfl checked profile built first ⟨entry, state⟩ rfl rfl owns
    room bound (pending_initial prepared compiled profile first firstCall entry journal state)
  simp only [model_initial, keyEq] at traceEq storeClause stopEq faultClause liveClause
  obtain ⟨actual, actualSize, _, positive⟩ := compiled_count prepared compiled
  have nonempty := Session.receipts_ne_nil session actual actualSize
    (by change 0 < actual.val; omega)
  obtain ⟨last, latest⟩ : ∃ last, receipts.getLast? = some last := by
    cases h : receipts.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) nonempty
    | some last => exact ⟨last, rfl⟩
  refine ⟨traceEq, storeClause, stopEq, last, latest, ?_, ?_⟩
  · intro faulted
    obtain ⟨framed, found, foundLatest, none⟩ := faultClause faulted
    have same : found = last := Option.some.inj (foundLatest.symm.trans latest)
    subst same
    exact ⟨none, framed⟩
  · intro live
    obtain ⟨owner, returned, ownsAfter, prefixEq, _, lastClause⟩ := liveClause live
    obtain ⟨ownerEq, resourceEq⟩ := lastClause last latest
    exact ⟨owner, returned, ownerEq, resourceEq, ownsAfter, prefixEq⟩

/-- **Session adequacy at one store.** If nothing happens between each pause and its resume, the
store receives exactly the events of the unpaused model; the rest is `session_trace`. -/
theorem session_trace_same {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker)
    (prepared : Prepared) (compiled : Compiled prepared)
    (checked : RecordsChecked prepared.source) (profile : Profile prepared.source)
    (built : build prepared.source = ok profile) (first : Bool)
    (firstCall : owned.sequence.Captured.first prepared.source =
      ok (prepared.source.program.source.first.operation, first))
    (entry : desc.Handle) (journal : Journal) (before : desc.Store) (state : desc.State)
    (frame : List Desc.Claim) (owns : Desc.Owns before (⟨entry, state⟩ :: frame))
    (room : ResumeRoom prepared 0#usize before state)
    (bound : state.epoch.val + state.allowance.val ≤ U64.max)
    {execution : Execution} {after : desc.Store} {receipts : List desc.prepared.Receipt}
    (session : Session invoker Same ⟨prepared, 0#usize, false, entry, journal⟩ before
      (.Stopped execution) after receipts) :
    receiptTrace receipts = traceEvents entry.key
        (trace profile first (odd state.prefix.val.length) state.allowance.val) ∧
      after.trace.val = before.trace.val ++ traceEvents entry.key
        (trace profile first (odd state.prefix.val.length) state.allowance.val) ∧
      execution.stop =
        endingStop (trace profile first (odd state.prefix.val.length) state.allowance.val).1 ∧
      ∃ last, receipts.getLast? = some last ∧
        ((trace profile first (odd state.prefix.val.length) state.allowance.val).1 = .faulted →
          last.owner = none ∧ Desc.Owns after frame) ∧
        ((trace profile first (odd state.prefix.val.length) state.allowance.val).1 ≠ .faulted →
          ∃ owner returned, last.owner = some owner ∧ last.outcome.resource = some returned ∧
            Desc.Owns after (⟨owner, returned⟩ :: frame) ∧
            returned.prefix.val = state.prefix.val ++
              (trace profile first (odd state.prefix.val.length) state.allowance.val).2) := by
  obtain ⟨traceEq, _, stopEq, rest⟩ := session_trace law prepared compiled checked profile built
    first firstCall entry journal before state frame owns room bound
    (Session.mono (fun _ _ _ same => RelyGap.same same) session)
  refine ⟨traceEq, ?_, stopEq, rest⟩
  rw [Session.same_trace law session prepared compiled rfl owns.invariant.shape, traceEq]

/-- A paused session from any residual has written the model's leading bits. -/
private theorem session_prefix_from {I E : Type}
    {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) (key : Usize) (frame : List Desc.Claim)
    {residual final : Residual} {before after : desc.Store}
    {error : desc.prepared.PrepareError E} {receipts : List desc.prepared.Receipt}
    (session : Session invoker (RelyGap key frame) residual before (.Paused error final) after
      receipts)
    (prepared : Prepared) (compiled : Compiled prepared) (kept : residual.prepared = prepared)
    (checked : RecordsChecked prepared.source) (profile : Profile prepared.source)
    (built : build prepared.source = ok profile) (first : Bool)
    (origin : Desc.Claim) (sameOwner : residual.attempted = origin.handle)
    (keyed : origin.handle.key = key) (owns : Desc.Owns before (origin :: frame))
    (room : ResumeRoom prepared residual.next before origin.state)
    (pending : Pending profile first residual origin.state) :
    ∃ (bits : List Bool) (model : Ending × List Bool),
      receiptTrace receipts = bits.map (desc.Event.Write origin.state.key) ∧
      receipts.length = bits.length ∧ final.next.val = residual.next.val + bits.length ∧
      modelFrom profile first residual.next.val origin.state = (model.1, bits ++ model.2) := by
  generalize hp : (Progress.Paused error final : Progress E) = progress at session
  induction session generalizing origin with
  | @last limits residual before after provider final' progress receipts attempts run =>
    subst hp
    obtain ⟨resumed, bits, _, _, nextEq, _, _, _, _, _, _, _, _, lengthEq, eventsEq, _, modelEq,
      _, _⟩ := run_pause_from law run prepared compiled kept checked profile built first origin
      frame sameOwner owns room pending
    exact ⟨bits, _, eventsEq, lengthEq, nextEq, modelEq⟩
  | @pause limits residual paused before middle resumedStore after provider final' error' progress
      receipts tail attempts run gap rest later =>
    obtain ⟨resumed, bits, preparedEq, attemptedEq, nextEq, unfinished, ownsMiddle, roomMiddle,
      pendingPaused, handleKey, stateKey, _, _, lengthEq, eventsEq, _, modelEq, _, _⟩ :=
      run_pause_from law run prepared compiled kept checked profile built first origin frame
        sameOwner owns room pending
    have rely := Rely.closure gap.steps
    have viewed : desc.Store.view middle paused.attempted = ok (.Ok resumed.state) := by
      rw [attemptedEq]
      exact ownsMiddle.head
    rcases Rely.current_or_fenced rely (by rw [attemptedEq, handleKey, keyed]) viewed with
      current | fenced
    · have ownsResumed : Desc.Owns resumedStore (resumed :: frame) := by
        apply ownsMiddle.transport (rely.invariant ownsMiddle.invariant)
        intro claim member
        rcases List.mem_cons.mp member with rfl | inFrame
        · rw [← attemptedEq, current, viewed]
        · exact gap.framed claim inFrame
      have roomResumed : ResumeRoom prepared paused.next resumedStore resumed.state := by
        have := gap.room resumed.state (by rw [preparedEq]; exact roomMiddle)
        rwa [preparedEq] at this
      obtain ⟨more, model, eventsTail, lengthTail, nextTail, modelTail⟩ :=
        later preparedEq resumed attemptedEq (by rw [handleKey, keyed]) ownsResumed roomResumed
          pendingPaused hp
      refine ⟨bits ++ more, model, ?_, ?_, ?_, ?_⟩
      · rw [receiptTrace_append, eventsEq, eventsTail, stateKey, List.map_append]
      · simp [lengthEq, lengthTail]
      · simp only [List.length_append]
        omega
      · rw [modelEq, modelTail]
        simp
    · obtain ⟨⟨_, progressEq⟩, none⟩ := session_fenced law rest
        (by rw [preparedEq]; exact compiled) (by rw [preparedEq]; exact unfinished)
        (rely.invariant ownsMiddle.invariant) (by rw [attemptedEq] at fenced ⊢; exact fenced)
      rw [← hp] at progressEq
      injection progressEq with _ finalEq
      subst finalEq
      subst none
      exact ⟨bits, _, by rw [List.append_nil]; exact eventsEq, by simp [lengthEq], nextEq,
        modelEq⟩

/-- **Prefix safety**. A session from the initial residual that
ends paused has committed one call per written bit, and its receipts record the first `next`
writes of the unpaused model, whether or not other holders fenced it on the way. -/
theorem session_prefix {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker)
    (prepared : Prepared) (compiled : Compiled prepared)
    (checked : RecordsChecked prepared.source) (profile : Profile prepared.source)
    (built : build prepared.source = ok profile) (first : Bool)
    (firstCall : owned.sequence.Captured.first prepared.source =
      ok (prepared.source.program.source.first.operation, first))
    (entry : desc.Handle) (journal : Journal) (before : desc.Store) (state : desc.State)
    (frame : List Desc.Claim) (owns : Desc.Owns before (⟨entry, state⟩ :: frame))
    (room : ResumeRoom prepared 0#usize before state)
    {error : desc.prepared.PrepareError E} {paused : Residual} {after : desc.Store}
    {receipts : List desc.prepared.Receipt}
    (session : Session invoker (RelyGap entry.key frame)
      ⟨prepared, 0#usize, false, entry, journal⟩ before (.Paused error paused) after receipts) :
    receipts.length = paused.next.val ∧
      receiptTrace receipts =
        ((trace profile first (odd state.prefix.val.length) state.allowance.val).2.take
          paused.next.val).map (desc.Event.Write entry.key) := by
  have keyEq : state.key = entry.key := (owns.invariant.view_ok owns.head).1
  obtain ⟨bits, model, eventsEq, lengthEq, nextEq, modelEq⟩ := session_prefix_from law entry.key
    frame session prepared compiled rfl checked profile built first ⟨entry, state⟩ rfl rfl owns
    room (pending_initial prepared compiled profile first firstCall entry journal state)
  have zero : (0#usize : Usize).val = 0 := rfl
  rw [zero, Nat.zero_add] at nextEq
  rw [model_initial] at modelEq
  simp only at eventsEq
  rw [modelEq, nextEq, List.take_left, eventsEq, keyEq]
  exact ⟨lengthEq, rfl⟩

end Minerva.Verification.Vave.Sequence.Readout


/-- info: 'Minerva.Verification.Vave.Sequence.Readout.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.row

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Profile' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Profile

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.build

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.row_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.row_length

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.build_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.build_rows

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.build_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.build_lengths

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.build_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.build_total

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.odd' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.odd

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.output' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.output

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.observe

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.observe_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.observe_eq

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.states' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.states

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.State' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.State

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.decode

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.step

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.generator

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.out' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.out

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.decode_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.decode_value

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.reachable

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.decode_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.decode_add

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.decode_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.decode_succ

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.step_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.step_zero

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.step_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.step_add

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.out_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.out_decode

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.out_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.out_injective

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.decode_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.decode_exact

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.firstDifference' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.firstDifference

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.firstDifference_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.firstDifference_none

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.firstDifference_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.firstDifference_some

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.distinguishing_component' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.distinguishing_component

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.select_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.select_witness

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.prepared_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.prepared_selected

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.cut_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.cut_selected

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.continued_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.continued_selected

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.RunReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.RunReadout

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.run_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.run_readout

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.caller_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.caller_readout

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Ending' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Ending

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Call' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Call

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.runCalls' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.runCalls

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.cut' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.cut

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.runCalls_cut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.runCalls_cut

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.runCalls_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.runCalls_length

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.runCalls_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.runCalls_eq_iff

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.calls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.calls

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.trace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.trace

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.effective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.effective

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.trace_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.trace_length

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.trace_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.trace_eq_iff

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.calls_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.calls_selected

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.HistoryCall' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.HistoryCall

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.alternate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.alternate

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.runHistory' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.runHistory

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.compressFrom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.compressFrom

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.runHistory_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.runHistory_eq

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.runHistory_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.runHistory_eq_iff

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.traceEvents' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.traceEvents

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.endingStop' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.endingStop

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.modelFrom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.modelFrom

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.odd_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.odd_succ

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.calls_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.calls_length

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.calls_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.calls_tail

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.epoch_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.epoch_below

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.primitive_provenance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.primitive_provenance

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.call_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.call_outcome

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.run_trace_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.run_trace_from

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.run_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.run_trace

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.traceEvents_ne_epoch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.traceEvents_ne_epoch

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.run_epoch_ceiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.run_epoch_ceiling

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.EpochRoom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.EpochRoom

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.EpochRoom.owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.EpochRoom.owned

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.EpochRoom.below_ceiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.EpochRoom.below_ceiling

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.EpochRoom.empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.EpochRoom.empty

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.EpochRoom.allocate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.EpochRoom.allocate

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.EpochRoom.advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.EpochRoom.advance

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.EpochRoom.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.EpochRoom.close

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.EpochRoom.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.EpochRoom.run

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.EpochRoom.suspend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.EpochRoom.suspend

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.EpochRoom.force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.EpochRoom.force

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.EpochRoom.discard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.EpochRoom.discard

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.EpochRoom.invoke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.EpochRoom.invoke

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Run.epoch_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Run.epoch_room

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.run_trace_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.run_trace_bounded

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.run_fenced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.run_fenced

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.run_lease_exhausted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.run_lease_exhausted

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.resume_after_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.resume_after_copy

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Rely' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Rely

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Rely.allocate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Rely.allocate

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Rely.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Rely.advance

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Rely.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Rely.close

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Rely.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Rely.run

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Rely.suspend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Rely.suspend

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Rely.force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Rely.force

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Rely.discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Rely.discard

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Rely.invoke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Rely.invoke

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Fenced' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Fenced

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Pending

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.RelyGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.RelyGap

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Same' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Same

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Session' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Session

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.run_pause_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.run_pause_from

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.session_fenced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.session_fenced

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.session_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.session_trace

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.session_trace_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.session_trace_same

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.session_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.session_prefix

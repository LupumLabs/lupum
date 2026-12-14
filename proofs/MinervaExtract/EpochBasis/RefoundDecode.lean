/- Accepted wire maps carry affine bounds and compacted identity safety. -/
import EpochBasis.RefoundMap
import VersionVector.Semantics
import ResultModel.Dependent
import EpochBasis.ConstructedConsignment

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace EpochBasis.RefoundDecode

open metis.rhapsody.refound.wire
abbrev Map := Refound.Map
abbrev DecodeError := error.RefoundMapDecodeError
abbrev Budget := error.RefoundMapDecodeBudget
abbrev Compacted := alloc.collections.btree.map.BTreeMap metis.dot.Dot metis.dot.Dot Global
abbrev Counters := alloc.collections.btree.map.BTreeMap Std.U32 Std.U64 Global

private def Returns (result : Result α) (post : α → Prop) : Prop :=
  ∀ value, result = ok value → post value

private theorem returns_ok (value : α) (post : α → Prop) :
    Returns (ok value) post ↔ post value := by
  simp [Returns]

private theorem returns_bind (first : Result α) (next : α → Result β) (post : β → Prop) :
    Returns (first >>= next) post ↔
      ∀ value, first = ok value → Returns (next value) post := by
  cases first <;> simp [Returns]

private theorem returns_loop (body : α → Result (ControlFlow α β))
    (inv : α → Prop) (post : β → Prop)
    (step : ∀ state, inv state → Returns (body state) (fun result =>
      match result with | .cont next => inv next | .done value => post value)) :
    ∀ state, inv state → Returns (loop body state) post := by
  apply loop.fixpoint_induct body
    (motive := fun run => ∀ state, inv state → Returns (run state) post)
  · apply Lean.Order.admissible_pi_apply (fun state result => inv state → Returns result post)
    intro state
    apply Lean.Order.admissible_flatOrder
    simp [Returns]
  · intro run ih state valid value returned
    cases executed : body state with
    | fail error => simp [executed] at returned
    | div => simp [executed] at returned
    | ok result =>
      have preserved := step state valid result executed
      cases result with
      | cont next => exact ih next preserved value (by simpa [executed] using returned)
      | done result =>
        simp only [executed, Result.ok.injEq] at returned
        exact returned ▸ preserved

private theorem residual_returns (residual : core.result.Result core.convert.Infallible E)
    (value : core.result.Result T E)
    (returned : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      T (core.convert.FromSame E) residual = ok value) : ∃ error, value = .Err error := by
  cases residual with
  | Ok impossible => cases impossible
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at returned
    exact ⟨error, returned.symm⟩

private structure EntryTable (initial : List (Refound.Dot × Refound.Dot)) (station : Std.U32)
    (ceiling : Std.U64) (frontier : Nat) (entries : List (Refound.Dot × Refound.Dot)) : Prop where
  unique : Refound.UniqueImages entries
  ordered : Refound.Ordered entries
  members : ∀ old image, (old, image) ∈ entries → (old, image) ∈ initial ∨
    old.station = station ∧ image.station = station ∧ image.counter.val.val < frontier ∧
      old.counter.val.val ≤ ceiling.val
  retained : ∀ pair ∈ initial, pair ∈ entries
  complete : ∀ image : Refound.Dot, image.station = station → image.counter.val.val < frontier →
    ∃ old, (old, image) ∈ entries

private theorem EntryTable.insert {initial entries : List (Refound.Dot × Refound.Dot)}
    {station : Std.U32} {ceiling : Std.U64} {before after : Nat}
    (table : EntryTable initial station ceiling before entries)
    (prior : ∀ old image, (old, image) ∈ initial → image.station.val < station.val)
    (old image : Refound.Dot) (oldStation : old.station = station)
    (imageStation : image.station = station) (counter : image.counter.val.val = before)
    (sourceBound : old.counter.val.val ≤ ceiling.val)
    (fresh : (Refound.seekDot old entries).2.1 = none) (advance : after = before + 1) :
    EntryTable initial station ceiling after (Refound.insertDot old image entries) := by
  refine ⟨table.unique.insert old image ?_, table.ordered.insert old image, ?_, ?_, ?_⟩
  · intro previous member
    rcases table.members previous image member with earlier | ⟨_, _, bound, _⟩
    · have strict := prior previous image earlier
      simp only [imageStation, Nat.lt_irrefl] at strict
    · omega
  · intro source target member
    rcases Refound.insertDot_mem member with same | existing
    · cases same
      exact Or.inr ⟨oldStation, imageStation, by omega, sourceBound⟩
    · rcases table.members source target existing with earlier | ⟨sourceStation, targetStation, bound, sourceBound⟩
      · exact Or.inl earlier
      · exact Or.inr ⟨sourceStation, targetStation, by omega, sourceBound⟩
  · intro pair member
    exact (Refound.insertDot_fresh_mem fresh).mpr (Or.inr (table.retained pair member))
  · intro target station bound
    by_cases earlier : target.counter.val.val < before
    · obtain ⟨source, member⟩ := table.complete target station earlier
      exact ⟨source, (Refound.insertDot_fresh_mem fresh).mpr (Or.inr member)⟩
    · have counters : target.counter = image.counter := Subtype.ext (UScalar.eq_of_val_eq (by omega))
      have same : target = image := congrArg₂ metis.dot.Dot.mk (station.trans imageStation.symm) counters
      exact ⟨old, (Refound.insertDot_fresh_mem fresh).mpr (Or.inl (congrArg (Prod.mk old) same))⟩

private def entryFrontier (iter : core.ops.range.RangeInclusive Std.U64) : Nat :=
  if iter.exhausted = true ∨ iter.«end».val < iter.start.val then iter.«end».val + 1
  else iter.start.val

private theorem entry_next (iter : core.ops.range.RangeInclusive Std.U64) :
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepU64 iter
      ⦃ value next => next.«end» = iter.«end» ∧ match value with
        | none => entryFrontier iter = iter.«end».val + 1
        | some index => index.val = entryFrontier iter ∧ entryFrontier next = entryFrontier iter + 1 ⦄ := by
  step as ⟨value, next, post⟩
  by_cases empty : iter.exhausted = true ∨ iter.«end».val < iter.start.val
  · simp only [empty, ↓reduceIte] at post
    rcases post with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp [entryFrontier, empty]⟩
  · simp only [empty, ↓reduceIte] at post
    by_cases before : iter.start.val < iter.«end».val
    · simp only [before, ↓reduceIte] at post
      rcases post with ⟨rfl, start, last, exhausted⟩
      refine ⟨last, ?_, ?_⟩
      · simp [entryFrontier, empty]
      · simp only [entryFrontier, empty, last, exhausted, Bool.false_eq_true, false_or,
          start, ↓reduceIte]
        split <;> omega
    · simp only [before, ↓reduceIte] at post
      rcases post with ⟨rfl, start, last, exhausted⟩
      refine ⟨last, ?_, ?_⟩
      · simp [entryFrontier, empty]
      · simp only [entryFrontier, empty, last, exhausted, true_or, ↓reduceIte]
        omega

private abbrev EntryState := core.ops.range.RangeInclusive Std.U64 × Compacted × Std.Usize

private def EntryStateValid (initial : List (Refound.Dot × Refound.Dot)) (station : Std.U32)
    (ceiling limit : Std.U64) (state : EntryState) : Prop :=
  state.1.«end» = limit ∧ EntryTable initial station ceiling (entryFrontier state.1) state.2.1.entries

private def EntryResultValid (initial : List (Refound.Dot × Refound.Dot)) (station : Std.U32)
    (ceiling limit : Std.U64) (result : core.result.Result (Slice Std.U8) DecodeError × Compacted) : Prop :=
  match result.1 with
  | .Err _ => True
  | .Ok _ => EntryTable initial station ceiling (limit.val + 1) result.2.entries

private def EntryStepValid (initial : List (Refound.Dot × Refound.Dot)) (station : Std.U32)
    (ceiling limit : Std.U64) (result : ControlFlow EntryState
      (core.result.Result (Slice Std.U8) DecodeError × Compacted)) : Prop :=
  match result with
  | .cont state => EntryStateValid initial station ceiling limit state
  | .done result => EntryResultValid initial station ceiling limit result

private theorem checked_source_bound (index ceiling : Std.U64)
    (option : Option (core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner))
    (old : core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner)
    (checked : core.num.nonzero.NonZero.new U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner index =
      ok option)
    (filtered : core.option.Option.filter
      decode_entries.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedNonZeroU64NonZeroU64InnerBool
      option (index, ceiling) = ok (some old)) : old.val.val ≤ ceiling.val := by
  simp only [core.num.nonzero.NonZero.new, MinervaExtract.NonZeroModel.mk?] at checked
  split at checked
  · cases checked
    simp [core.option.Option.filter] at filtered
  · cases checked
    simp only [core.option.Option.filter,
      decode_entries.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedNonZeroU64NonZeroU64InnerBool.call_once] at filtered
    dsimp! only at filtered
    simp only [bind_tc_ok] at filtered
    split at filtered
    · simp only [Result.ok.injEq, Option.some.injEq] at filtered
      cases filtered
      simp_all only [UScalar.le_equiv, decide_eq_true_eq]
    · simp at filtered

private theorem entry_body (bytes rest : Slice Std.U8) (station : Std.U32) (ceiling limit : Std.U64)
    (initial : List (Refound.Dot × Refound.Dot))
    (prior : ∀ old image, (old, image) ∈ initial → image.station.val < station.val)
    (state : EntryState) (valid : EntryStateValid initial station ceiling limit state) :
    Returns (decode_entries_loop.body bytes rest station ceiling state.1 state.2.1 state.2.2)
      (EntryStepValid initial station ceiling limit) := by
  rcases state with ⟨iter, compacted, consumed⟩
  obtain ⟨last, table⟩ := valid
  obtain ⟨⟨value, next⟩, returned, nextLast, nextPost⟩ := WP.spec_imp_exists (entry_next iter)
  unfold decode_entries_loop.body
  rw [returned]
  simp only [bind_tc_ok]
  cases value with
  | none =>
    dsimp! only
    rw [returns_bind]
    intro tail indexed
    rw [returns_ok]
    change EntryTable initial station ceiling (limit.val + 1) compacted.entries
    simpa only [nextPost, show iter.«end» = limit from last] using table
  | some index =>
    obtain ⟨atFrontier, advance⟩ := nextPost
    dsimp! only
    repeat' (rw [returns_bind]; intro value returned)
    cases value with
    | Break residual =>
      dsimp! only
      rw [returns_bind]
      intro result returned
      obtain ⟨error, rfl⟩ := residual_returns _ _ returned
      simp [Returns, EntryStepValid, EntryResultValid]
    | Continue bytesValue =>
      dsimp! only
      rw [returns_bind]
      intro consumed' advanced
      rw [returns_bind]
      intro oldIndex decoded
      rw [returns_bind]
      intro oldOption checked
      rw [returns_bind]
      intro oldOption' filtered
      simp only [core.num.nonzero.NonZero.new, MinervaExtract.NonZeroModel.mk?]
      split
      · simp only [bind_tc_ok]
        cases oldOption' <;> simp [Returns, EntryStepValid, EntryResultValid]
      · simp only [bind_tc_ok]
        cases oldOption' with
        | none => simp [Returns, EntryStepValid, EntryResultValid]
        | some old =>
          have sourceBound := checked_source_bound oldIndex ceiling oldOption old checked filtered
          simp only [metis.dot.Dot.new, bind_tc_ok]
          rw [Refound.insert_exact]
          simp only [bind_tc_ok]
          dsimp! only
          split
          · simp [Returns, EntryStepValid, EntryResultValid]
          · rw [returns_ok]
            have fresh : (Refound.seekDot ⟨station, old⟩ compacted.entries).2.1 = none := by
              cases found : (Refound.seekDot ⟨station, old⟩ compacted.entries).2.1 <;>
                simp_all [core.option.Option.is_some]
            exact ⟨nextLast.trans last,
              table.insert prior _ _ rfl rfl atFrontier sourceBound fresh advance⟩

private theorem entry_loop (bytes rest : Slice Std.U8) (station : Std.U32) (ceiling limit : Std.U64)
    (initial : List (Refound.Dot × Refound.Dot))
    (prior : ∀ old image, (old, image) ∈ initial → image.station.val < station.val)
    (state : EntryState) (valid : EntryStateValid initial station ceiling limit state) :
    Returns (decode_entries_loop state.1 bytes rest station ceiling state.2.1 state.2.2)
      (EntryResultValid initial station ceiling limit) := by
  unfold decode_entries_loop
  apply returns_loop (inv := EntryStateValid initial station ceiling limit)
  · rintro ⟨iter, compacted, consumed⟩ valid
    dsimp! only
    intro result returned
    have checked := entry_body bytes rest station ceiling limit initial prior
      (iter, compacted, consumed) valid result returned
    cases result <;> exact checked
  · exact valid

private theorem entries_return (bytes rest : Slice Std.U8) (station : Std.U32)
    (ceiling count : Std.U64) (initial : Compacted) (unique : Refound.UniqueImages initial.entries)
    (ordered : Refound.Ordered initial.entries)
    (prior : ∀ old image, (old, image) ∈ initial.entries → image.station.val < station.val) :
    Returns (decode_entries bytes rest station ceiling count initial)
      (EntryResultValid initial.entries station ceiling count) := by
  unfold decode_entries
  simp only [core.ops.range.RangeInclusive.new, bind_tc_ok]
  apply entry_loop bytes rest station ceiling count initial.entries prior
    (⟨1#u64, count, false⟩, initial, 0#usize)
  refine ⟨rfl, unique, ordered, fun _ _ member => Or.inl member, fun _ member => member, ?_⟩
  intro image station bound
  have nonzero := image.counter.property
  simp only [entryFrontier] at bound
  split at bound <;> simp_all

/-- Accepted rows add only their station's one-based live images, preserving image uniqueness. -/
theorem entries_images (bytes rest tail : Slice Std.U8) (station : Std.U32)
    (ceiling count : Std.U64) (initial result : Compacted)
    (unique : Refound.UniqueImages initial.entries)
    (ordered : Refound.Ordered initial.entries)
    (prior : ∀ old image, (old, image) ∈ initial.entries → image.station.val < station.val)
    (accepted : decode_entries bytes rest station ceiling count initial = ok (.Ok tail, result)) :
    Refound.UniqueImages result.entries ∧
      ∀ old image, (old, image) ∈ result.entries → (old, image) ∈ initial.entries ∨
        old.station = station ∧ image.station = station ∧ image.counter.val.val ≤ count.val := by
  have table := entries_return bytes rest station ceiling count initial unique ordered prior _ accepted
  refine ⟨table.unique, ?_⟩
  intro old image member
  rcases table.members old image member with earlier | ⟨oldStation, imageStation, bound, _⟩
  · exact Or.inl earlier
  · exact Or.inr ⟨oldStation, imageStation, by omega⟩

/-- Accepted entry runs retain prior pairs and fill exactly the current station's live prefix. -/
theorem entries_domain (bytes rest tail : Slice Std.U8) (station : Std.U32)
    (ceiling count : Std.U64) (initial result : Compacted)
    (unique : Refound.UniqueImages initial.entries) (ordered : Refound.Ordered initial.entries)
    (prior : ∀ old image, (old, image) ∈ initial.entries → image.station.val < station.val)
    (accepted : decode_entries bytes rest station ceiling count initial = ok (.Ok tail, result)) :
    Refound.Ordered result.entries ∧ (∀ pair ∈ initial.entries, pair ∈ result.entries) ∧
      (∀ old image, (old, image) ∈ result.entries → (old, image) ∈ initial.entries ∨
        old.station = station ∧ old.counter.val.val ≤ ceiling.val) ∧
      ∀ image : Refound.Dot, image.station = station →
        ((∃ old, Refound.lookupDot old result.entries = some image) ↔ image.counter.val.val ≤ count.val) := by
  have table := entries_return bytes rest station ceiling count initial unique ordered prior _ accepted
  refine ⟨table.ordered, table.retained, ?_, ?_⟩
  · intro old image member
    rcases table.members old image member with earlier | ⟨station, _, _, bound⟩
    · exact Or.inl earlier
    · exact Or.inr ⟨station, bound⟩
  · intro image station
    constructor
    · rintro ⟨old, found⟩
      rcases table.members old image (Refound.lookupDot_mem found) with earlier | ⟨_, _, bound, _⟩
      · have strict := prior old image earlier
        simp only [station, Nat.lt_irrefl] at strict
      · omega
    · intro bound
      obtain ⟨old, member⟩ := table.complete image station (by omega)
      exact ⟨old, (table.ordered.lookup_iff old image).mpr member⟩

private def RowBound (result : core.result.Result (Std.U32 × Std.U64 × Std.U64 × Slice Std.U8)
    DecodeError × Std.U64 × Compacted) : Prop :=
  match result.1 with
  | .Err _ => True
  | .Ok (_, ceiling, live, _) => live.val ≤ ceiling.val

private theorem row_returns_bound (bytes rest : Slice Std.U8) (previous : Option Std.U32)
    (budget : Option Budget) (charged : Std.U64) (compacted : Compacted) :
    Returns (decode_row bytes rest previous budget charged compacted) RowBound := by
  unfold decode_row
  repeat'
    try dsimp! only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, RowBound]
    first
      | (rw [returns_bind]; intro value returned)
      | (rw [returns_ok]; first | trivial | (simp_all only [RowBound, UScalar.lt_equiv]; omega))
      | split
      | (simp_all only [UScalar.lt_equiv]; omega)

  all_goals
    obtain ⟨error, rfl⟩ := residual_returns _ _ returned
    simp [Returns, RowBound]

/-- The returned row carries its checked live/ceiling bound despite later internal mutation. -/
theorem row_bound (bytes rest : Slice Std.U8) (previous : Option Std.U32)
    (budget : Option Budget) (charged nextCharge : Std.U64) (compacted nextMap : Compacted)
    (station : Std.U32) (ceiling live : Std.U64) (tail : Slice Std.U8)
    (accepted : decode_row bytes rest previous budget charged compacted =
      ok (.Ok (station, ceiling, live, tail), nextCharge, nextMap)) : live.val ≤ ceiling.val :=
  row_returns_bound bytes rest previous budget charged compacted _ accepted

private def Earlier (previous : Option Std.U32) (station : Std.U32) : Prop :=
  ∀ value, previous = some value → value.val < station.val

private def PriorImages (previous : Option Std.U32) (entries : List (Refound.Dot × Refound.Dot)) : Prop :=
  ∀ old image, (old, image) ∈ entries →
    ∃ value, previous = some value ∧ image.station.val ≤ value.val

private theorem PriorImages.before {previous : Option Std.U32} {station : Std.U32}
    {entries : List (Refound.Dot × Refound.Dot)} (prior : PriorImages previous entries)
    (earlier : Earlier previous station) :
    ∀ old image, (old, image) ∈ entries → image.station.val < station.val := by
  intro old image member
  obtain ⟨value, same, bound⟩ := prior old image member
  exact bound.trans_lt (earlier value same)

private def RowImages (previous : Option Std.U32) (initial : Compacted)
    (result : core.result.Result (Std.U32 × Std.U64 × Std.U64 × Slice Std.U8)
      DecodeError × Std.U64 × Compacted) : Prop :=
  match result.1 with
  | .Err _ => True
  | .Ok (station, ceiling, count, _) =>
    Earlier previous station ∧ EntryTable initial.entries station ceiling (count.val + 1) result.2.2.entries

private theorem entries_row_return (bytes rest : Slice Std.U8) (station : Std.U32)
    (ceiling count charged : Std.U64) (initial : Compacted) (previous : Option Std.U32)
    (unique : Refound.UniqueImages initial.entries) (ordered : Refound.Ordered initial.entries)
    (prior : PriorImages previous initial.entries)
    (earlier : Earlier previous station) :
    Returns (do
      let (result, compacted) ← decode_entries bytes rest station ceiling count initial
      let flow ← core.result.Result.Insts.CoreOpsTry.branch result
      match flow with
      | .Continue tail => ok (core.result.Result.Ok (station, ceiling, count, tail), charged, compacted)
      | .Break residual => do
        let result ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.U32 × Std.U64 × Std.U64 × Slice Std.U8) (core.convert.FromSame DecodeError) residual
        ok (result, charged, compacted)) (RowImages previous initial) := by
  rw [returns_bind]
  rintro ⟨result, compacted⟩ returned
  have table := entries_return bytes rest station ceiling count initial unique ordered (prior.before earlier) _ returned
  cases result with
  | Err error =>
    simp [Returns, RowImages, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  | Ok tail =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    exact (returns_ok _ _).mpr ⟨earlier, table⟩

private theorem row_returns_images (bytes rest : Slice Std.U8) (previous : Option Std.U32)
    (budget : Option Budget) (charged : Std.U64) (compacted : Compacted)
    (unique : Refound.UniqueImages compacted.entries) (ordered : Refound.Ordered compacted.entries)
    (prior : PriorImages previous compacted.entries) :
    Returns (decode_row bytes rest previous budget charged compacted) (RowImages previous compacted) := by
  unfold decode_row
  repeat'
    try dsimp! only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame, core.convert.FromSame.from]
    first
      | apply entries_row_return
      | (rw [returns_bind]; intro value returned)
      | (rw [returns_ok]; trivial)
      | split
  all_goals first
    | assumption
    | (simp_all [Earlier, UScalar.le_equiv])
    | (obtain ⟨error, rfl⟩ := residual_returns _ _ returned; simp [Returns, RowImages])

/-- Every station, including absent and fully swept stations, has a safe affine offset. -/
def Bounded (map : Map) : Prop :=
  ∀ station, (VersionVector.getValue station map.live.entries).val ≤
    (VersionVector.getValue station map.ceilings.counters.entries).val

/-- Accepted maps have canonical sparse rows and a complete compacted image domain. -/
structure Valid (map : Map) : Prop where
  bounded : Bounded map
  compacted : Refound.CompactedLaw map
  domain : Refound.CompactedDomain map
  ceilings_canonical : MinervaExtract.OrderedEntries.Canonical map.ceilings.counters.entries
  live_canonical : MinervaExtract.OrderedEntries.Canonical map.live.entries

private def TablesBound (ceilings : metis.version_vector.VersionVector) (live : Counters) : Prop :=
  ∀ station, (VersionVector.getValue station live.entries).val ≤
    (VersionVector.getValue station ceilings.counters.entries).val

private theorem observe_bound (ceilings : metis.version_vector.VersionVector) (live : Counters)
    (station : Std.U32) (ceiling : Std.U64) (bounded : TablesBound ceilings live) :
    TablesBound ⟨⟨VersionVector.observePure station ceiling ceilings.counters.entries⟩⟩ live := by
  intro query
  change _ ≤ (MinervaExtract.OrderedEntries.get
    (MinervaExtract.OrderedEntries.observe station ceiling ceilings.counters.entries) query).val
  rw [MinervaExtract.OrderedEntries.observe_get_max]
  split
  · exact (bounded query).trans (Nat.le_max_left _ _)
  · exact bounded query

private theorem observe_counters (ceilings : metis.version_vector.VersionVector)
    (station : Std.U32) (ceiling : Std.U64) :
    (∀ query, (VersionVector.getValue query ceilings.counters.entries).val ≤
      (VersionVector.getValue query (VersionVector.observePure station ceiling ceilings.counters.entries)).val) ∧
    ceiling.val ≤ (VersionVector.getValue station
      (VersionVector.observePure station ceiling ceilings.counters.entries)).val := by
  constructor
  · intro query
    change _ ≤ (MinervaExtract.OrderedEntries.get
      (MinervaExtract.OrderedEntries.observe station ceiling ceilings.counters.entries) query).val
    rw [MinervaExtract.OrderedEntries.observe_get_max]
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  · change _ ≤ (MinervaExtract.OrderedEntries.get
      (MinervaExtract.OrderedEntries.observe station ceiling ceilings.counters.entries) station).val
    rw [MinervaExtract.OrderedEntries.observe_get_max]
    simp only [↓reduceIte]
    exact Nat.le_max_right _ _

private theorem insert_bound (ceilings : metis.version_vector.VersionVector) (live : Counters)
    (station : Std.U32) (ceiling count : Std.U64) (bounded : TablesBound ceilings live)
    (row : count.val ≤ ceiling.val) :
    TablesBound ⟨⟨VersionVector.observePure station ceiling ceilings.counters.entries⟩⟩
      ⟨VersionVector.insertValue station count live.entries⟩ := by
  intro query
  change (MinervaExtract.OrderedEntries.get
      (MinervaExtract.OrderedEntries.insert station count live.entries) query).val ≤
    (MinervaExtract.OrderedEntries.get
      (MinervaExtract.OrderedEntries.observe station ceiling ceilings.counters.entries) query).val
  rw [MinervaExtract.OrderedEntries.get_insert, MinervaExtract.OrderedEntries.observe_get_max]
  by_cases same : station.val = query.val
  · simp only [same, if_true]
    exact row.trans (Nat.le_max_right _ _)
  · have reverse : query.val ≠ station.val := Ne.symm same
    simp only [same, reverse, if_false]
    exact bounded query

private structure TablesValid (previous : Option Std.U32) (compacted : Compacted)
    (ceilings : metis.version_vector.VersionVector) (live : Counters) : Prop where
  bounded : TablesBound ceilings live
  unique : Refound.UniqueImages compacted.entries
  ordered : Refound.Ordered compacted.entries
  range : ∀ old image, (old, image) ∈ compacted.entries →
    image.station = old.station ∧ image.counter.val.val ≤ (VersionVector.getValue old.station live.entries).val
  prior : PriorImages previous compacted.entries
  source : ∀ old image, (old, image) ∈ compacted.entries →
    old.counter.val.val ≤ (VersionVector.getValue old.station ceilings.counters.entries).val
  complete : ∀ image : Refound.Dot, image.counter.val.val ≤ (VersionVector.getValue image.station live.entries).val →
    ∃ old, (old, image) ∈ compacted.entries
  ceilings_canonical : MinervaExtract.OrderedEntries.Canonical ceilings.counters.entries
  live_canonical : MinervaExtract.OrderedEntries.Canonical live.entries

private theorem TablesValid.extend {previous : Option Std.U32} {before after : Compacted}
    {ceilings ceilings' : metis.version_vector.VersionVector} {live live' : Counters}
    {station : Std.U32} {ceiling count : Std.U64}
    (valid : TablesValid previous before ceilings live) (earlier : Earlier previous station)
    (table : EntryTable before.entries station ceiling (count.val + 1) after.entries)
    (bounded : TablesBound ceilings' live')
    (preserve : ∀ query, query.val < station.val →
      VersionVector.getValue query live'.entries = VersionVector.getValue query live.entries)
    (current : 0 < count.val → VersionVector.getValue station live'.entries = count)
    (ceilingGrow : ∀ query, (VersionVector.getValue query ceilings.counters.entries).val ≤
      (VersionVector.getValue query ceilings'.counters.entries).val)
    (ceilingCurrent : ceiling.val ≤ (VersionVector.getValue station ceilings'.counters.entries).val)
    (covered : ∀ image : Refound.Dot, image.counter.val.val ≤ (VersionVector.getValue image.station live'.entries).val →
      image.counter.val.val ≤ (VersionVector.getValue image.station live.entries).val ∨
        image.station = station ∧ image.counter.val.val ≤ count.val)
    (ceilingsCanonical : MinervaExtract.OrderedEntries.Canonical ceilings'.counters.entries)
    (liveCanonical : MinervaExtract.OrderedEntries.Canonical live'.entries) :
    TablesValid (some station) after ceilings' live' := by
  have prior := valid.prior.before earlier
  refine ⟨bounded, table.unique, table.ordered, ?_, ?_, ?_, ?_, ceilingsCanonical, liveCanonical⟩
  · intro old image member
    rcases table.members old image member with previous | ⟨oldStation, imageStation, bound, _⟩
    · obtain ⟨same, bound⟩ := valid.range old image previous
      have strict : old.station.val < station.val := same ▸ prior old image previous
      rw [preserve old.station strict]
      exact ⟨same, bound⟩
    · have positive : 0 < count.val := by
        have nonzero := image.counter.property
        omega
      rw [oldStation, current positive]
      exact ⟨imageStation, by omega⟩
  · intro old image member
    refine ⟨station, rfl, ?_⟩
    rcases table.members old image member with previous | ⟨_, same, _, _⟩
    · exact (prior old image previous).le
    · exact same ▸ Nat.le_refl _
  · intro old image member
    rcases table.members old image member with previous | ⟨oldStation, _, _, bound⟩
    · exact (valid.source old image previous).trans (ceilingGrow old.station)
    · simpa only [oldStation] using bound.trans ceilingCurrent
  · intro image bound
    rcases covered image bound with prior | ⟨station, bound⟩
    · obtain ⟨old, member⟩ := valid.complete image prior
      exact ⟨old, table.retained (old, image) member⟩
    · exact table.complete image station (by omega)

private theorem TablesValid.map {previous : Option Std.U32} {compacted : Compacted}
    {ceilings : metis.version_vector.VersionVector} {live : Counters}
    (valid : TablesValid previous compacted ceilings live) : Valid ⟨compacted, ceilings, live⟩ := by
  refine {
    bounded := valid.bounded
    compacted := Refound.CompactedLaw.of_entries _ valid.unique valid.range
    domain := ⟨valid.ordered, ?_, ?_⟩
    ceilings_canonical := valid.ceilings_canonical
    live_canonical := valid.live_canonical }
  · intro old image found
    exact valid.source old image (Refound.lookupDot_mem found)
  · intro image bound
    obtain ⟨old, member⟩ := valid.complete image bound
    exact ⟨old, (valid.ordered.lookup_iff old image).mpr member⟩

private theorem tables_empty : TablesValid none ⟨[]⟩ ⟨⟨[]⟩⟩ ⟨[]⟩ := by
  refine ⟨fun _ => Nat.le_refl 0, by simp [Refound.UniqueImages], by simp [Refound.Ordered],
    by simp, by simp [PriorImages], by simp, ?_, by simp, by simp⟩
  intro image bound
  have nonzero := image.counter.property
  change image.counter.val.val ≤ 0 at bound
  omega

private def MapValid (result : core.result.Result Map DecodeError) : Prop :=
  match result with | .Err _ => True | .Ok map => Valid map

private abbrev DecodeState := core.ops.range.Range Std.U64 × Slice Std.U8 × Compacted ×
  metis.version_vector.VersionVector × Counters × Option Std.U32 × Std.U64

private def StateValid (state : DecodeState) : Prop :=
  TablesValid state.2.2.2.2.2.1 state.2.2.1 state.2.2.2.1 state.2.2.2.2.1

private def StepValid (result : ControlFlow DecodeState (core.result.Result Map DecodeError)) : Prop :=
  match result with | .cont state => StateValid state | .done result => MapValid result

private theorem row_step (bytes rest : Slice Std.U8) (previous : Option Std.U32)
    (budget : Option Budget) (charged : Std.U64) (compacted : Compacted)
    (iter : core.ops.range.Range Std.U64) (ceilings : metis.version_vector.VersionVector)
    (live : Counters) (valid : TablesValid previous compacted ceilings live) :
    Returns (do
      let (r, charged, compacted) ← decode_row bytes rest previous budget charged compacted
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue row => do
        let (station, ceiling, count, tail) := row
        let ceilings ← metis.version_vector.VersionVector.observe ceilings station ceiling
        if count > 0#u64 then
          let (_, live) ← alloc.collections.btree.map.BTreeMap.insert
            core.core.clone.CloneGlobal core.cmp.OrdU32 live station count
          ok (ControlFlow.cont (iter, tail, compacted, ceilings, live, some station, charged))
        else ok (ControlFlow.cont (iter, tail, compacted, ceilings, live, some station, charged))
      | .Break residual => do
        let r ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Map (core.convert.FromSame DecodeError) residual
        ok (ControlFlow.done r)) StepValid := by
  rw [returns_bind]
  rintro ⟨result, charged', compacted'⟩ returned
  have row := row_returns_bound bytes rest previous budget charged compacted _ returned
  have images := row_returns_images bytes rest previous budget charged compacted valid.unique valid.ordered
    valid.prior _ returned
  dsimp! only
  cases result with
  | Err error =>
    dsimp! only
    simp [Returns, StepValid, MapValid,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  | Ok result =>
    rcases result with ⟨station, ceiling, count, tail⟩
    simp only [RowBound] at row
    obtain ⟨earlier, table⟩ := images
    obtain ⟨ceilingGrow, ceilingCurrent⟩ := observe_counters ceilings station ceiling
    have ceilingsCanonical : MinervaExtract.OrderedEntries.Canonical
        (VersionVector.observePure station ceiling ceilings.counters.entries) :=
      ⟨VersionVector.positive_observePure station ceiling _ valid.ceilings_canonical.1,
        VersionVector.ordered_observePure station ceiling _ valid.ceilings_canonical.2⟩
    dsimp! only
    simp only [bind_tc_ok]
    try dsimp! only
    rw [VersionVector.observe_eq_pure]
    simp only [bind_tc_ok]
    split
    · rename_i positive
      rw [VersionVector.btree_insert_eq]
      simp only [bind_tc_ok]
      dsimp! only
      rw [returns_ok]
      dsimp! only [StepValid, StateValid]
      apply valid.extend earlier table
        (insert_bound ceilings live station ceiling count valid.bounded row)
        (ceilingGrow := ceilingGrow) (ceilingCurrent := ceilingCurrent)
        (ceilingsCanonical := ceilingsCanonical)
        (liveCanonical := ⟨VersionVector.positive_insertValue station count _ valid.live_canonical.1
          (by scalar_tac),
          VersionVector.ordered_insertValue station count _ valid.live_canonical.2⟩)
      · intro query strict
        change MinervaExtract.OrderedEntries.get (MinervaExtract.OrderedEntries.insert station count live.entries)
          query = _
        rw [MinervaExtract.OrderedEntries.get_insert]
        have different : query.val ≠ station.val := by omega
        simp only [different, ↓reduceIte]
      · intro _
        change MinervaExtract.OrderedEntries.get (MinervaExtract.OrderedEntries.insert station count live.entries)
          station = _
        simp only [MinervaExtract.OrderedEntries.get_insert, ↓reduceIte]
      · intro image bound
        change image.counter.val.val ≤ (MinervaExtract.OrderedEntries.get
          (MinervaExtract.OrderedEntries.insert station count live.entries) image.station).val at bound
        rw [MinervaExtract.OrderedEntries.get_insert] at bound
        by_cases same : image.station.val = station.val
        · simp only [same, ↓reduceIte] at bound
          exact Or.inr ⟨UScalar.eq_of_val_eq same, bound⟩
        · simp only [same, ↓reduceIte] at bound
          exact Or.inl bound
    · rw [returns_ok]
      apply valid.extend earlier table (observe_bound ceilings live station ceiling valid.bounded)
        (ceilingGrow := ceilingGrow) (ceilingCurrent := ceilingCurrent)
        (ceilingsCanonical := ceilingsCanonical) (liveCanonical := valid.live_canonical)
      · intro _ _
        rfl
      · intro positive
        simp_all only [UScalar.lt_equiv]
        have zero : (0#u64).val = 0 := rfl
        omega
      · intro _ bound
        exact Or.inl bound


private theorem body0_valid (bytes : Slice Std.U8) (state : DecodeState)
    (valid : StateValid state) :
    Returns (RefoundMap.decode_loop0.body bytes state.1 state.2.1 state.2.2.1
      state.2.2.2.1 state.2.2.2.2.1 state.2.2.2.2.2.1 state.2.2.2.2.2.2) StepValid := by
  rcases state with ⟨iter, rest, compacted, ceilings, live, previous, charged⟩
  unfold RefoundMap.decode_loop0.body
  rw [returns_bind]
  rintro ⟨entry, iter'⟩ returned
  dsimp! only
  cases entry with
  | none =>
    rw [returns_bind]
    intro empty returned
    split
    · rw [returns_ok]
      exact valid.map
    · rw [returns_bind]
      intro consumed returned
      simp [Returns, StepValid, MapValid]
  | some index =>
    dsimp! only
    exact row_step bytes rest previous none charged compacted iter' ceilings live valid

private theorem loop0_valid (bytes : Slice Std.U8) (state : DecodeState)
    (valid : StateValid state) :
    Returns (RefoundMap.decode_loop0 state.1 bytes state.2.1 state.2.2.1
      state.2.2.2.1 state.2.2.2.2.1 state.2.2.2.2.2.1 state.2.2.2.2.2.2) MapValid := by
  unfold RefoundMap.decode_loop0
  apply returns_loop (inv := StateValid)
  · rintro ⟨iter, rest, compacted, ceilings, live, previous, charged⟩ valid
    dsimp! only
    intro result returned
    have checked := body0_valid bytes (iter, rest, compacted, ceilings, live, previous, charged) valid result returned
    cases result <;> exact checked
  · exact valid

private theorem body1_valid (bytes : Slice Std.U8) (budget : Budget) (state : DecodeState)
    (valid : StateValid state) :
    Returns (RefoundMap.decode_loop1.body bytes budget state.1 state.2.1 state.2.2.1
      state.2.2.2.1 state.2.2.2.2.1 state.2.2.2.2.2.1 state.2.2.2.2.2.2) StepValid := by
  rcases state with ⟨iter, rest, compacted, ceilings, live, previous, charged⟩
  unfold RefoundMap.decode_loop1.body
  rw [returns_bind]
  rintro ⟨entry, iter'⟩ returned
  dsimp! only
  cases entry with
  | none =>
    rw [returns_bind]
    intro empty returned
    split
    · rw [returns_ok]
      exact valid.map
    · rw [returns_bind]
      intro consumed returned
      simp [Returns, StepValid, MapValid]
  | some index =>
    dsimp! only
    exact row_step bytes rest previous (some budget) charged compacted iter' ceilings live valid

private theorem loop1_valid (bytes : Slice Std.U8) (budget : Budget) (state : DecodeState)
    (valid : StateValid state) :
    Returns (RefoundMap.decode_loop1 state.1 bytes budget state.2.1 state.2.2.1
      state.2.2.2.1 state.2.2.2.2.1 state.2.2.2.2.2.1 state.2.2.2.2.2.2) MapValid := by
  unfold RefoundMap.decode_loop1
  apply returns_loop (inv := StateValid)
  · rintro ⟨iter, rest, compacted, ceilings, live, previous, charged⟩ valid
    dsimp! only
    intro result returned
    have checked := body1_valid bytes budget (iter, rest, compacted, ceilings, live, previous, charged) valid result returned
    cases result <;> exact checked
  · exact valid

private theorem loop0_empty (iter : core.ops.range.Range Std.U64) (bytes rest : Slice Std.U8) :
    Returns (RefoundMap.decode_loop0 iter bytes rest ⟨[]⟩ ⟨⟨[]⟩⟩ ⟨[]⟩ none 0#u64) MapValid := by
  exact loop0_valid bytes (iter, rest, ⟨[]⟩, ⟨⟨[]⟩⟩, ⟨[]⟩, none, 0#u64)
    tables_empty

private theorem loop1_empty (iter : core.ops.range.Range Std.U64) (bytes rest : Slice Std.U8) (budget : Budget) :
    Returns (RefoundMap.decode_loop1 iter bytes budget rest ⟨[]⟩ ⟨⟨[]⟩⟩ ⟨[]⟩ none 0#u64) MapValid := by
  exact loop1_valid bytes budget (iter, rest, ⟨[]⟩, ⟨⟨[]⟩⟩, ⟨[]⟩, none, 0#u64)
    tables_empty

private theorem decode_returns_valid (bytes : Slice Std.U8) (budget : Option Budget) :
    Returns (RefoundMap.decode bytes budget) MapValid := by
  unfold RefoundMap.decode
  repeat'
    try dsimp! only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame, core.convert.FromSame.from,
      alloc.collections.btree.map.BTreeMapKVGlobal.new,
      metis.version_vector.VersionVector.new]
    all_goals first
      | (rw [returns_bind]; intro value returned)
      | (rw [returns_ok]; trivial)
      | split
  all_goals
    simp_all -failIfUnchanged only [alloc.collections.btree.map.BTreeMapKVGlobal.new,
      metis.version_vector.VersionVector.new, bind_tc_ok, Result.ok.injEq]
  all_goals
    subst_vars
    try simp only [loop0_empty, loop1_empty]
  all_goals
    intro value returned
    obtain ⟨error, rfl⟩ := residual_returns _ _ returned
    trivial

/-- Every accepted map has canonical rows, safe affine bounds, and a complete injective compacted prefix. -/
theorem accepted_valid (bytes : Slice Std.U8) (budget : Option Budget) (map : Map)
    (accepted : RefoundMap.decode bytes budget = ok (.Ok map)) : Valid map :=
  decode_returns_valid bytes budget (.Ok map) accepted

/-- The unbudgeted extraction root retains the accepted-map identity invariant. -/
theorem from_bytes_valid (bytes : Slice Std.U8) (map : Map)
    (accepted : refound_map_from_bytes_extraction_root bytes = ok (.Ok map)) : Valid map :=
  accepted_valid bytes none map accepted

/-- Budget refusals do not weaken the invariant of maps that are accepted. -/
theorem from_bytes_with_budget_valid (bytes : Slice Std.U8) (budget : Budget) (map : Map)
    (accepted : refound_map_from_bytes_with_budget_extraction_root bytes budget = ok (.Ok map)) : Valid map :=
  accepted_valid bytes (some budget) map accepted

/-- Successful decoding establishes every queried affine bound without a caller premise. -/
theorem accepted_bound (bytes : Slice Std.U8) (budget : Option Budget) (map : Map)
    (accepted : RefoundMap.decode bytes budget = ok (.Ok map)) : Bounded map :=
  (accepted_valid bytes budget map accepted).bounded

/-- The unbudgeted public decoder carries the same successful-map invariant. -/
theorem from_bytes_bound (bytes : Slice Std.U8) (map : Map)
    (accepted : refound_map_from_bytes_extraction_root bytes = ok (.Ok map)) : Bounded map :=
  accepted_bound bytes none map accepted

/-- Caller budgets change refusal behavior, while accepted maps retain all affine bounds. -/
theorem from_bytes_with_budget_bound (bytes : Slice Std.U8) (budget : Budget) (map : Map)
    (accepted : refound_map_from_bytes_with_budget_extraction_root bytes budget = ok (.Ok map)) :
    Bounded map :=
  accepted_bound bytes (some budget) map accepted

/-- A decoded map discharges translation's pointwise bound for any dot. -/
theorem Bounded.translate_spec (map : Map) (bounded : Bounded map) (dot : Refound.Dot) :
    metis.rhapsody.refound.RefoundMap.translate map dot ⦃ Refound.Image map dot ⦄ :=
  Refound.translate_spec map dot (bounded dot.station)


/-- A map carrying canonical row storage and the complete compacted/affine invariants. -/
abbrev Certified := { map : Map // Valid map }

/-- Attach the decoder invariants to the actual generated result, retaining every effect. -/
noncomputable def certify (bytes : Slice Std.U8) (budget : Option Budget) :
    Result (core.result.Result Certified DecodeError) :=
  MinervaExtract.ResultModel.Dependent.certify Valid (RefoundMap.decode bytes budget)
    (accepted_valid bytes budget)

/-- Proof erasure preserves refusal payloads, outer failure, divergence, and the successful map. -/
theorem certify_erases (bytes : Slice Std.U8) (budget : Option Budget) :
    MinervaExtract.ResultModel.Dependent.chain (certify bytes budget)
      (fun map => ok (.Ok map.val)) = RefoundMap.decode bytes budget :=
  MinervaExtract.ResultModel.Dependent.certify_erases Valid _ _

/-- Certification neither admits another map nor excludes an accepted one. -/
theorem certify_success (bytes : Slice Std.U8) (budget : Option Budget) (map : Certified) :
    certify bytes budget = ok (.Ok map) ↔ RefoundMap.decode bytes budget = ok (.Ok map.val) :=
  MinervaExtract.ResultModel.Dependent.certify_success Valid _ _ map

/-- Distinct source identities cannot produce the same emitted identity through a certified map. -/
theorem Certified.translate_injective (map : Certified) (left right image : Refound.Dot)
    (before : metis.rhapsody.refound.RefoundMap.translate map.val left = ok (some image))
    (after : metis.rhapsody.refound.RefoundMap.translate map.val right = ok (some image)) : left = right :=
  map.property.compacted.image_injective
    ((Refound.translate_iff map.val left (map.property.bounded left.station) _).mp before)
    ((Refound.translate_iff map.val right (map.property.bounded right.station) _).mp after)

/-- The map certificate discharges all visited-station bounds in constructed materialization. -/
theorem Certified.construct_spec (map : Certified) (frags : ConstructedConsignment.Fragments)
    (capacity : ArenaBuilder.nodeBudget frags.val.length ≤ Std.U32.max)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64)
    (slotsFit : ArenaRefresh.leafSlots frags.val ≤ Std.Usize.max)
    (visibleFit : ArenaRefresh.leafVisible frags.val ≤ Std.Usize.max) :
    ConstructedConsignment.construct frags map.val ⦃ ConstructedConsignment.Subject frags map.val ⦄ :=
  ConstructedConsignment.construct_spec frags map.val capacity widths slotsFit visibleFit
    (fun slot _ => map.property.bounded slot.1.station)

/-- The actual membership observation needs only the constructor's resource premises. -/
theorem Certified.contains_spec (map : Certified) (frags : ConstructedConsignment.Fragments)
    (query : SlotFold.Dot)
    (capacity : ArenaBuilder.nodeBudget frags.val.length ≤ Std.U32.max)
    (widths : ∀ frag ∈ frags.val, frag.len.val ≤ 64)
    (slotsFit : ArenaRefresh.leafSlots frags.val ≤ Std.Usize.max)
    (visibleFit : ArenaRefresh.leafVisible frags.val ≤ Std.Usize.max) :
    (do
      let parts ← ConstructedConsignment.construct frags map.val
      metis.dot_set.dot_set_contains_extraction_root parts.visible query)
      ⦃ result => ∃ parts, ConstructedConsignment.construct frags map.val = ok parts ∧
        ConstructedConsignment.Subject frags map.val parts ∧ result.1 = parts.visible ∧
        (result.2 = true ↔ ConsignmentSupport.VisibleImage map.val
          (frags.val.flatMap SlotBuffers.fragmentSlots) (Station.taggedDot query)) ⦄ :=
  ConstructedConsignment.contains_spec frags map.val query capacity widths slotsFit visibleFit
    (fun slot _ => map.property.bounded slot.1.station)

end EpochBasis.RefoundDecode

/-- info: 'EpochBasis.RefoundDecode.row_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.row_bound

/-- info: 'EpochBasis.RefoundDecode.accepted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.accepted_bound

/-- info: 'EpochBasis.RefoundDecode.from_bytes_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.from_bytes_bound

/-- info: 'EpochBasis.RefoundDecode.from_bytes_with_budget_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.from_bytes_with_budget_bound

/-- info: 'EpochBasis.RefoundDecode.Bounded.translate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.Bounded.translate_spec

/-- info: 'EpochBasis.RefoundDecode.certify_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.certify_erases

/-- info: 'EpochBasis.RefoundDecode.certify_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.certify_success

/-- info: 'EpochBasis.RefoundDecode.Certified.construct_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.Certified.construct_spec

/-- info: 'EpochBasis.RefoundDecode.Certified.contains_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.Certified.contains_spec

/-- info: 'EpochBasis.RefoundDecode.entries_images' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.entries_images

/-- info: 'EpochBasis.RefoundDecode.accepted_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.accepted_valid

/-- info: 'EpochBasis.RefoundDecode.from_bytes_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.from_bytes_valid

/-- info: 'EpochBasis.RefoundDecode.from_bytes_with_budget_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.from_bytes_with_budget_valid

/-- info: 'EpochBasis.RefoundDecode.Certified.translate_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.Certified.translate_injective

/-- info: 'EpochBasis.RefoundDecode.entries_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.RefoundDecode.entries_domain

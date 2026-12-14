import Minerva.Verification.DependentPayload.OccurrenceSharedCost
import Minerva.Verification.DependentPayload.OccurrenceSharedMaps
import Mathlib.Tactic.IntervalCases

/-! Concrete generated packet evaluation and overwrite-only prefix storage.
No initialization condition is imposed on cells outside the committed represented. -/

namespace Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation

open Aeneas Aeneas.Std Result WP dependent_occurrence_shared
open Minerva.Affect.DependentCode

local instance (raw : shared_seed.Seed) : Decidable ((Maps.seed raw).Valid) := by
  unfold Maps.seed Minerva.Affect.DependentCode.SharedSource.Seed.Valid
  infer_instance

theorem width_exact (root : shared_seed.Tri) :
    dependent_occurrence_shared.shared_seed.width root = ok
      (match root with | .Zero => 2#usize | .One => 3#usize | .Two => 4#usize) := by
  cases root <;> rfl

theorem width_value (root : shared_seed.Tri) (width : Usize)
    (returned : dependent_occurrence_shared.shared_seed.width root = ok width) :
    width.val = (Maps.tri root).width ∧ 2 ≤ width.val ∧ width.val ≤ 4 := by
  cases root <;> simp only [dependent_occurrence_shared.shared_seed.width, Result.ok.injEq] at returned <;>
    subst width <;> simp [Maps.tri, Minerva.Affect.DependentCode.Tri.width]

theorem seed_valid_exact (raw : shared_seed.Seed) :
    dependent_occurrence_shared.shared_seed.seed_valid raw =
      ok (decide ((Maps.seed raw).Valid)) := by
  rcases raw with ⟨root, descriptor, child⟩
  cases root <;> cases descriptor <;>
    simp [dependent_occurrence_shared.shared_seed.seed_valid,
      dependent_occurrence_shared.shared_seed.tri_equal, dependent_occurrence_shared.shared_seed.width,
      Maps.seed, Maps.ordinal, Maps.tri, Minerva.Affect.DependentCode.SharedSource.Seed.Valid,
      Minerva.Affect.DependentCode.Tri.width]

theorem site_tag_equal_exact (left right : SiteTag) :
    dependent_occurrence_shared.site_tag_equal left right =
      ok (decide (Maps.siteTag left = Maps.siteTag right)) := by
  cases left <;> cases right <;>
    simp [dependent_occurrence_shared.site_tag_equal, Maps.siteTag]
  exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

theorem ordinalPacket_valid (raw : shared_seed.Ordinal) (valid : (Maps.ordinal raw).Valid) :
    Maps.ordinalPacket raw = some ((Maps.ordinal raw).packet valid) := by
  exact dif_pos valid

theorem packet_ordinal_valid (raw : shared_seed.Ordinal) (valid : (Maps.ordinal raw).Valid) :
    Maps.packet (.Ordinal raw) = some ⟨.ordinal, (Maps.ordinal raw).packet valid⟩ := by
  simp [Maps.packet, ordinalPacket_valid raw valid]

theorem bits_invalid (origin : shared_seed.Ordinal) (width : Usize) (head rest : Bool)
    (measured : dependent_occurrence_shared.shared_seed.width origin.descriptor = ok width)
    (outside : width.val ≤ origin.child.val) :
    dependent_occurrence_shared.shared_seed.bits origin head rest = ok none := by
  simp [dependent_occurrence_shared.shared_seed.bits, measured,
    show ¬ origin.child.val < width.val by omega]

theorem bits_total (origin : shared_seed.Ordinal) (head rest : Bool) :
    ∃ result, dependent_occurrence_shared.shared_seed.bits origin head rest = ok result := by
  cases descriptor : origin.descriptor <;>
    simp only [dependent_occurrence_shared.shared_seed.bits, descriptor,
      dependent_occurrence_shared.shared_seed.width, bind_tc_ok] <;>
    split
  all_goals first
    | exact ⟨_, rfl⟩
    | split <;> exact ⟨_, rfl⟩

theorem bits_valid (origin : shared_seed.Ordinal) (valid : (Maps.ordinal origin).Valid)
    (head rest : Bool) :
    ∃ raw, dependent_occurrence_shared.shared_seed.bits origin head rest = ok (some raw) ∧
      Maps.packet raw = some ⟨.bits, ⟨(Maps.ordinal origin).packet valid,
        fun index => if index.val = 0 then head else rest⟩⟩ := by
  have bounded : origin.child.val < 4 := by
    cases chosen : origin.descriptor <;>
      simp [SharedSource.Ordinal.Valid, Maps.ordinal, Maps.tri, chosen, Tri.width] at valid <;> omega
  interval_cases child : origin.child.val
  all_goals
    obtain ⟨width, measured⟩ : ∃ width,
        dependent_occurrence_shared.shared_seed.width origin.descriptor = ok width := by
      cases origin.descriptor <;> exact ⟨_, rfl⟩
    have inside : origin.child < width := by
      have value := (width_value _ _ measured).1
      have less : origin.child.val < (Maps.tri origin.descriptor).width := valid
      rw [← value] at less
      scalar_tac
    simp only [dependent_occurrence_shared.shared_seed.bits, measured, bind_tc_ok,
      show ¬ origin.child >= width by scalar_tac, ↓reduceIte, child]
    refine ⟨_, rfl, ?_⟩
    simp only [Maps.packet, ordinalPacket_valid origin valid, Maps.bitsData]
    simp only [SharedSource.Ordinal.packet, Maps.ordinal, child, List.length_cons,
      List.length_nil, Nat.zero_add, ↓reduceDIte]
    congr 3
    funext index
    rcases index with ⟨index, indexBound⟩
    simp only [child] at indexBound
    interval_cases index <;> rfl

theorem packet_ordinal_inversion (raw : shared_seed.Packet) (value : Packet .ordinal)
    (decoded : Maps.packet raw = some ⟨.ordinal, value⟩) :
    ∃ ordinal, raw = .Ordinal ordinal ∧
      ∃ valid : (Maps.ordinal ordinal).Valid, value = (Maps.ordinal ordinal).packet valid := by
  cases raw with
  | Ordinal ordinal =>
      by_cases valid : (Maps.ordinal ordinal).Valid
      · refine ⟨ordinal, rfl, valid, ?_⟩
        simpa [packet_ordinal_valid ordinal valid] using decoded.symm
      · have missing : Maps.ordinalPacket ordinal = none := dif_neg valid
        simp [Maps.packet, missing] at decoded
  | Bits origin data =>
      simp only [Maps.packet] at decoded
      split at decoded
      · contradiction
      · split at decoded
        · have impossible := congrArg (Option.map Sigma.fst) decoded
          simp only [Option.map_some] at impossible
          cases impossible
        · contradiction

theorem ordinal_packet_eq (origin : shared_seed.Ordinal) (valid : (Maps.ordinal origin).Valid)
    (value : Packet .ordinal)
    (descriptor : (Maps.tri origin.descriptor).interpret = value.1)
    (child : origin.child.val = value.2.val) : (Maps.ordinal origin).packet valid = value := by
  rcases value with ⟨descriptorValue, childValue⟩
  dsimp only at descriptor child
  cases descriptor
  dsimp only [SharedSource.Ordinal.packet, Maps.ordinal]
  congr 1
  exact Fin.ext child

private theorem set_opt_some {α : Type} (items : List α) (index : Nat) (value : α) :
    items.set_opt index (some value) = items.set index value := by
  induction items generalizing index with
  | nil => simp [List.set_opt]
  | cons head tail ih => cases index <;> simp [List.set_opt, ih]

private theorem set_opt_none {α : Type} (items : List α) (index : Nat) :
    items.set_opt index none = items := by
  induction items generalizing index with
  | nil => simp [List.set_opt]
  | cons head tail ih => cases index <;> simp [List.set_opt, ih]

theorem frame_at_exact (scratch : Scratch) (index : Usize) :
    dependent_occurrence_shared.frame_at scratch index = ok
      (match (scratch.frames.val[index.val]?).bind (·.value) with
       | none => .Err .Invariant
       | some value => .Ok value) := by
  simp only [dependent_occurrence_shared.frame_at, alloc.vec.Vec.deref, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_tc_ok]
  cases lookup : scratch.frames.val[index.val]? with
  | none => rfl
  | some slot => cases value : slot.value <;> simp [value]

theorem tag_at_exact (scratch : Scratch) (index : Usize) :
    dependent_occurrence_shared.tag_at scratch index = ok
      (match (scratch.tags.val[index.val]?).bind (·.value) with
       | none => .Err .Invariant
       | some value => .Ok value) := by
  simp only [dependent_occurrence_shared.tag_at, alloc.vec.Vec.deref, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_tc_ok]
  cases lookup : scratch.tags.val[index.val]? with
  | none => rfl
  | some slot => cases value : slot.value <;> simp [value]

theorem store_frame_exact (scratch : Scratch) (index : Usize) (value : Frame)
    (prior : FrameSlot) (located : scratch.frames.val[index.val]? = some prior) :
    dependent_occurrence_shared.store_frame scratch index value =
      ok (.Ok (), { scratch with frames := scratch.frames.set index ⟨some value⟩ }) := by
  simp [dependent_occurrence_shared.store_frame, alloc.vec.Vec.deref_mut, lift, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq, located, Slice.set_opt,
    alloc.vec.Vec.set, set_opt_some]

theorem store_tag_exact (scratch : Scratch) (index : Usize) (value : SiteTag)
    (prior : TagSlot) (located : scratch.tags.val[index.val]? = some prior) :
    dependent_occurrence_shared.store_tag scratch index value =
      ok (.Ok (), { scratch with tags := scratch.tags.set index ⟨some value⟩ }) := by
  simp [dependent_occurrence_shared.store_tag, alloc.vec.Vec.deref_mut, lift, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq, located, Slice.set_opt,
    alloc.vec.Vec.set, set_opt_some]

theorem store_frame_capacity (scratch : Scratch) (index : Usize)
    (missing : scratch.frames.val[index.val]? = none) (value : Frame) :
    dependent_occurrence_shared.store_frame scratch index value = ok (.Err .Capacity, scratch) := by
  simp [dependent_occurrence_shared.store_frame, alloc.vec.Vec.deref_mut, lift, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq, missing, Slice.set_opt, set_opt_none]

theorem store_tag_capacity (scratch : Scratch) (index : Usize)
    (missing : scratch.tags.val[index.val]? = none) (value : SiteTag) :
    dependent_occurrence_shared.store_tag scratch index value = ok (.Err .Capacity, scratch) := by
  simp [dependent_occurrence_shared.store_tag, alloc.vec.Vec.deref_mut, lift, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq, missing, Slice.set_opt, set_opt_none]

theorem store_frame_overwrites_stale (scratch : Scratch) (index : Usize) (value : Frame)
    (bound : index.val < scratch.frames.val.length) :
    ∃ after, dependent_occurrence_shared.store_frame scratch index value = ok (.Ok (), after) ∧
      after.tags = scratch.tags ∧
      dependent_occurrence_shared.frame_at after index = ok (.Ok value) ∧
      ∀ earlier : Usize, earlier.val < index.val →
        dependent_occurrence_shared.frame_at after earlier =
          dependent_occurrence_shared.frame_at scratch earlier := by
  let prior := scratch.frames.val[index.val]
  have located : scratch.frames.val[index.val]? = some prior := by simp [prior, bound]
  refine ⟨{ scratch with frames := scratch.frames.set index ⟨some value⟩ },
    store_frame_exact scratch index value prior located, rfl, ?_, ?_⟩
  · simp [frame_at_exact, alloc.vec.Vec.set, bound]
  · intro earlier before
    rw [frame_at_exact, frame_at_exact]
    simp [alloc.vec.Vec.set, show index.val ≠ earlier.val by omega]

theorem store_tag_overwrites_stale (scratch : Scratch) (index : Usize) (value : SiteTag)
    (bound : index.val < scratch.tags.val.length) :
    ∃ after, dependent_occurrence_shared.store_tag scratch index value = ok (.Ok (), after) ∧
      after.frames = scratch.frames ∧
      dependent_occurrence_shared.tag_at after index = ok (.Ok value) ∧
      ∀ earlier : Usize, earlier.val < index.val →
        dependent_occurrence_shared.tag_at after earlier =
          dependent_occurrence_shared.tag_at scratch earlier := by
  let prior := scratch.tags.val[index.val]
  have located : scratch.tags.val[index.val]? = some prior := by simp [prior, bound]
  refine ⟨{ scratch with tags := scratch.tags.set index ⟨some value⟩ },
    store_tag_exact scratch index value prior located, rfl, ?_, ?_⟩
  · simp [tag_at_exact, alloc.vec.Vec.set, bound]
  · intro earlier before
    rw [tag_at_exact, tag_at_exact]
    simp [alloc.vec.Vec.set, show index.val ≠ earlier.val by omega]

theorem read_input_word (word : alloc.vec.Vec SiteTag) (index : Usize) (meter after : Meter)
    (charged : dependent_occurrence_shared.tick meter .Input = ok (.Ok (), after)) :
    dependent_occurrence_shared.read_input (.Word word) index meter = ok
      ((match word.val[index.val]? with | none => .Err .Path | some value => .Ok value), after) := by
  simp [dependent_occurrence_shared.read_input, charged, core.result.Result.Insts.CoreOpsTry.branch,
    alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
  cases word.val[index.val]? <;> rfl

theorem read_input_address (tags : alloc.vec.Vec Tag) (index : Usize) (meter after : Meter)
    (charged : dependent_occurrence_shared.tick meter .Input = ok (.Ok (), after)) :
    dependent_occurrence_shared.read_input (.Address tags) index meter = ok
      ((match tags.val[index.val]? with
        | some (.Site value) => .Ok value
        | _ => .Err .Path), after) := by
  simp [dependent_occurrence_shared.read_input, charged, core.result.Result.Insts.CoreOpsTry.branch,
    alloc.vec.Vec.deref, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
  cases tags.val[index.val]? with
  | none => rfl
  | some tag => cases tag <;> rfl

theorem read_input_resource (input : OccSharedPathInput) (index : Usize) (meter : Meter)
    (empty : meter.remaining = 0#usize) :
    dependent_occurrence_shared.read_input input index meter = ok (.Err .Resource, meter) := by
  simp [dependent_occurrence_shared.read_input, Cost.tick_resource meter .Input empty,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

def retainedPacket (source : Source) (scratch : Scratch) : Nat → Option shared_seed.Packet
  | 0 => some (.Ordinal source.seed.ordinal)
  | index + 1 => ((scratch.frames.val[index]?).bind (·.value)).map (·.packet)

def decodedField (source : Source) (scratch : Scratch) (field : Nat) :
    Option ((family : Family) × Packet family) :=
  (retainedPacket source scratch field).bind Maps.packet

/-- A finite committed packet prefix; arbitrary cells after `completed` are ignored. -/
structure Prefix {ctx : Context} (source : Source) (scratch : Scratch) (completed : Usize)
    (snapshot : LawfulPackets ctx) : Prop where
  seed_valid : (Maps.seed source.seed).Valid
  root : snapshot.root = (Maps.tri source.seed.root).interpret
  length : ctx.length = completed.val + 1
  lookup : ∀ (family : Family) (field : Nat) (origin : Expr)
    (located : ctx[field]? = some ⟨family, origin⟩),
      decodedField source scratch field = some ⟨family, snapshot.lookup family field origin located⟩

theorem Prefix.same_frames {ctx : Context} {source : Source} {scratch : Scratch}
    {completed : Usize} {snapshot : LawfulPackets ctx}
    (represented : Prefix source scratch completed snapshot) (after : Scratch)
    (unchanged : after.frames = scratch.frames) : Prefix source after completed snapshot := by
  refine ⟨represented.seed_valid, represented.root, represented.length, ?_⟩
  intro family field origin located
  cases field with
  | zero => simpa [decodedField, retainedPacket] using represented.lookup family 0 origin located
  | succ field =>
      simpa [decodedField, retainedPacket, unchanged] using represented.lookup family (field + 1) origin located

theorem Prefix.initial (source : Source) (scratch : Scratch)
    (valid : (Maps.seed source.seed).Valid) :
    Prefix source scratch 0#usize ((Maps.seed source.seed).snapshot valid) := by
  refine ⟨valid, rfl, rfl, ?_⟩
  intro family field origin located
  cases field with
  | zero =>
      change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨family, origin⟩ at located
      have same := Option.some.inj located
      have familySame : family = .ordinal := (congrArg FieldDecl.family same).symm
      have originSame : origin = .root := (congrArg FieldDecl.origin same).symm
      subst family
      subst origin
      exact packet_ordinal_valid source.seed.ordinal (by
        change (Maps.seed source.seed).ordinal.Valid
        unfold SharedSource.Ordinal.Valid
        rw [valid.1]
        exact valid.2)
  | succ field => simp [SharedSource.initialContext] at located

private theorem lookup_bound {ctx : Context} {field : Nat} {declaration : FieldDecl}
    (located : ctx[field]? = some declaration) : field < ctx.length := by
  induction ctx generalizing field with
  | nil => simp at located
  | cons first rest ih =>
      cases field with
      | zero => simp
      | succ field => exact Nat.succ_lt_succ (ih (by simpa using located))

theorem Prefix.read_ordinal {ctx : Context} {source : Source} {scratch : Scratch}
    {completed : Usize} {snapshot : LawfulPackets ctx}
    (represented : Prefix source scratch completed snapshot) (field : Usize)
    (located : ctx[field.val]? = some ⟨.ordinal, .root⟩) (meter after : Meter)
    (charged : dependent_occurrence_shared.tick meter .Field = ok (.Ok (), after)) :
    ∃ ordinal, dependent_occurrence_shared.read_ordinal source scratch completed field meter =
        ok (.Ok ordinal, after) ∧
      ∃ valid : (Maps.ordinal ordinal).Valid,
        (Maps.ordinal ordinal).packet valid = snapshot.lookup .ordinal field.val .root located := by
  have decoded := represented.lookup .ordinal field.val .root located
  have fieldBound : field.val ≤ completed.val := by
    have bound := lookup_bound located
    rw [represented.length] at bound
    omega
  by_cases zero : field = 0#usize
  · have value : field.val = 0 := by simpa using congrArg UScalar.val zero
    simp only [decodedField, value, retainedPacket, Option.bind_some] at decoded
    obtain ⟨ordinal, same, valid, packet⟩ := packet_ordinal_inversion _ _ decoded
    cases same
    refine ⟨source.seed.ordinal, ?_, valid, ?_⟩
    · simp [dependent_occurrence_shared.read_ordinal, charged, zero,
        core.result.Result.Insts.CoreOpsTry.branch]
    · simpa only [value] using packet.symm
  · obtain ⟨index, sub, indexValue⟩ := spec_imp_exists
      (Usize.sub_spec (x := field) (y := 1#usize) (by scalar_tac))
    have successor : field.val = index.val + 1 := by
      have value : index.val = field.val - 1 := by simpa using indexValue.1
      have positive : 0 < field.val := by scalar_tac
      omega
    simp only [decodedField, successor, retainedPacket] at decoded
    cases frameLookup : scratch.frames.val[index.val]? with
    | none => simp [frameLookup] at decoded
    | some slot =>
        cases frameValue : slot.value with
        | none => simp [frameLookup, frameValue] at decoded
        | some frame =>
            simp only [frameLookup, frameValue, Option.bind_some, Option.map_some] at decoded
            obtain ⟨ordinal, packetKind, valid, packet⟩ := packet_ordinal_inversion _ _ decoded
            refine ⟨ordinal, ?_, valid, ?_⟩
            · have frameRead : dependent_occurrence_shared.frame_at scratch index = ok (.Ok frame) := by
                simp [frame_at_exact, frameLookup, frameValue]
              have notFuture : ¬ field > completed := by simpa using Nat.not_lt.mpr fieldBound
              simp [dependent_occurrence_shared.read_ordinal, charged, zero,
                notFuture, sub, frameRead, packetKind,
                core.result.Result.Insts.CoreOpsTry.branch]
            · simpa only [successor] using packet.symm

theorem read_ordinal_resource (source : Source) (scratch : Scratch) (completed field : Usize)
    (meter : Meter) (empty : meter.remaining = 0#usize) :
    dependent_occurrence_shared.read_ordinal source scratch completed field meter =
      ok (.Err .Resource, meter) := by
  simp [dependent_occurrence_shared.read_ordinal, Cost.tick_resource meter .Field empty,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem evaluate_resource (source : Source) (scratch : Scratch) (completed : Usize) (term : Term)
    (meter : Meter) (empty : meter.remaining = 0#usize) :
    dependent_occurrence_shared.evaluate source scratch completed term meter =
      ok (.Err .Resource, meter) := by
  simp [dependent_occurrence_shared.evaluate, Cost.tick_resource meter .Packet empty,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem Prefix.read_ordinal_total {ctx : Context} {source : Source} {scratch : Scratch}
    {completed : Usize} {snapshot : LawfulPackets ctx}
    (represented : Prefix source scratch completed snapshot) (field : Usize)
    (located : ctx[field.val]? = some ⟨.ordinal, .root⟩) (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.read_ordinal source scratch completed field meter =
        ok (result, after) ∧ Cost.Valid after ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Err .Resource ∨ ∃ ordinal, result = .Ok ordinal ∧
        ∃ bounded : (Maps.ordinal ordinal).Valid,
          (Maps.ordinal ordinal).packet bounded = snapshot.lookup .ordinal field.val .root located) := by
  by_cases empty : meter.remaining = 0#usize
  · exact ⟨.Err .Resource, meter, read_ordinal_resource source scratch completed field meter empty,
      valid, rfl, Or.inl rfl⟩
  · obtain ⟨after, charged, afterValid, spent, remaining⟩ :=
      Cost.tick_success meter .Field valid (by scalar_tac)
    obtain ⟨ordinal, returned, bounded, packet⟩ := represented.read_ordinal field located meter after charged
    exact ⟨.Ok ordinal, after, returned, afterValid, by omega,
      Or.inr ⟨ordinal, rfl, bounded, packet⟩⟩

theorem Prefix.store {ctx : Context} {source : Source} {scratch : Scratch}
    {completed : Usize} {snapshot : LawfulPackets ctx}
    (represented : Prefix source scratch completed snapshot)
    {family : Family} {origin : Expr} (annotation : Has ctx origin (.read family.domain))
    (packet : Packet family)
    (agrees : packet.1 = cast (domain_interpret family) (snapshot.eval annotation))
    (frame : Frame) (decoded : Maps.packet frame.packet = some ⟨family, packet⟩)
    (capacity : completed.val < scratch.frames.val.length) (next : Usize)
    (increment : next.val = completed.val + 1) :
    ∃ after, dependent_occurrence_shared.store_frame scratch completed frame = ok (.Ok (), after) ∧
      Prefix source after next (snapshot.snoc annotation packet agrees) := by
  let prior := scratch.frames.val[completed.val]
  have located : scratch.frames.val[completed.val]? = some prior := by simp [prior, capacity]
  let after := { scratch with frames := scratch.frames.set completed ⟨some frame⟩ }
  refine ⟨after, store_frame_exact scratch completed frame prior located,
    represented.seed_valid, represented.root, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    rw [represented.length, increment]
  · intro lookupFamily field lookupOrigin found
    have fieldBound := lookup_bound found
    simp only [List.length_append, List.length_singleton] at fieldBound
    by_cases old : field < ctx.length
    · have priorLookup : ctx[field]? = some ⟨lookupFamily, lookupOrigin⟩ :=
        (List.getElem?_append_left old).symm.trans found
      have samePacket := snapshot.lookup_snoc_old annotation packet agrees priorLookup
      rw [samePacket]
      have unchanged : decodedField source after field = decodedField source scratch field := by
        cases field with
        | zero => rfl
        | succ index =>
            simp only [decodedField, retainedPacket, after, alloc.vec.Vec.set]
            simp [show completed.val ≠ index by rw [represented.length] at old; omega]
      rw [unchanged]
      exact represented.lookup lookupFamily field lookupOrigin priorLookup
    · have fresh : field = ctx.length := by omega
      subst field
      have declaration : (⟨family, origin⟩ : FieldDecl) = ⟨lookupFamily, lookupOrigin⟩ := by
        simpa [List.getElem?_append_right (Nat.le_refl ctx.length)] using found
      have familySame := congrArg FieldDecl.family declaration
      have originSame := congrArg FieldDecl.origin declaration
      dsimp only at familySame originSame
      subst lookupFamily
      subst lookupOrigin
      rw [snapshot.lookup_snoc_fresh annotation packet agrees found, represented.length]
      simp [decodedField, retainedPacket, after, alloc.vec.Vec.set, capacity, decoded]

theorem Prefix.evaluate {ctx : Context} {source : Source} {scratch : Scratch}
    {completed : Usize} {snapshot : LawfulPackets ctx}
    (represented : Prefix source scratch completed snapshot) (term : Term)
    (declaration : SharedSource.Decl) (typed : (Maps.term term).Valid ctx declaration)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.evaluate source scratch completed term meter =
        ok (result, after) ∧ Cost.Valid after ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      (result = .Err .Resource ∨ ∃ raw, result = .Ok raw ∧
        Maps.packet raw = some ⟨declaration.family,
          evalOperation ((Maps.term term).formed typed) snapshot.env ()⟩) := by
  by_cases empty : meter.remaining = 0#usize
  · exact ⟨.Err .Resource, meter, evaluate_resource source scratch completed term meter empty,
      valid, rfl, Or.inl rfl⟩
  · obtain ⟨after, charged, afterValid, spent, remaining⟩ :=
      Cost.tick_success meter .Packet valid (by scalar_tac)
    have conservation : after.work.spent.val + after.remaining.val =
        meter.work.spent.val + meter.remaining.val := by omega
    cases term with
    | OrdinalZero =>
        change declaration = .ordinalRoot at typed
        subst declaration
        let ordinal : shared_seed.Ordinal := ⟨source.seed.root, 0#usize⟩
        have bounded : (Maps.ordinal ordinal).Valid := by
          cases chosen : source.seed.root <;>
            simp [ordinal, SharedSource.Ordinal.Valid, Maps.ordinal, Maps.tri, chosen, Tri.width]
        refine ⟨.Ok (.Ordinal ordinal), after, ?_, afterValid, conservation,
          Or.inr ⟨.Ordinal ordinal, rfl, ?_⟩⟩
        · simp [dependent_occurrence_shared.evaluate, charged, ordinal,
            core.result.Result.Insts.CoreOpsTry.branch]
        · rw [packet_ordinal_valid ordinal bounded]
          apply congrArg (fun packet : Packet .ordinal =>
            (some ⟨.ordinal, packet⟩ : Option ((family : Family) × Packet family)))
          apply ordinal_packet_eq ordinal bounded
          · exact represented.root.symm
          · rfl
    | OrdinalLast =>
        change declaration = .ordinalRoot at typed
        subst declaration
        obtain ⟨width, measured⟩ : ∃ width,
            dependent_occurrence_shared.shared_seed.width source.seed.root = ok width := by
          cases source.seed.root <;> exact ⟨_, rfl⟩
        have widthInfo := width_value _ _ measured
        obtain ⟨last, sub, lastValue⟩ := spec_imp_exists
          (Usize.sub_spec (x := width) (y := 1#usize) (by scalar_tac))
        have value : last.val = width.val - 1 := by simpa using lastValue.1
        let ordinal : shared_seed.Ordinal := ⟨source.seed.root, last⟩
        have bounded : (Maps.ordinal ordinal).Valid := by
          change last.val < (Maps.tri source.seed.root).width
          rw [← widthInfo.1]
          omega
        refine ⟨.Ok (.Ordinal ordinal), after, ?_, afterValid, conservation,
          Or.inr ⟨.Ordinal ordinal, rfl, ?_⟩⟩
        · simp [dependent_occurrence_shared.evaluate, charged, measured, sub, ordinal,
            core.result.Result.Insts.CoreOpsTry.branch]
        · rw [packet_ordinal_valid ordinal bounded]
          apply congrArg (fun packet : Packet .ordinal =>
            (some ⟨.ordinal, packet⟩ : Option ((family : Family) × Packet family)))
          apply ordinal_packet_eq ordinal bounded
          · exact represented.root.symm
          · change last.val = snapshot.root.val + 1
            rw [represented.root]
            have widthRoot : (Maps.tri source.seed.root).width =
                (Maps.tri source.seed.root).interpret.val + 2 := by
              cases source.seed.root <;> rfl
            omega
    | OrdinalField field =>
        change declaration = .ordinalRoot ∧ ctx[field.val]? = some ⟨.ordinal, .root⟩ at typed
        rcases typed with ⟨rfl, located⟩
        obtain ⟨result, final, read, finalValid, cost, refined⟩ :=
          represented.read_ordinal_total field located after afterValid
        rcases refined with resource | ⟨ordinal, rfl, bounded, packet⟩
        · refine ⟨.Err .Resource, final, ?_, finalValid, cost.trans conservation, Or.inl rfl⟩
          simp [dependent_occurrence_shared.evaluate, charged, read, resource,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · refine ⟨.Ok (.Ordinal ordinal), final, ?_, finalValid, cost.trans conservation,
            Or.inr ⟨.Ordinal ordinal, rfl, ?_⟩⟩
          · simp [dependent_occurrence_shared.evaluate, charged, read,
              core.result.Result.Insts.CoreOpsTry.branch]
          · change Maps.packet (.Ordinal ordinal) =
              some ⟨.ordinal, snapshot.lookup .ordinal field.val .root located⟩
            rw [packet_ordinal_valid ordinal bounded, packet]
    | BitsFill field bit =>
        change declaration = .bitsAt field.val ∧ ctx[field.val]? = some ⟨.ordinal, .root⟩ at typed
        rcases typed with ⟨rfl, located⟩
        obtain ⟨result, final, read, finalValid, cost, refined⟩ :=
          represented.read_ordinal_total field located after afterValid
        rcases refined with resource | ⟨ordinal, rfl, bounded, packet⟩
        · refine ⟨.Err .Resource, final, ?_, finalValid, cost.trans conservation, Or.inl rfl⟩
          simp [dependent_occurrence_shared.evaluate, charged, read, resource,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · obtain ⟨raw, built, decoded⟩ := bits_valid ordinal bounded bit bit
          refine ⟨.Ok raw, final, ?_, finalValid, cost.trans conservation,
            Or.inr ⟨raw, rfl, ?_⟩⟩
          · simp [dependent_occurrence_shared.evaluate, charged, read, built,
              core.result.Result.Insts.CoreOpsTry.branch]
          · change Maps.packet raw =
              some ⟨.bits, ⟨snapshot.lookup .ordinal field.val .root located, fun _ => bit⟩⟩
            calc
              Maps.packet raw = some ⟨.bits, ⟨(Maps.ordinal ordinal).packet bounded,
                  fun _ => bit⟩⟩ := by simpa only [ite_self] using decoded
              _ = _ := congrArg (fun parent : Packet .ordinal =>
                (some ⟨.bits, ⟨parent, fun _ => bit⟩⟩ :
                  Option ((family : Family) × Packet family))) packet
    | BitsPattern field head rest =>
        change declaration = .bitsAt field.val ∧ ctx[field.val]? = some ⟨.ordinal, .root⟩ at typed
        rcases typed with ⟨rfl, located⟩
        obtain ⟨result, final, read, finalValid, cost, refined⟩ :=
          represented.read_ordinal_total field located after afterValid
        rcases refined with resource | ⟨ordinal, rfl, bounded, packet⟩
        · refine ⟨.Err .Resource, final, ?_, finalValid, cost.trans conservation, Or.inl rfl⟩
          simp [dependent_occurrence_shared.evaluate, charged, read, resource,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · obtain ⟨raw, built, decoded⟩ := bits_valid ordinal bounded head rest
          refine ⟨.Ok raw, final, ?_, finalValid, cost.trans conservation,
            Or.inr ⟨raw, rfl, ?_⟩⟩
          · simp [dependent_occurrence_shared.evaluate, charged, read, built,
              core.result.Result.Insts.CoreOpsTry.branch]
          · change Maps.packet raw = some ⟨.bits,
              ⟨snapshot.lookup .ordinal field.val .root located,
                fun index => if index.val = 0 then head else rest⟩⟩
            exact decoded.trans (congrArg (fun parent : Packet .ordinal =>
              (some ⟨.bits, ⟨parent, fun index => if index.val = 0 then head else rest⟩⟩ :
                Option ((family : Family) × Packet family))) packet)

/-- Every raw ordinal-field read returns normally and charges at most one Field
operation, including invalid-field and resource refusals. -/
theorem read_ordinal_accounted (source : Source) (scratch : Scratch) (completed field : Usize)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.read_ordinal source scratch completed field meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      after.work.spent.val ≤ meter.work.spent.val + 1 := by
  by_cases empty : meter.remaining = 0#usize
  · exact ⟨.Err .Resource, meter, by simp [dependent_occurrence_shared.read_ordinal,
      Cost.tick_resource meter .Field empty, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual],
      valid, Nat.le_refl _, rfl, by omega⟩
  · obtain ⟨charged, ticked, chargedValid, spent, remaining⟩ := Cost.tick_success meter .Field valid (by scalar_tac)
    have finish (result : core.result.Result shared_seed.Ordinal OccSharedError)
        (returned : dependent_occurrence_shared.read_ordinal source scratch completed field meter = ok (result, charged)) :
        ∃ result after, dependent_occurrence_shared.read_ordinal source scratch completed field meter = ok (result, after) ∧
          Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
          after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
          after.work.spent.val ≤ meter.work.spent.val + 1 :=
      ⟨result, charged, returned, chargedValid, by omega, by omega, by omega⟩
    by_cases zero : field = 0#usize
    · apply finish (.Ok source.seed.ordinal)
      simp [dependent_occurrence_shared.read_ordinal, ticked, zero, core.result.Result.Insts.CoreOpsTry.branch]
    · by_cases outside : field > completed
      · apply finish (.Err .Invariant)
        simp [dependent_occurrence_shared.read_ordinal, ticked, zero, outside, core.result.Result.Insts.CoreOpsTry.branch]
      · obtain ⟨index, subtracted, _⟩ := spec_imp_exists (Usize.sub_spec (x := field) (y := 1#usize) (by scalar_tac))
        cases located : (scratch.frames.val[index.val]?).bind (·.value) with
        | none =>
            apply finish (.Err .Invariant)
            simp [dependent_occurrence_shared.read_ordinal, ticked, zero, outside, subtracted, frame_at_exact, located,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | some frame =>
            cases packet : frame.packet with
            | Ordinal ordinal =>
                apply finish (.Ok ordinal)
                simp [dependent_occurrence_shared.read_ordinal, ticked, zero, outside, subtracted, frame_at_exact, located, packet,
                  core.result.Result.Insts.CoreOpsTry.branch]
            | Bits _ _ =>
                apply finish (.Err .Invariant)
                simp [dependent_occurrence_shared.read_ordinal, ticked, zero, outside, subtracted, frame_at_exact, located, packet,
                  core.result.Result.Insts.CoreOpsTry.branch]

/-- The evaluator performs one Packet operation and at most one Field read.
This bound concerns the explicit generated source charges on every outcome. -/
theorem evaluate_accounted (source : Source) (scratch : Scratch) (completed : Usize) (term : Term)
    (meter : Meter) (valid : Cost.Valid meter) :
    ∃ result after, dependent_occurrence_shared.evaluate source scratch completed term meter = ok (result, after) ∧
      Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
      after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
      after.work.spent.val ≤ meter.work.spent.val + 2 := by
  by_cases empty : meter.remaining = 0#usize
  · exact ⟨.Err .Resource, meter, by simp [dependent_occurrence_shared.evaluate,
      Cost.tick_resource meter .Packet empty, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual],
      valid, Nat.le_refl _, rfl, by omega⟩
  · obtain ⟨charged, ticked, chargedValid, spent, remaining⟩ := Cost.tick_success meter .Packet valid (by scalar_tac)
    have finish (result : core.result.Result shared_seed.Packet OccSharedError) (after : Meter)
        (returned : dependent_occurrence_shared.evaluate source scratch completed term meter = ok (result, after))
        (afterValid : Cost.Valid after) (bounded : after.remaining.val ≤ charged.remaining.val)
        (conserved : after.work.spent.val + after.remaining.val = charged.work.spent.val + charged.remaining.val)
        (work : after.work.spent.val ≤ charged.work.spent.val + 1) :
        ∃ result after, dependent_occurrence_shared.evaluate source scratch completed term meter = ok (result, after) ∧
          Cost.Valid after ∧ after.remaining.val ≤ meter.remaining.val ∧
          after.work.spent.val + after.remaining.val = meter.work.spent.val + meter.remaining.val ∧
          after.work.spent.val ≤ meter.work.spent.val + 2 :=
      ⟨result, after, returned, afterValid, by omega, by omega, by omega⟩
    cases term with
    | OrdinalZero =>
        apply finish (.Ok (.Ordinal ⟨source.seed.root, 0#usize⟩)) charged _ chargedValid (Nat.le_refl _) rfl (by omega)
        simp [dependent_occurrence_shared.evaluate, ticked, core.result.Result.Insts.CoreOpsTry.branch]
    | OrdinalLast =>
        obtain ⟨width, measured⟩ : ∃ width, dependent_occurrence_shared.shared_seed.width source.seed.root = ok width := by
          cases source.seed.root <;> exact ⟨_, rfl⟩
        have widthBound := (width_value source.seed.root width measured).2.1
        obtain ⟨last, subtracted, _⟩ := spec_imp_exists (Usize.sub_spec (x := width) (y := 1#usize) (by scalar_tac))
        apply finish (.Ok (.Ordinal ⟨source.seed.root, last⟩)) charged _ chargedValid (Nat.le_refl _) rfl (by omega)
        simp [dependent_occurrence_shared.evaluate, ticked, measured, subtracted, core.result.Result.Insts.CoreOpsTry.branch]
    | OrdinalField field =>
        obtain ⟨result, after, read, afterValid, bounded, conserved, work⟩ := read_ordinal_accounted source scratch completed field charged chargedValid
        cases result with
        | Err error =>
            apply finish (.Err error) after _ afterValid bounded conserved work
            simp [dependent_occurrence_shared.evaluate, ticked, read, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok ordinal =>
            apply finish (.Ok (.Ordinal ordinal)) after _ afterValid bounded conserved work
            simp [dependent_occurrence_shared.evaluate, ticked, read, core.result.Result.Insts.CoreOpsTry.branch]
    | BitsFill field bit =>
        obtain ⟨result, after, read, afterValid, bounded, conserved, work⟩ := read_ordinal_accounted source scratch completed field charged chargedValid
        cases result with
        | Err error =>
            apply finish (.Err error) after _ afterValid bounded conserved work
            simp [dependent_occurrence_shared.evaluate, ticked, read, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok ordinal =>
            obtain ⟨bits, built⟩ := bits_total ordinal bit bit
            cases bits with
            | none =>
                apply finish (.Err .Invariant) after _ afterValid bounded conserved work
                simp [dependent_occurrence_shared.evaluate, ticked, read, built, core.result.Result.Insts.CoreOpsTry.branch]
            | some packet =>
                apply finish (.Ok packet) after _ afterValid bounded conserved work
                simp [dependent_occurrence_shared.evaluate, ticked, read, built, core.result.Result.Insts.CoreOpsTry.branch]
    | BitsPattern field head rest =>
        obtain ⟨result, after, read, afterValid, bounded, conserved, work⟩ := read_ordinal_accounted source scratch completed field charged chargedValid
        cases result with
        | Err error =>
            apply finish (.Err error) after _ afterValid bounded conserved work
            simp [dependent_occurrence_shared.evaluate, ticked, read, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok ordinal =>
            obtain ⟨bits, built⟩ := bits_total ordinal head rest
            cases bits with
            | none =>
                apply finish (.Err .Invariant) after _ afterValid bounded conserved work
                simp [dependent_occurrence_shared.evaluate, ticked, read, built, core.result.Result.Insts.CoreOpsTry.branch]
            | some packet =>
                apply finish (.Ok packet) after _ afterValid bounded conserved work
                simp [dependent_occurrence_shared.evaluate, ticked, read, built, core.result.Result.Insts.CoreOpsTry.branch]

end Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.width_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.width_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.width_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.width_value

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.seed_valid_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.seed_valid_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.site_tag_equal_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.site_tag_equal_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.ordinalPacket_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.ordinalPacket_valid

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.packet_ordinal_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.packet_ordinal_valid

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.bits_invalid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.bits_invalid

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.bits_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.bits_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.bits_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.bits_valid

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.packet_ordinal_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.packet_ordinal_inversion

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.ordinal_packet_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.ordinal_packet_eq

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.frame_at_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.frame_at_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.tag_at_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.tag_at_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.store_frame_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.store_frame_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.store_tag_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.store_tag_exact

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.store_frame_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.store_frame_capacity

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.store_tag_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.store_tag_capacity

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.store_frame_overwrites_stale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.store_frame_overwrites_stale

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.store_tag_overwrites_stale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.store_tag_overwrites_stale

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.read_input_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.read_input_word

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.read_input_address' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.read_input_address

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.read_input_resource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.read_input_resource

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.retainedPacket' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.retainedPacket

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.decodedField' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.decodedField

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix.initial

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix.read_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix.read_ordinal

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.read_ordinal_resource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.read_ordinal_resource

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.evaluate_resource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.evaluate_resource

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix.read_ordinal_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix.read_ordinal_total

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix.store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix.store

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix.evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix.evaluate

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix.same_frames' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.Prefix.same_frames

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.read_ordinal_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.read_ordinal_accounted

/-- info: 'Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.evaluate_accounted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.OccurrenceShared.Evaluation.evaluate_accounted

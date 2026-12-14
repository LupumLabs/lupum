import Desc.Ownership
import Desc.SubstitutionEvaluation

open Aeneas Aeneas.Std Result
open affectio

namespace Desc

/-- A fault supplies no active claim; the untouched frame is still interpreted. -/
def RunOwns (store : desc.Store) (origin : desc.Handle) (outcome : desc.Outcome) (renewed : Option desc.Handle)
    (frame : List Claim) : Prop :=
  match outcome.resource, renewed with
  | some state, some handle =>
      Owns store ({ handle, state } :: frame) ∧ resourceId handle = resourceId origin
  | none, none => Owns store frame
  | _, _ => False

theorem Owns.allocate {store : desc.Store} {frame : List Claim} (h : Owns store frame)
    (allowance : Std.U64) (hroom : store.resources.val.length < Usize.max) :
    ∃ handle store', desc.Store.allocate store allowance = ok (handle, store') ∧
      Owns store' ({ handle, state := freshState (alloc.vec.Vec.len store.resources) allowance } :: frame) ∧
      footprint ({ handle, state := freshState (alloc.vec.Vec.len store.resources) allowance } :: frame) =
        insert (resourceId handle) (footprint frame) ∧ resourceId handle ∉ footprint frame := by
  obtain ⟨handle, store', ha, hs, hi⟩ := h.invariant.allocate allowance hroom
  have hf : Owns store' frame := h.transport hi (by
    intro claim hc
    obtain ⟨current, _, _⟩ := view_ok h.invariant.shape (h.views claim hc)
    exact hs.view_existing h.invariant.shape claim.handle (current.slot_lt h.invariant.shape))
  have hn : resourceId handle ∉ footprint frame := by
    simp only [footprint, List.mem_toFinset, List.mem_map]
    rintro ⟨claim, hc, hid⟩
    obtain ⟨current, _, _⟩ := view_ok h.invariant.shape (h.views claim hc)
    exact hs.fresh h.invariant.shape current (congrArg Prod.snd hid).symm
  exact ⟨handle, store', ha, Owns.cons_iff.mpr ⟨hf, hs.view h.invariant.shape, hn⟩,
    by simp [footprint], hn⟩

theorem Owns.advance {store : desc.Store} {claim : Claim} {frame : List Claim}
    (h : Owns store (claim :: frame)) :
    ∃ result store', desc.Store.advance store claim.handle = ok (result, store') ∧
      match result with
      | .Err _ => store' = store
      | .Ok renewed => Owns store' ({ handle := renewed, state := claim.state } :: frame) ∧
          resourceId renewed = resourceId claim.handle ∧
          desc.Store.view store' claim.handle = ok (.Err .Stale) := by
  obtain ⟨hc, _, _⟩ := view_ok h.invariant.shape h.head
  by_cases hlt : claim.handle.lease.val < U64.max
  · obtain ⟨next, hn, ha⟩ := advance_ok h.head hc.key hlt
    exact ⟨_, _, ha, h.replace_lease next, by simp [resourceId, hc.identity],
      stale_of_set hc.identity rfl hc.key hn⟩
  · have hmax : claim.handle.lease.val = U64.max := by
      have : claim.handle.lease.val ≤ U64.max := by scalar_tac
      omega
    exact ⟨.Err .Exhausted, store, advance_exhausted h.head hmax, rfl⟩

theorem Owns.run {store : desc.Store} {claim : Claim} {frame : List Claim}
    (h : Owns store (claim :: frame)) (program : desc.Program) (env : Slice Bool)
    (hs : Scoped program) (hroom : StoreRunRoom store program claim.state) :
    ∃ result store', desc.Store.run store program claim.handle env = ok (result, store') ∧
      match result with
      | .Err _ => store' = store
      | .Ok (outcome, renewed) => RunOwns store' claim.handle outcome renewed frame ∧ OutcomeShape outcome ∧
          store'.trace.val = store.trace.val ++ outcome.trace.val ∧
          desc.Store.view store' claim.handle = ok (.Err .Stale) ∧
          RunProvenance program env claim.state outcome := by
  by_cases hlen : env.val.length = program.arity.val
  · by_cases hlt : claim.handle.lease.val < U64.max
    · obtain ⟨hc, hstate, hlive⟩ := view_ok h.invariant.shape h.head
      rw [hstate] at hlive hroom
      obtain ⟨outcome, stored, next, trace, _, hshape, hout, hframe, hn, ht, hr, hprovenance, _⟩ :=
        run_live_spec h.invariant.shape hc hlive hlen hlt hs hroom
      refine ⟨_, _, hr, ?_, hshape, ht, stale_of_set hc.identity rfl hc.key hn, by simpa [hstate] using hprovenance⟩
      have hk : stored.key = claim.handle.key := hframe.1.trans (h.invariant.slot_key hc)
      cases ho : outcome.resource with
      | none =>
        simpa [RunOwns, ho] using h.frame_commit stored next trace hk
      | some state =>
        have heq : stored = state := by simpa [StoredOutcome, ho] using hout
        subst stored
        simp only [RunOwns, ho, Option.map_some]
        exact ⟨h.replace_commit state next trace hk (hframe.2.trans hlive),
          by simp [resourceId, hc.identity]⟩
    · have hmax : claim.handle.lease.val = U64.max := by
        have : claim.handle.lease.val ≤ U64.max := by scalar_tac
        omega
      exact ⟨.Err .Exhausted, store, run_exhausted h.head hlen hmax, rfl⟩
  · exact ⟨_, store, run_env h.head hlen, rfl⟩

theorem Owns.close {store : desc.Store} {claim : Claim} {frame : List Claim}
    (h : Owns store (claim :: frame)) (hroom : store.trace.val.length < Usize.max) :
    ∃ result store', desc.Store.close store claim.handle = ok (result, store') ∧
      match result with
      | .Err _ => store' = store
      | .Ok _ => Owns store' frame ∧
          store'.trace.val = store.trace.val ++
            [.Close claim.handle.key (alloc.vec.Vec.len claim.state.prefix)] ∧
          desc.Store.view store' claim.handle = ok (.Err .Stale) ∧
          ∀ handle, handle.key = claim.handle.key → Current store' handle →
            desc.Store.view store' handle = ok (.Err .Closed) := by
  obtain ⟨hc, hstate, hlive⟩ := view_ok h.invariant.shape h.head
  by_cases hlt : claim.handle.lease.val < U64.max
  · rw [hstate] at hlive
    obtain ⟨next, hn, trace, ht, hc'⟩ := close_ok h.invariant.shape hc hlive hlt hroom
    refine ⟨_, _, hc', h.frame_commit _ next trace (h.invariant.slot_key hc), ?_,
      stale_of_set hc.identity rfl hc.key hn, ?_⟩
    · simpa [hstate, h.invariant.slot_key hc] using ht
    · obtain ⟨closed, heq, _, hclosed⟩ := close_stale h.invariant.shape hc hlive hlt hroom
      rw [hc'] at heq
      cases heq
      exact hclosed
  · have hmax : claim.handle.lease.val = U64.max := by
      have : claim.handle.lease.val ≤ U64.max := by scalar_tac
      omega
    refine ⟨.Err .Exhausted, store, ?_, rfl⟩
    simp [desc.Store.close, advance_exhausted h.head hmax,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]

theorem Owns.suspend {store : desc.Store} {claim : Claim} {frame : List Claim}
    (h : Owns store (claim :: frame)) (program : desc.Program) (env : alloc.vec.Vec Bool) :
    ∃ result store', desc.Once.suspend store program claim.handle env = ok (result, store') ∧
      match result with
      | .Err _ => store' = store
      | .Ok once => once.program = program ∧ once.env = env ∧
          Owns store' ({ handle := once.handle, state := claim.state } :: frame) ∧
          resourceId once.handle = resourceId claim.handle ∧
          desc.Store.view store' claim.handle = ok (.Err .Stale) := by
  by_cases hlen : env.val.length = program.arity.val
  · have heq : alloc.vec.Vec.len env = program.arity := UScalar.eq_of_val_eq (by simp [hlen])
    obtain ⟨result, store', ha, hp⟩ := h.advance
    cases result with
    | Ok renewed =>
      exact ⟨.Ok { program, handle := renewed, env }, store', by
        simp [desc.Once.suspend, heq, ha, core.result.Result.Insts.CoreOpsTry.branch], rfl, rfl, hp⟩
    | Err refusal =>
      exact ⟨.Err refusal, store', by
        simp [desc.Once.suspend, heq, ha, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from], hp⟩
  · exact ⟨_, store, suspend_env hlen, rfl⟩

theorem Owns.force {store : desc.Store} {once : desc.Once} {state : desc.State} {frame : List Claim}
    (h : Owns store ({ handle := once.handle, state } :: frame)) (hs : Scoped once.program)
    (hroom : StoreRunRoom store once.program state) :
    ∃ result store', desc.Once.force once store = ok (result, store') ∧
      match result with
      | .Err (_, saved) => saved = once ∧ store' = store
      | .Ok (outcome, renewed) => RunOwns store' once.handle outcome renewed frame ∧ OutcomeShape outcome ∧
          store'.trace.val = store.trace.val ++ outcome.trace.val ∧
          desc.Once.force once store' = ok (.Err (.Stale, once), store') ∧
          desc.Once.discard once store' = ok (.Err (.Stale, once), store') ∧
          RunProvenance once.program (alloc.vec.Vec.deref once.env) state outcome := by
  obtain ⟨result, store', hr, hp⟩ := h.run once.program (alloc.vec.Vec.deref once.env) hs hroom
  cases result with
  | Err refusal =>
    exact ⟨.Err (refusal, once), store', by simp [desc.Once.force, hr], rfl, hp⟩
  | Ok pair =>
    rcases pair with ⟨outcome, renewed⟩
    exact ⟨.Ok (outcome, renewed), store', by simp [desc.Once.force, hr],
      hp.1, hp.2.1, hp.2.2.1, force_refused hp.2.2.2.1, discard_refused hp.2.2.2.1, hp.2.2.2.2⟩

theorem Owns.discard {store : desc.Store} {once : desc.Once} {state : desc.State} {frame : List Claim}
    (h : Owns store ({ handle := once.handle, state } :: frame))
    (hroom : store.trace.val.length < Usize.max) :
    ∃ result store', desc.Once.discard once store = ok (result, store') ∧
      match result with
      | .Err (_, saved) => saved = once ∧ store' = store
      | .Ok _ => Owns store' frame ∧
          store'.trace.val = store.trace.val ++
            [.Close once.handle.key (alloc.vec.Vec.len state.prefix)] ∧
          desc.Once.force once store' = ok (.Err (.Stale, once), store') ∧
          ∀ handle, handle.key = once.handle.key → Current store' handle →
            desc.Store.view store' handle = ok (.Err .Closed) := by
  obtain ⟨result, store', hc, hp⟩ := h.close hroom
  cases result with
  | Err refusal =>
    exact ⟨.Err (refusal, once), store', by simp [desc.Once.discard, hc], rfl, hp⟩
  | Ok _ =>
    exact ⟨.Ok (), store', by simp [desc.Once.discard, hc], hp.1, hp.2.1, force_refused hp.2.2.1, hp.2.2.2⟩

/-- Pure coordinate identification leaves the ownership context and complete returned result intact. -/
theorem Owns.reindex_run {store : desc.Store} {claim : Claim} {frame : List Claim}
    (h : Owns store (claim :: frame)) {program : desc.Program} {arity source : Std.Usize}
    {steps : alloc.vec.Vec desc.Step} (ha : desc.Program.new arity steps = ok (.Ok program))
    {sigma : Slice desc.Term} (hs : Substitution source program.arity sigma)
    (env : Slice Bool) (hlen : env.val.length = source.val)
    (hroom : StoreRunRoom store program claim.state) :
    ∃ mapped, desc.Program.reindex program source sigma = ok (.Ok mapped) ∧
      desc.Program.new mapped.arity mapped.steps = ok (.Ok mapped) ∧
      ∃ result store', desc.Store.run store mapped claim.handle env = ok (result, store') ∧
        match result with
        | .Err _ => store' = store
        | .Ok (outcome, renewed) => RunOwns store' claim.handle outcome renewed frame ∧
            OutcomeShape outcome ∧ store'.trace.val = store.trace.val ++ outcome.trace.val ∧
            desc.Store.view store' claim.handle = ok (.Err .Stale) ∧
            RunProvenance mapped env claim.state outcome := by
  obtain ⟨mapped, hr, hm⟩ := reindex_ok hs
  obtain ⟨result, store', heval, hp⟩ := h.run program (hs.environment env hlen) (admitted_scoped ha) hroom
  exact ⟨mapped, hr, reindex_admitted ha hs hm, result, store',
    (store_run_reindex hs (admitted_scoped ha) hm env hlen store claim.handle).trans heval, by
      cases result with
      | Err _ => exact hp
      | Ok pair =>
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
          hp.2.2.2.2.reindex hs (admitted_scoped ha) hm env hlen⟩⟩

end Desc

/-- info: 'Desc.RunOwns' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.RunOwns

/-- info: 'Desc.Owns.allocate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.allocate

/-- info: 'Desc.Owns.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.advance

/-- info: 'Desc.Owns.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.run

/-- info: 'Desc.Owns.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.close

/-- info: 'Desc.Owns.suspend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.suspend

/-- info: 'Desc.Owns.force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.force

/-- info: 'Desc.Owns.discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.discard

/-- info: 'Desc.Owns.reindex_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.reindex_run

import Minerva.Integration.PetriCleanupHandoff
import Minerva.Verification.PetriCleanupCustody

/-!
# Relay payloads at actual generated restoration boundaries

The caller associates an origin with an observation of the local value. Exact
restoration preserves that association, including ordinary refusal. An observer
need not be injective; these laws do not authenticate native authority or assert
that generated Rust performs the relay's communications.
Framed paths are supplied mathematical executions after retention. Component
provenance separates their custody events from unrelated frame communication.
-/

namespace Minerva.Verification.PetriCleanupHandoff

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Minerva.Integration.PetriCleanup Minerva.Integration.PetriCleanupCustody
open Minerva.Process.Scoped.Handoff
open Minerva.Verification.PetriCleanupCustody

variable {R : Type*} {X : Type} [DecidableEq R]
  {source : execution.PetriExecution X} {index : Std.Usize} {row : PetriTransition}
  {candidate : Slice Std.U64} {prepared : execution.PetriFiring X}
  {back : core.result.Result (execution.PetriFiring X) execution.PetriSelectionError →
    execution.PetriExecution X}

theorem preparation_handoff (names : Names) (observe : X → Minerva.Process.Scoped.Origin)
    (associated : observe source.state.«local» = names.owner)
    (layout : Fin source.state.marking.val.length ≃ Place R)
    (selected : PetriNet.transition source.net index = ok (.Ok row))
    (ready : firing.prepare (alloc.vec.Vec.deref source.state.marking) row.pre row.post
      source.state.remaining (alloc.vec.Vec.deref source.state.candidate) =
        ok (.Ok (), candidate))
    (actual : execution.PetriExecution.prepare source index = ok (.Ok prepared, back)) :
    back (.Ok prepared) = PetriPreparation.withScratch source candidate ∧
      Minerva.Process.Scoped.Step (Minerva.Process.Scoped.Handoff.source names).initial retain
        (state names .residual) ∧
      Step (snapshot layout source .invocation) .retain
        (snapshot layout (back (.Ok prepared)) .residual) ∧
      ownerOffer names .residual = .output ⟨1⟩ names.channel
        (observe (back (.Ok prepared)).state.«local») := by
  obtain ⟨restored, custody⟩ := preparation_retains layout selected ready actual
  refine ⟨restored, (retain_iff names _ _).mpr ⟨rfl, rfl⟩, custody, ?_⟩
  rw [restored]
  simpa only [ownerOffer, PetriPreparation.withScratch] using
    congrArg (Minerva.Process.Scoped.Offer.output ⟨1⟩ names.channel) associated.symm

omit [DecidableEq R] in
theorem refusal_handoff_origin {E F : Type} (names : Names)
    (observe : X → Minerva.Process.Scoped.Origin)
    (associated : observe source.state.«local» = names.owner)
    (provider : core.ops.function.FnOnce F ((Slice Std.U64) × X × Std.Usize)
      (core.result.Result X E))
    (update : F) (error : E) (returned : execution.PetriFiring X)
    (selected : PetriNet.transition source.net index = ok (.Ok row))
    (ready : firing.prepare (alloc.vec.Vec.deref source.state.marking) row.pre row.post
      source.state.remaining (alloc.vec.Vec.deref source.state.candidate) =
        ok (.Ok (), candidate))
    (actual : execution.PetriExecution.prepare source index = ok (.Ok prepared, back))
    (refused : provider.call_once update
      (alloc.vec.Vec.deref source.state.marking, source.state.«local», index) = ok (.Err error))
    (applied : execution.PetriFiring.apply provider prepared update = ok (.Err error, returned)) :
    (back (.Ok returned)).state.«local» = source.state.«local» ∧
      ownerOffer names .residual = .output ⟨1⟩ names.channel
        (observe (back (.Ok returned)).state.«local») := by
  rw [refusal_restores provider update error returned selected ready actual refused applied]
  exact ⟨rfl, congrArg (Minerva.Process.Scoped.Offer.output ⟨1⟩ names.channel) associated.symm⟩

private theorem restored_interleaving (names : Names)
    (observe : X → Minerva.Process.Scoped.Origin)
    (associated : observe source.state.«local» = names.owner)
    (layout : Fin source.state.marking.val.length ≃ Place R)
    {restored : execution.PetriExecution X}
    (restoration : restored = PetriPreparation.withScratch source candidate)
    {frame next : Minerva.Process.Scoped.State} {word : List Minerva.Process.Scoped.Action}
    (isolated : Minerva.Process.Scoped.Isolated (state names .residual) frame)
    (path : Minerva.Process.Scoped.system.Path word ((state names .residual).merge frame) next) :
    ∃ projection : Minerva.Integration.PetriCleanupHandoff.Projection names
        (Minerva.Verification.PetriCleanup.read layout (alloc.vec.Vec.deref source.state.marking))
        .residual frame word next,
      Trace (snapshot layout source .residual)
        (projection.events.filterMap Minerva.Integration.PetriCleanupHandoff.decodeRelay)
        (snapshot layout restored (Minerva.Integration.PetriCleanupHandoff.custody projection.after)) ∧
      (next.active.map Minerva.Process.Scoped.Closure.offer).filter
        (fun offer => carrying (observe restored.state.«local») offer = true) =
          {ownerOffer names projection.after} := by
  obtain ⟨projection⟩ := Minerva.Integration.PetriCleanupHandoff.isolated_path_projects names
    (Minerva.Verification.PetriCleanup.read layout (alloc.vec.Vec.deref source.state.marking)) isolated path
  refine ⟨projection, ?_, ?_⟩
  · simpa only [restoration, PetriPreparation.withScratch, snapshot,
      Minerva.Integration.PetriCleanupHandoff.snapshot,
      Minerva.Integration.PetriCleanupHandoff.custody] using projection.trace
  · have observed : observe restored.state.«local» = names.owner := by
      simpa only [restoration, PetriPreparation.withScratch] using associated
    rw [observed]
    conv_lhs => rw [projection.represented]
    exact isolated_unique_owner_offer names projection.after projection.isolated

theorem preparation_interleaving (names : Names) (observe : X → Minerva.Process.Scoped.Origin)
    (associated : observe source.state.«local» = names.owner)
    (layout : Fin source.state.marking.val.length ≃ Place R)
    (selected : PetriNet.transition source.net index = ok (.Ok row))
    (ready : firing.prepare (alloc.vec.Vec.deref source.state.marking) row.pre row.post
      source.state.remaining (alloc.vec.Vec.deref source.state.candidate) =
        ok (.Ok (), candidate))
    (actual : execution.PetriExecution.prepare source index = ok (.Ok prepared, back))
    {frame next : Minerva.Process.Scoped.State} {word : List Minerva.Process.Scoped.Action}
    (isolated : Minerva.Process.Scoped.Isolated (state names .residual) frame)
    (path : Minerva.Process.Scoped.system.Path word ((state names .residual).merge frame) next) :
    ∃ projection : Minerva.Integration.PetriCleanupHandoff.Projection names
        (Minerva.Verification.PetriCleanup.read layout (alloc.vec.Vec.deref source.state.marking))
        .residual frame word next,
      Trace (snapshot layout source .residual)
        (projection.events.filterMap Minerva.Integration.PetriCleanupHandoff.decodeRelay)
        (snapshot layout (back (.Ok prepared))
          (Minerva.Integration.PetriCleanupHandoff.custody projection.after)) ∧
      (next.active.map Minerva.Process.Scoped.Closure.offer).filter
        (fun offer => carrying (observe (back (.Ok prepared)).state.«local») offer = true) =
          {ownerOffer names projection.after} :=
  restored_interleaving names observe associated layout
    (preparation_retains layout selected ready actual).1 isolated path

theorem refusal_interleaving {E F : Type} (names : Names)
    (observe : X → Minerva.Process.Scoped.Origin)
    (associated : observe source.state.«local» = names.owner)
    (layout : Fin source.state.marking.val.length ≃ Place R)
    (provider : core.ops.function.FnOnce F ((Slice Std.U64) × X × Std.Usize)
      (core.result.Result X E))
    (update : F) (error : E) (returned : execution.PetriFiring X)
    (selected : PetriNet.transition source.net index = ok (.Ok row))
    (ready : firing.prepare (alloc.vec.Vec.deref source.state.marking) row.pre row.post
      source.state.remaining (alloc.vec.Vec.deref source.state.candidate) =
        ok (.Ok (), candidate))
    (actual : execution.PetriExecution.prepare source index = ok (.Ok prepared, back))
    (refused : provider.call_once update
      (alloc.vec.Vec.deref source.state.marking, source.state.«local», index) = ok (.Err error))
    (applied : execution.PetriFiring.apply provider prepared update = ok (.Err error, returned))
    {frame next : Minerva.Process.Scoped.State} {word : List Minerva.Process.Scoped.Action}
    (isolated : Minerva.Process.Scoped.Isolated (state names .residual) frame)
    (path : Minerva.Process.Scoped.system.Path word ((state names .residual).merge frame) next) :
    ∃ projection : Minerva.Integration.PetriCleanupHandoff.Projection names
        (Minerva.Verification.PetriCleanup.read layout (alloc.vec.Vec.deref source.state.marking))
        .residual frame word next,
      Trace (snapshot layout source .residual)
        (projection.events.filterMap Minerva.Integration.PetriCleanupHandoff.decodeRelay)
        (snapshot layout (back (.Ok returned))
          (Minerva.Integration.PetriCleanupHandoff.custody projection.after)) ∧
      (next.active.map Minerva.Process.Scoped.Closure.offer).filter
        (fun offer => carrying (observe (back (.Ok returned)).state.«local») offer = true) =
          {ownerOffer names projection.after} :=
  restored_interleaving names observe associated layout
    (refusal_restores provider update error returned selected ready actual refused applied) isolated path

end Minerva.Verification.PetriCleanupHandoff

/-- info: 'Minerva.Verification.PetriCleanupHandoff.preparation_handoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanupHandoff.preparation_handoff

/-- info: 'Minerva.Verification.PetriCleanupHandoff.refusal_handoff_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanupHandoff.refusal_handoff_origin

/-- info: 'Minerva.Verification.PetriCleanupHandoff.preparation_interleaving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanupHandoff.preparation_interleaving

/-- info: 'Minerva.Verification.PetriCleanupHandoff.refusal_interleaving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanupHandoff.refusal_interleaving

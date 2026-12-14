/- Bounded drain refinement over the extracted one-step release root.

The concrete runner calls only the governed one-step root. Its model
keeps ordered release events and the complete state after every
release, so progress prefixes cannot drift away from the trace. Fuel
is checked before probing: exhausting it reports `limitReached` even
when the final successful release happened to make the state quiet.

This module proves an exact sequential macrostep. It introduces no
Rust batch operation, new governed source claim, or
multiset-determinism claim. -/
import Ideal.Proofs

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace IdealRelease

private instance : Inhabited Ev := ⟨⟨0#u128, 0#u64, 0#u64⟩⟩

/-- Position-carrying observation of the extracted state. Collection
adequacy remains the one-step contact's named assumption. -/
structure ModelState where
  progress : List (Key × Value)
  pending : List Ev

/-- Erases collection wrappers but no event or ordering information. -/
def observeState (state : State) : ModelState :=
  { progress := state.progress.counters.entries
    pending := state.pending.val }

/-- The exact pure state after releasing `chosen`. The caller proves
the index came from `choose`. -/
def advanceModel (state : ModelState) (chosen : Nat) : ModelState :=
  let event := state.pending[chosen]!
  { progress := Fifo.advancePure (stationOf event.stamp) event.deps state.progress
    pending := swapRemovePure state.pending chosen }

/-- The handwritten one-step model at the source observation boundary. -/
def stepModel (state : ModelState) : ModelState × Option Ev :=
  match choose state.progress state.pending with
  | none => (state, none)
  | some chosen =>
      let event := state.pending[chosen]!
      (advanceModel state chosen, some event)

/-- Source-observed one-step release. The witness brand is discharged
at the boundary; the event itself remains exact. -/
def releaseObserved (state : State) : Result (State × Option Ev) := do
  let (next, released) ←
    metis.ideal.ideal_pop_ready_event_extraction_root state
  ok (next, released.map (·.event))

/-- One generated step commutes with the handwritten model. -/
theorem releaseObserved_refines (state : State) :
    releaseObserved state
      ⦃ result =>
        (observeState result.1, result.2) = stepModel (observeState state) ⦄ := by
  unfold releaseObserved
  apply WP.spec_bind (release_step state)
  rintro ⟨next, released⟩ hstep
  change (observeState next, released.map (·.event)) =
    stepModel (observeState state)
  cases hchoice : choose state.progress.counters.entries state.pending.val with
  | none =>
      rw [hchoice] at hstep
      have hnext := congrArg Prod.fst hstep
      have hreleased := congrArg Prod.snd hstep
      simp only at hnext hreleased
      subst next
      subst released
      simp [stepModel, observeState, hchoice]
  | some chosen =>
      rw [hchoice] at hstep
      obtain ⟨hchosen, hadvance, hpending, hreleased⟩ := hstep
      change next.progress.counters.entries = _ at hadvance
      change next.pending.val = _ at hpending
      change released = some ⟨state.pending.val[chosen], ()⟩ at hreleased
      have hindex : state.pending.val[chosen]! = state.pending.val[chosen] :=
        getElem!_pos state.pending.val chosen hchosen
      simp only [stepModel, advanceModel, observeState, hchoice, hindex]
      apply Prod.ext
      · exact congrArg₂ ModelState.mk hadvance hpending
      · rw [hreleased]
        rfl

/-- Why a bounded drain stopped. `limitReached` records an exhausted
budget, not evidence that another release is available. -/
inductive DrainStop where
  | quiescent
  | limitReached
  deriving DecidableEq, Repr

/-- One released event paired with the exact state after its release. -/
structure ReleaseRecord where
  event : Ev
  after : ModelState

/-- Complete bounded-drain observation. Intermediate states make every
progress prefix and survivor multiplicity directly observable. -/
structure DrainResult where
  releases : List ReleaseRecord
  final : ModelState
  stop : DrainStop

/-- Handwritten `Drain_n` model with budget-before-probe semantics. -/
def drainModel : Nat → ModelState → DrainResult
  | 0, state => { releases := [], final := state, stop := .limitReached }
  | fuel + 1, state =>
      match stepModel state with
      | (next, none) => { releases := [], final := next, stop := .quiescent }
      | (next, some event) =>
          let tail := drainModel fuel next
          { tail with releases := { event, after := next } :: tail.releases }

/-- Concrete bounded drain obtained solely by iterating the governed
generated one-step root. -/
def drain : Nat → State → Result DrainResult
  | 0, state =>
      ok { releases := [], final := observeState state, stop := .limitReached }
  | fuel + 1, state => do
      let (next, released) ← releaseObserved state
      match released with
      | none =>
          ok { releases := [], final := observeState next, stop := .quiescent }
      | some event =>
          let tail ← drain fuel next
          ok { tail with
            releases := { event, after := observeState next } :: tail.releases }

/-- Fuel induction lifts the one-step commuting square to the complete
ordered trace, all progress prefixes, final state, survivors, and stop
reason. -/
theorem drain_refines (fuel : Nat) (state : State) :
    drain fuel state
      ⦃ result => result = drainModel fuel (observeState state) ⦄ := by
  induction fuel generalizing state with
  | zero => simp [drain, drainModel]
  | succ fuel ih =>
      unfold drain
      apply WP.spec_bind (releaseObserved_refines state)
      rintro ⟨next, released⟩ hstep
      cases released with
      | none =>
          change (observeState next, none) =
            stepModel (observeState state) at hstep
          change DrainResult.mk [] (observeState next) .quiescent =
            drainModel (fuel + 1) (observeState state)
          unfold drainModel
          rw [← hstep]
      | some event =>
          change (observeState next, some event) =
            stepModel (observeState state) at hstep
          apply WP.spec_bind (ih next)
          intro tail htail
          simp only [WP.spec_ok]
          unfold drainModel
          rw [← hstep]
          simp only
          rw [htail]

/-! ## Trace and boundary invariants -/

/-- Every record is the next exact model step from its predecessor. -/
def TraceValid : ModelState → List ReleaseRecord → Prop
  | _, [] => True
  | state, record :: rest =>
      stepModel state = (record.after, some record.event) ∧
      TraceValid record.after rest

/-- State reached by replaying the recorded post-states. -/
def traceFinal : ModelState → List ReleaseRecord → ModelState
  | state, [] => state
  | _, record :: rest => traceFinal record.after rest

/-- Full bounded-drain contract. The stop cases are intentionally
asymmetric: quiescence is certified by a probe before the budget is
spent, while a limit reports exactly `fuel` releases and makes no
claim about final eligibility. -/
def DrainContract (fuel : Nat) (initial : ModelState)
    (result : DrainResult) : Prop :=
  TraceValid initial result.releases ∧
  result.final = traceFinal initial result.releases ∧
  result.releases.length + result.final.pending.length =
    initial.pending.length ∧
  match result.stop with
  | .quiescent =>
      result.releases.length < fuel ∧
      choose result.final.progress result.final.pending = none
  | .limitReached => result.releases.length = fuel

private theorem stepModel_quiescent {state next : ModelState}
    (hstep : stepModel state = (next, none)) :
    next = state ∧ choose state.progress state.pending = none := by
  cases hchoice : choose state.progress state.pending with
  | none =>
      rw [stepModel, hchoice] at hstep
      have hnext := congrArg Prod.fst hstep
      simp only at hnext
      exact ⟨hnext.symm, rfl⟩
  | some chosen =>
      rw [stepModel, hchoice] at hstep
      have := congrArg Prod.snd hstep
      simp at this

private theorem stepModel_success_pending {state next : ModelState}
    {event : Ev} (hstep : stepModel state = (next, some event)) :
    next.pending.length + 1 = state.pending.length := by
  cases hchoice : choose state.progress state.pending with
  | none =>
      rw [stepModel, hchoice] at hstep
      have := congrArg Prod.snd hstep
      simp at this
  | some chosen =>
      obtain ⟨hchosen, _, _, _⟩ :=
        choose_spec state.progress state.pending chosen hchoice
      have hnext := congrArg Prod.fst hstep
      rw [stepModel, hchoice] at hnext
      simp only at hnext
      subst next
      have hperm := swap_remove_perm state.pending chosen hchosen
      simpa [advanceModel] using hperm.length_eq

/-- The handwritten model carries the exact release chain, final
state, pending multiplicity, and stop boundary for every fuel. -/
theorem drainModel_contract (fuel : Nat) (state : ModelState) :
    DrainContract fuel state (drainModel fuel state) := by
  induction fuel generalizing state with
  | zero => simp [DrainContract, drainModel, TraceValid, traceFinal]
  | succ fuel ih =>
      cases hstep : stepModel state with
      | mk next released =>
          cases released with
          | none =>
              obtain ⟨rfl, hquiet⟩ := stepModel_quiescent hstep
              simp [DrainContract, drainModel, hstep, TraceValid, traceFinal,
                hquiet]
          | some event =>
              have htail := ih next
              have hpending := stepModel_success_pending hstep
              unfold DrainContract at htail ⊢
              obtain ⟨htrace, hfinal, hconservation, hstop⟩ := htail
              simp only [drainModel, hstep]
              refine ⟨⟨hstep, htrace⟩, hfinal, ?_, ?_⟩
              · simp only [List.length_cons]
                omega
              · cases hreason : (drainModel fuel next).stop with
                | quiescent =>
                    rw [hreason] at hstop
                    simp only at hstop
                    simp only [List.length_cons]
                    exact ⟨by omega, hstop.2⟩
                | limitReached =>
                    rw [hreason] at hstop
                    simp only at hstop
                    simp only [List.length_cons]
                    omega

/-- Limit exhaustion is not evidence of remaining work: with no fuel,
even an already quiet state reports the unprobed limit boundary. -/
theorem limitReached_may_be_quiescent :
    ∃ state : ModelState,
      let result := drainModel 0 state
      result.stop = .limitReached ∧
        choose result.final.progress result.final.pending = none := by
  refine ⟨{ progress := [], pending := [] }, ?_⟩
  simp [drainModel, choose, chooseFrom]

/-- The source-conditional drain satisfies the same complete contract
as the handwritten model. -/
theorem drain_contract (fuel : Nat) (state : State) :
    drain fuel state
      ⦃ result => DrainContract fuel (observeState state) result ⦄ := by
  apply WP.spec_mono (drain_refines fuel state)
  intro result hrefines
  rw [hrefines]
  exact drainModel_contract fuel (observeState state)

/-- A successful release removes exactly one occurrence; quiescence
    removes none. The successful case is the permutation clause of the
    one-step contract read at lengths: the drain's variant. -/
theorem release_measures_pending (state : State) :
    metis.ideal.ideal_pop_ready_event_extraction_root state
      ⦃ result =>
        match result.2 with
        | some _ =>
            result.1.pending.val.length + 1 = state.pending.val.length
        | none => result.1 = state ⦄ := by
  apply WP.spec_mono (release_contract state)
  intro result hpost
  obtain ⟨hquiescent, hreleased⟩ := hpost
  cases hresult : result.2 with
  | none => exact hquiescent hresult |>.1
  | some witness =>
      obtain ⟨chosen, hchosen, _, _, _, _, hperm, _⟩ :=
        hreleased witness hresult
      simpa using hperm.length_eq

/-- info: 'IdealRelease.release_measures_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IdealRelease.release_measures_pending

/-- info: 'IdealRelease.releaseObserved_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IdealRelease.releaseObserved_refines

/-- info: 'IdealRelease.drain_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IdealRelease.drain_refines

/-- info: 'IdealRelease.drainModel_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IdealRelease.drainModel_contract

/-- info: 'IdealRelease.drain_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IdealRelease.drain_contract

/-- info: 'IdealRelease.limitReached_may_be_quiescent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IdealRelease.limitReached_may_be_quiescent

end IdealRelease

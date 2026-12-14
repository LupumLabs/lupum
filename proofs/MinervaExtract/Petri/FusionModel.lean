import Petri.Fusion

/-! The fixed generated table realizes the shared controller/plant model. -/

namespace Petri.Fusion

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet
open Petri.Execution Petri.AffineExecution

abbrev Place := Samples.Fusion.Place
abbrev Action := Samples.Fusion.Action

def placeIndex : Place → ℕ
  | .available => 0
  | .shared .permit => 1
  | .shared .acknowledgement => 2

def action : fusion.ControllerAction → Action
  | .Grant => .controller .grant
  | .Acknowledge => .controller .acknowledge

def actionIndex : Action → Std.Usize
  | .controller .grant => 0#usize
  | .reset => 1#usize
  | .controller .acknowledge => 2#usize

theorem index_action (command : fusion.ControllerAction) : index command = actionIndex (action command) := by
  cases command <;> rfl

def table : Array PetriTransition 3#usize := Array.make 3#usize
  [⟨fusion.AVAILABLE.to_slice, fusion.PERMIT.to_slice⟩,
   ⟨fusion.PERMIT.to_slice, fusion.ACKNOWLEDGEMENT.to_slice⟩,
   ⟨fusion.ACKNOWLEDGEMENT.to_slice, fusion.AVAILABLE.to_slice⟩]

def fixedNet : PetriNet := ⟨fusion.AVAILABLE.to_slice, table.to_slice⟩

theorem table_returned : fusion.transitions fusion.AVAILABLE fusion.PERMIT fusion.ACKNOWLEDGEMENT =
    ok table := rfl

theorem net_returned : fusion.net fusion.AVAILABLE table = ok fixedNet := rfl

def marking (source : Petri.Execution.State) : Place → ℕ :=
  fun p => count (row source.state.marking) (placeIndex p)

private theorem place_inside (p : Place) : placeIndex p < 3 := by
  cases p with
  | available => decide
  | shared p => cases p <;> decide

private theorem rows (a : Action) :
    ∃ transition, fixedNet.transitions.val[(actionIndex a).val]? = some transition ∧
      (∀ p, Samples.Fusion.net.pre p a = count transition.pre (placeIndex p)) ∧
      (∀ p, Samples.Fusion.net.post p a = count transition.post (placeIndex p)) := by
  cases a with
  | controller command => cases command <;>
      refine ⟨_, rfl, ?_, ?_⟩ <;> intro p <;> cases p with
      | available => simp only [fusion.AVAILABLE, fusion.PERMIT, fusion.ACKNOWLEDGEMENT]; rfl
      | shared p => cases p <;> (simp only [fusion.AVAILABLE, fusion.PERMIT, fusion.ACKNOWLEDGEMENT]; rfl)
  | reset =>
    refine ⟨_, rfl, ?_, ?_⟩ <;> intro p <;> cases p with
    | available => simp only [fusion.PERMIT, fusion.ACKNOWLEDGEMENT]; rfl
    | shared p => cases p <;> (simp only [fusion.PERMIT, fusion.ACKNOWLEDGEMENT]; rfl)

private theorem preparation_tokens {source : Petri.Execution.State} (shape : Shape source)
    (bound : source.net = fixedNet) (a : Action) (scratch : Slice Std.U64)
    (prepared : Preparation source (actionIndex a) (.Ok ()) scratch) :
    ∃ enabled : Enabled Samples.Fusion.net (marking source) a,
      (fun p => count scratch (placeIndex p)) = fire Samples.Fusion.net (marking source) a enabled := by
  obtain ⟨expected, selected, preEq, postEq⟩ := rows a
  cases prepared with
  | ready transition scratch actual available budget written =>
    rw [bound] at actual
    have same := Option.some.inj (actual.symm.trans selected)
    subst transition
    have width : source.state.marking.val.length = 3 := shape.marking.trans (by rw [bound]; simp [fixedNet, fusion.AVAILABLE])
    have enabled : Enabled Samples.Fusion.net (marking source) a := by
      intro p
      rw [preEq]
      exact available (placeIndex p) (by change placeIndex p < source.state.marking.val.length; rw [width]; exact place_inside p)
    refine ⟨enabled, ?_⟩
    funext p
    rw [written.before (placeIndex p) (by rw [width]; exact place_inside p)]
    simp only [balance, fire, preEq, postEq, marking]

theorem Dispatch.bound {source target : State} {request commit outcome}
    (specification : Dispatch source request commit target outcome) : target.inner.net = source.inner.net := by
  cases specification with
  | controller specification => cases specification <;> rfl
  | reset specification | delay specification => cases specification <;> rfl

theorem Dispatch.resources {source target : State} {request commit outcome}
    (specification : Dispatch source request commit target outcome) (shape : Shape source.inner)
    (bound : source.inner.net = fixedNet) :
    Samples.Fusion.resources (marking target.inner) = Samples.Fusion.resources (marking source.inner) := by
  cases specification with
  | controller specification =>
    cases specification with
    | refused | cancelled => rfl
    | committed scratch remaining prepared charged =>
      rw [index_action] at prepared
      obtain ⟨enabled, tokens⟩ := preparation_tokens shape bound _ scratch prepared
      change Samples.Fusion.resources (fun p => count scratch (placeIndex p)) = _
      rw [tokens]
      exact Samples.Fusion.fire_resources _ _ enabled
  | reset specification =>
    cases specification with
    | selection | guard | cancelledReset => rfl
    | reset action scratch remaining prepared contact charged =>
      obtain ⟨enabled, tokens⟩ := preparation_tokens shape bound .reset scratch prepared
      change Samples.Fusion.resources (fun p => count scratch (placeIndex p)) = _
      rw [tokens]
      exact Samples.Fusion.fire_resources _ _ enabled
  | delay specification => cases specification <;> rfl

structure ValidState where
  owner : State
  shape : Shape owner.inner
  bound : owner.inner.net = fixedNet
  content : ContentValid owner.inner.state.«local»
  conserved : Samples.Fusion.resources (marking owner.inner) = 1

noncomputable def ValidState.physical (source : ValidState) : Samples.Fusion.model.State :=
  ⟨(marking source.owner.inner, decode source.owner.inner.state.«local»), source.conserved, source.content.interval⟩

/-- The post-allocation state; allocation success is outside the selected roots. -/
def initial (budget : Std.U64) : ValidState where
  owner := ⟨⟨fixedNet, ⟨vector fusion.AVAILABLE.to_slice, vector fusion.AVAILABLE.to_slice, zero, budget⟩⟩⟩
  shape := by
    refine ⟨rfl, rfl, ?_⟩
    intro i inside
    have bound : i < 3 := inside
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl <;>
      simp [Array.make, fixedNet, table, vector, fusion.AVAILABLE, fusion.PERMIT, fusion.ACKNOWLEDGEMENT]
  bound := rfl
  content := by constructor <;> norm_num [zero]
  conserved := by
    simp [Array.make, Samples.Fusion.resources, marking, placeIndex, row, vector, alloc.vec.Vec.deref, count, fusion.AVAILABLE]

theorem initial_physical (budget : Std.U64) : (initial budget).physical = Samples.Fusion.start := by
  apply Subtype.ext
  apply Prod.ext
  · funext p
    cases p with
    | available => simp [Array.make, ValidState.physical, initial, marking, row, vector, alloc.vec.Vec.deref, count, placeIndex,
        fusion.AVAILABLE, Samples.Fusion.start, Samples.Fusion.state, Samples.Fusion.marking]
    | shared p => cases p <;> simp [Array.make, ValidState.physical, initial, marking, row, vector, alloc.vec.Vec.deref, count, placeIndex,
        fusion.AVAILABLE, Samples.Fusion.start, Samples.Fusion.state, Samples.Fusion.marking]
  · simp [ValidState.physical, initial, zero, decode, Petri.Affine.fractionValue,
      Samples.Fusion.start, Samples.Fusion.state]

def ValidState.after (source : ValidState) (request : fusion.Request) (valid : RequestValid request)
    (commit : Bool) (target : State) (record : fusion.Record)
    (returned : fusion.Execution.execute source.owner request commit = ok (target, record)) : ValidState :=
  let specification := (execute_result source.owner target source.shape source.content request valid commit record returned).2.2
  ⟨target, specification.shape source.shape, specification.bound.trans source.bound,
    specification.content source.content valid, (specification.resources source.shape source.bound).trans source.conserved⟩

noncomputable def label (request : fusion.Request) (valid : RequestValid request) : Hybrid.Label Action :=
  match request with
  | .Controller command => .action (action command)
  | .Reset => .action .reset
  | .Delay duration => .delay (time duration valid)

theorem Dispatch.committed_step {source target : ValidState} {request commit retired}
    (valid : RequestValid request)
    (specification : Dispatch source.owner request commit target.owner (.Committed retired)) :
    Samples.Fusion.model.system.step source.physical (label request valid) target.physical := by
  rcases source with ⟨source, shape, bound, content, conserved⟩
  rcases target with ⟨target, targetShape, targetBound, targetContent, targetConserved⟩
  cases specification with
  | controller specification =>
    cases specification with
    | committed scratch remaining prepared charged =>
      rw [index_action] at prepared
      obtain ⟨enabled, tokens⟩ := preparation_tokens shape bound _ scratch prepared
      refine ⟨⟨enabled, tokens⟩, ?_, ?_⟩
      · cases ‹fusion.ControllerAction› <;> trivial
      · cases ‹fusion.ControllerAction› <;> rfl
  | reset specification =>
    cases specification with
    | reset action scratch remaining prepared contact charged =>
      obtain ⟨enabled, tokens⟩ := preparation_tokens shape bound .reset scratch prepared
      refine ⟨⟨enabled, tokens⟩, Contact.value content contact, ?_⟩
      simp [Samples.Fusion.model, ValidState.physical, committed, zero, decode, Petri.Affine.fractionValue]
  | delay specification =>
    cases specification with
    | delay duration segment checked =>
      have segment := segment_sound content valid checked Samples.Fusion.net (marking source.inner)
      have agreement := (Hybrid.Affine.profile_segment_iff _ _ _ _ _).mp segment
      exact ⟨rfl, (Samples.Fusion.segment_iff _ _ _ _).mpr ⟨conserved, agreement⟩⟩

end Petri.Fusion

/-- info: 'Petri.Fusion.index_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.index_action
/-- info: 'Petri.Fusion.table_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.table_returned
/-- info: 'Petri.Fusion.net_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.net_returned
/-- info: 'Petri.Fusion.Dispatch.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.Dispatch.bound
/-- info: 'Petri.Fusion.Dispatch.resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.Dispatch.resources
/-- info: 'Petri.Fusion.initial_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.initial_physical
/-- info: 'Petri.Fusion.Dispatch.committed_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.Dispatch.committed_step
/-- info: 'Petri.Fusion.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.initial

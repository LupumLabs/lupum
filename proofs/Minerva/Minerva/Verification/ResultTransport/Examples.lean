import Minerva.Verification.ResultTransport.Sequencing

/-! Finite response controls use two actual-result binders and an explicit store.
These are mathematical fixture executions, without native or cost claims. -/

namespace Minerva.Verification.ResultTransport.Examples

open Aeneas Aeneas.Std Result
open MinervaExtract.ResultModel

private inductive Refusal where
  | quota | denied
  deriving DecidableEq

private structure Assignment where
  owner : Bool
  wide : Bool
  deriving DecidableEq

private def length (a : Assignment) : Nat := if a.wide then 2 else 1
private abbrev Selected (a : Assignment) := Fin (length a)
private abbrev Payload (a : Assignment) (i : Selected a) := Fin (i.val + 1) → Bool
private abbrev SelectionPacket (a : Assignment) :=
  Σ i : Selected a, core.result.Result (Payload a i) Refusal
private abbrev Receipt := Σ a : Assignment, core.result.Result (SelectionPacket a) Refusal

private inductive Event where
  | producer : Bool → Bool → Event
  | selection : Bool → Nat → Event
  | material : Bool → Nat → Event
  | refused
  deriving DecidableEq

private structure Store where
  quota : Nat
  writes : List Event
  deriving DecidableEq

private def record (s : Store) (amount : Nat) (event : Event) : Store :=
  ⟨s.quota - amount, s.writes ++ [event]⟩

private inductive Producer where
  | same0 | same1 | wide | refused | failed | diverged
  deriving DecidableEq

private inductive WireProducer where
  | u | v | w | x | y | z
  deriving DecidableEq

private def encodeProducer : Producer → WireProducer
  | .same0 => .y | .same1 => .z | .wide => .x
  | .refused => .w | .failed => .v | .diverged => .u

private def decodeProducer : WireProducer → Producer
  | .y => .same0 | .z => .same1 | .x => .wide
  | .w => .refused | .v => .failed | .u => .diverged

private def producerEquiv : Producer ≃ WireProducer where
  toFun := encodeProducer
  invFun := decodeProducer
  left_inv := by intro p; cases p <;> rfl
  right_inv := by intro p; cases p <;> rfl

private abbrev small : Assignment := ⟨false, false⟩
private abbrev large : Assignment := ⟨false, true⟩

private def produce (quota : Nat) (p : Producer) : State.Computation Assignment Refusal Store :=
  match p with
  | .failed => fail .panic
  | .diverged => div
  | .refused => ok (.Err .denied, record ⟨quota, []⟩ 1 .refused)
  | .same0 | .same1 | .wide =>
    let a := if p = .wide then large else small
    let after := record ⟨quota, []⟩ 1 (.producer a.owner a.wide)
    if quota = 0 then ok (.Err .quota, after) else ok (.Ok a, after)

private def produceWire (quota : Nat) (p : WireProducer) :
    State.Computation Assignment Refusal Store := produce quota (decodeProducer p)

private inductive SelectorReply where
  | first | second | refused | failed | diverged
  deriving DecidableEq

private def SelectorCode : Producer → Type
  | .same0 => Unit
  | .same1 => Bool
  | _ => SelectorReply

private def selectorReply (p : Producer) : SelectorCode p → SelectorReply :=
  match p with
  | .same0 => fun _ => .first
  | .same1 => fun (b : Bool) => match b with
    | false => .first
    | true => .refused
  | .wide | .refused | .failed | .diverged => id

private def boolEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := by intro b; cases b <;> rfl
  right_inv := by intro b; cases b <;> rfl

private def flipSelector : SelectorReply → SelectorReply
  | .first => .second | .second => .first
  | .refused => .refused | .failed => .failed | .diverged => .diverged

private def selectorEquiv (p : Producer) : SelectorCode p ≃ SelectorCode p :=
  match p with
  | .same0 => Equiv.refl Unit
  | .same1 => boolEquiv
  | .wide | .refused | .failed | .diverged =>
    ⟨flipSelector, flipSelector, by intro c; cases c <;> rfl,
      by intro c; cases c <;> rfl⟩

private def firstIndex (a : Assignment) : Selected a :=
  ⟨0, by cases value : a.wide <;> simp [length, value]⟩

private def select (a : Assignment) (s : Store) : SelectorReply →
    State.Computation (Selected a) Refusal Store
  | .failed => fail .panic
  | .diverged => div
  | .refused => ok (.Err .denied, record s 1 (.selection a.owner 2))
  | .first =>
    let after := record s 1 (.selection a.owner 0)
    if s.quota = 0 then ok (.Err .quota, after) else ok (.Ok (firstIndex a), after)
  | .second =>
    let after := record s 1 (.selection a.owner 1)
    if s.quota = 0 then ok (.Err .quota, after)
    else if bound : 1 < length a then ok (.Ok ⟨1, bound⟩, after)
    else ok (.Err .denied, after)

private def selectSource (p : Producer) (a : Assignment) (s : Store)
    (code : SelectorCode p) : State.Computation (Selected a) Refusal Store :=
  select a s (selectorReply p code)

private def selectWire (p : Producer) (a : Assignment) (s : Store)
    (code : SelectorCode p) : State.Computation (Selected a) Refusal Store :=
  select a s (selectorReply p ((selectorEquiv p).symm code))

private inductive MaterialReply where
  | deliver | refused | failed | diverged
  deriving DecidableEq

private def flipMaterial : MaterialReply → MaterialReply
  | .deliver => .refused | .refused => .deliver
  | .failed => .failed | .diverged => .diverged

private def materialEquiv : MaterialReply ≃ MaterialReply where
  toFun := flipMaterial
  invFun := flipMaterial
  left_inv := by intro c; cases c <;> rfl
  right_inv := by intro c; cases c <;> rfl

private def vectorEquiv (a : Assignment) (i : Selected a) : Payload a i ≃ Payload a i where
  toFun := fun vector position => !(vector position)
  invFun := fun vector position => !(vector position)
  left_inv := by intro vector; funext position; cases value : vector position <;> simp [value]
  right_inv := by intro vector; funext position; cases value : vector position <;> simp [value]

private def materialize (bit : Bool) (a : Assignment) (i : Selected a) (s : Store) :
    MaterialReply → State.Computation (Payload a i) Refusal Store
  | .failed => fail .panic
  | .diverged => div
  | .refused => ok (.Err .denied, record s 1 (.material a.owner i.val))
  | .deliver =>
    if i.val + 1 ≤ s.quota then
      ok (.Ok (fun _ => bit), record s (i.val + 1) (.material a.owner i.val))
    else ok (.Err .quota, record s 1 (.material a.owner i.val))

private def materialSource (a : Assignment) (i : Selected a) (s : Store)
    (reply : MaterialReply) := materialize false a i s reply

private def materialWire (a : Assignment) (i : Selected a) (s : Store)
    (reply : MaterialReply) := materialize true a i s (materialEquiv.symm reply)

private theorem material_run (a : Assignment) (i : Selected a) (s : Store)
    (reply : MaterialReply) :
    materialWire a i s (materialEquiv reply) =
      State.mapValue (vectorEquiv a i) (materialSource a i s reply) := by
  cases reply <;> dsimp [materialWire, materialEquiv, flipMaterial, materialSource, materialize]
  · split <;> rfl
  · rfl
  · rfl
  · rfl

private abbrev MaterialCodes (p : Producer) (a : Assignment) :=
  fun (_ : SelectorCode p) (_ : Selected a) (_ : Store) => MaterialReply

private def selectionTransport (p : Producer) (a : Assignment) (s : Store) :
    ResponseTransport (selectSource p a s) (selectWire p a s)
      (MaterialCodes p a) (MaterialCodes p a) where
  producer := selectorEquiv p
  producer_run := by
    intro code
    simp only [selectWire, selectSource, Equiv.symm_apply_apply]
  child := fun _ _ _ => materialEquiv

private def selectedPayloadEquiv (a : Assignment) : SelectionPacket a ≃ SelectionPacket a where
  toFun := State.Retained.mapPayload (fun i => vectorEquiv a i)
  invFun := State.Retained.mapPayload (fun i => (vectorEquiv a i).symm)
  left_inv := State.Retained.mapPayload_leftInverse _ _
    (fun i vector => (vectorEquiv a i).symm_apply_apply vector)
  right_inv := State.Retained.mapPayload_leftInverse _ _
    (fun i vector => (vectorEquiv a i).apply_symm_apply vector)

private abbrev Children (p : Producer) (a : Assignment) (s : Store) :=
  Schedule (selectSource p a s) (MaterialCodes p a)
private abbrev WireChildren (p : WireProducer) (a : Assignment) (s : Store) :=
  Schedule (selectWire (decodeProducer p) a s) (MaterialCodes (decodeProducer p) a)

private def childSource (p : Producer) (a : Assignment) (s : Store) (schedule : Children p a s) :
    State.Computation (SelectionPacket a) Refusal Store :=
  run (selectSource p a s) (MaterialCodes p a)
    (fun _ i after reply => materialSource a i after reply) schedule

private def childWire (p : WireProducer) (a : Assignment) (s : Store)
    (schedule : WireChildren p a s) : State.Computation (SelectionPacket a) Refusal Store :=
  run (selectWire (decodeProducer p) a s) (MaterialCodes (decodeProducer p) a)
    (fun _ i after reply => materialWire a i after reply) schedule

private theorem selection_run (p : Producer) (a : Assignment) (s : Store)
    (schedule : Children p a s) :
    run (selectWire p a s) (MaterialCodes p a)
        (fun _ i after reply => materialWire a i after reply)
        ((selectionTransport p a s).scheduleEquiv schedule) =
      State.mapValue (selectedPayloadEquiv a) (childSource p a s schedule) :=
  run_transport (selectionTransport p a s)
    (fun _ i after reply => materialSource a i after reply)
    (fun _ i after reply => materialWire a i after reply)
    (vectorEquiv a) (fun _ i after reply => material_run a i after reply) schedule

private def transport (quota : Nat) :
    ResponseTransport (produce quota) (produceWire quota) Children WireChildren where
  producer := producerEquiv
  producer_run := by intro p; cases p <;> rfl
  child := fun p a s => by
    cases p <;> exact (selectionTransport _ a s).scheduleEquiv

private theorem child_run (quota : Nat) (p : Producer) (a : Assignment) (s : Store)
    (schedule : Children p a s) :
    childWire ((transport quota).producer p) a s ((transport quota).child p a s schedule) =
      State.mapValue (selectedPayloadEquiv a) (childSource p a s schedule) := by
  cases p with
  | same0 => exact selection_run .same0 a s schedule
  | same1 => exact selection_run .same1 a s schedule
  | wide => exact selection_run .wide a s schedule
  | refused => exact selection_run .refused a s schedule
  | failed => exact selection_run .failed a s schedule
  | diverged => exact selection_run .diverged a s schedule

private abbrev secondIndex : Selected large := ⟨1, by decide⟩
private abbrev smallSchedule : Schedule (produce 4) Children := ⟨.same0, ⟨(), .deliver⟩⟩
private abbrev largeSchedule : Schedule (produce 4) Children := ⟨.wide, ⟨.second, .deliver⟩⟩
private abbrev quotaSchedule : Schedule (produce 3) Children := ⟨.wide, ⟨.second, .deliver⟩⟩
private abbrev selectionRefusal : Schedule (produce 4) Children := ⟨.same1, ⟨true, ()⟩⟩

/-- Both binders instantiate the local transport theorem for every declared schedule.
The concrete outputs retain selected payload lengths one and two. -/
theorem two_binder_transport_and_nonconstant_outputs :
    (∀ quota (schedule : Schedule (produce quota) Children),
      run (produceWire quota) WireChildren childWire ((transport quota).scheduleEquiv schedule) =
        State.mapValue (State.Retained.mapPayload (fun a => selectedPayloadEquiv a))
          (run (produce quota) Children childSource schedule)) ∧
    run (produce 4) Children childSource smallSchedule =
      ok (.Ok ⟨small, .Ok ⟨firstIndex small, .Ok (fun _ => false)⟩⟩,
        ⟨1, [.producer false false, .selection false 0, .material false 0]⟩) ∧
    run (produce 4) Children childSource largeSchedule =
      ok (.Ok ⟨large, .Ok ⟨secondIndex, .Ok (fun _ => false)⟩⟩,
        ⟨0, [.producer false true, .selection false 1, .material false 1]⟩) ∧
    (firstIndex small).val + 1 = 1 ∧ secondIndex.val + 1 = 2 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro quota schedule
  exact run_transport (transport quota) childSource childWire selectedPayloadEquiv
    (child_run quota) schedule

/-- Equal returned assignments and stores do not determine occurrence-indexed domains. -/
theorem equal_returns_keep_distinct_response_domains :
    produce 4 .same0 = produce 4 .same1 ∧
    ¬ Nonempty (SelectorCode .same0 ≃ SelectorCode .same1) ∧
    run (produce 4) Children childSource selectionRefusal =
      ok (.Ok ⟨small, .Err .denied⟩,
        ⟨2, [.producer false false, .selection false 2]⟩) ∧
    (transport 4).producer .same0 ≠ (transport 4).producer .same1 := by
  refine ⟨rfl, ?_, rfl, by decide⟩
  rintro ⟨equiv⟩
  have same : equiv.symm false = equiv.symm true := Subsingleton.elim (α := Unit) _ _
  have impossible := equiv.symm.injective same
  cases impossible

/-- Stopping producers have Unit tails and bypass a genuinely divergent child. -/
theorem producer_stop_channels_have_no_child :
    Tail (Children .refused) (produce 4 .refused) = Unit ∧
    Tail (Children .failed) (produce 4 .failed) = Unit ∧
    Tail (Children .diverged) (produce 4 .diverged) = Unit ∧
    run (B := SelectionPacket) (F := Refusal) (produce 4) Children (fun _ _ _ _ => div) ⟨.refused, ()⟩ =
      ok (.Err .denied, ⟨3, [.refused]⟩) ∧
    run (B := SelectionPacket) (F := Refusal) (produce 4) Children (fun _ _ _ _ => div) ⟨.failed, ()⟩ =
      fail .panic ∧
    run (B := SelectionPacket) (F := Refusal) (produce 4) Children (fun _ _ _ _ => div) ⟨.diverged, ()⟩ = div :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A later normal refusal retains both actual parents and its changed post-state. -/
theorem child_refusals_keep_parents_and_poststate :
    run (produce 4) Children childSource selectionRefusal =
      ok (.Ok ⟨small, .Err .denied⟩,
        ⟨2, [.producer false false, .selection false 2]⟩) ∧
    run (produce 3) Children childSource quotaSchedule =
      ok (.Ok ⟨large, .Ok ⟨secondIndex, .Err .quota⟩⟩,
        ⟨0, [.producer false true, .selection false 1, .material false 1]⟩) ∧
    (⟨0, [.producer false true, .selection false 1, .material false 1]⟩ : Store) ≠
      ⟨1, [.producer false true, .selection false 1]⟩ := by
  exact ⟨rfl, rfl, by decide⟩

private abbrev failedSelection : Schedule (produce 4) Children := ⟨.wide, ⟨.failed, ()⟩⟩
private abbrev divergentSelection : Schedule (produce 4) Children := ⟨.wide, ⟨.diverged, ()⟩⟩
private abbrev failedMaterial : Schedule (produce 4) Children := ⟨.wide, ⟨.second, .failed⟩⟩
private abbrev divergentMaterial : Schedule (produce 4) Children := ⟨.wide, ⟨.second, .diverged⟩⟩

/-- Either child stage propagates outer failure and divergence without a normal receipt. -/
theorem child_outer_channels_fabricate_no_receipt :
    run (produce 4) Children childSource failedSelection = fail .panic ∧
    run (produce 4) Children childSource divergentSelection = div ∧
    run (produce 4) Children childSource failedMaterial = fail .panic ∧
    run (produce 4) Children childSource divergentMaterial = div ∧
    ∀ receipt after,
      run (produce 4) Children childSource failedMaterial ≠ ok (.Ok receipt, after) ∧
      run (produce 4) Children childSource divergentMaterial ≠ ok (.Ok receipt, after) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro receipt after
  constructor
  · intro impossible
    cases impossible
  · intro impossible
    cases impossible

private abbrev materialInput : Store :=
  ⟨1, [.producer false true, .selection false 1]⟩

/-- Resetting quota at the second binder violates its exact occurrence/state-indexed run law. -/
theorem resetting_quota_violates_child_run :
    materialWire large secondIndex { materialInput with quota := 4 }
        (materialEquiv .deliver) ≠
      State.mapValue (vectorEquiv large secondIndex)
        (materialSource large secondIndex materialInput .deliver) := by
  intro impossible
  cases impossible

private def collapseProducer : Producer → Producer
  | .same1 => .same0
  | p => p

private inductive MissingProducer where
  | same0 | same1 | wide | failed | diverged

private def missingProduce : MissingProducer → State.Computation Assignment Refusal Store
  | .same0 => produce 4 .same0 | .same1 => produce 4 .same1 | .wide => produce 4 .wide
  | .failed => fail .panic | .diverged => div

/-- Collapsing equal-return occurrences loses injectivity; deleting refusal loses a legal outcome. -/
theorem collapsed_or_missing_domains_are_rejected :
    (¬ ∃ t : ResponseTransport (produce 4) (produceWire 4) Children WireChildren,
      ∀ p, t.producer p = encodeProducer (collapseProducer p)) ∧
    ¬ Nonempty (ResponseTransport (produce 4) missingProduce Children (fun _ _ _ => Unit)) := by
  constructor
  · rintro ⟨t, encoded⟩
    have same : t.producer .same0 = t.producer .same1 :=
      (encoded .same0).trans (encoded .same1).symm
    have impossible := t.producer.injective same
    cases impossible
  · rintro ⟨t⟩
    have impossible := t.producer_run .refused
    cases selected : t.producer .refused <;>
      simp [selected, missingProduce, produce, record] at impossible

private abbrev swapped : Assignment := ⟨true, false⟩

private def badProduceWire : WireProducer → State.Computation Assignment Refusal Store
  | .y => ok (.Ok swapped, record ⟨4, []⟩ 1 (.producer false false))
  | code => produceWire 4 code

/-- Public tags and lengths do not justify replacing the retained assignment. -/
theorem equal_public_tag_parent_swap_is_rejected :
    Assignment.wide small = Assignment.wide swapped ∧
    length small = length swapped ∧
    badProduceWire (producerEquiv .same0) ≠ produce 4 .same0 := by
  refine ⟨rfl, rfl, ?_⟩
  intro impossible
  cases impossible

end Minerva.Verification.ResultTransport.Examples

/--
info: 'Minerva.Verification.ResultTransport.Examples.two_binder_transport_and_nonconstant_outputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.Examples.two_binder_transport_and_nonconstant_outputs

/--
info: 'Minerva.Verification.ResultTransport.Examples.equal_returns_keep_distinct_response_domains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.Examples.equal_returns_keep_distinct_response_domains

/--
info: 'Minerva.Verification.ResultTransport.Examples.producer_stop_channels_have_no_child' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.Examples.producer_stop_channels_have_no_child

/--
info: 'Minerva.Verification.ResultTransport.Examples.child_refusals_keep_parents_and_poststate' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.Examples.child_refusals_keep_parents_and_poststate

/--
info: 'Minerva.Verification.ResultTransport.Examples.child_outer_channels_fabricate_no_receipt' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.Examples.child_outer_channels_fabricate_no_receipt

/--
info: 'Minerva.Verification.ResultTransport.Examples.resetting_quota_violates_child_run' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.Examples.resetting_quota_violates_child_run

/--
info: 'Minerva.Verification.ResultTransport.Examples.collapsed_or_missing_domains_are_rejected' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.Examples.collapsed_or_missing_domains_are_rejected

/--
info: 'Minerva.Verification.ResultTransport.Examples.equal_public_tag_parent_swap_is_rejected' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.Examples.equal_public_tag_parent_swap_is_rejected

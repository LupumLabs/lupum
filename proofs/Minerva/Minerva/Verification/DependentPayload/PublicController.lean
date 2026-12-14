import DependentPayload.PublicController.Funs

/-!
The generated P2 controller, with exact environmental and response domains.
Only Use observes current permission; all other descriptors and the controller's
memory contain FIFO/occupancy alone. `Store` belongs to the semantic observer.
These theorems establish selection and public bookkeeping, not native observation,
packet custody, a protected interval, grant acquisition, or response execution.
-/

namespace Minerva.Verification.DependentPayload.PublicController

open Aeneas Aeneas.Std Result
open public_controller

/-- Slot 0 is `false`, slot 1 is `true`; order is chronological enrollment. -/
def fifo : Control → List Bool
  | .Empty => []
  | .Only0 => [false]
  | .Only1 => [true]
  | .Both01 => [false, true]
  | .Both10 => [true, false]

def mode : Store → Control
  | .Empty => .Empty
  | .Only0 _ => .Only0
  | .Only1 _ => .Only1
  | .Both01 _ _ => .Both01
  | .Both10 _ _ => .Both10

def permission : Store → Bool → Bool
  | .Empty, _ => false
  | .Only0 open0, false => open0
  | .Only0 _, true => false
  | .Only1 _, false => false
  | .Only1 open1, true => open1
  | .Both01 open0 _, false | .Both10 open0 _, false => open0
  | .Both01 _ open1, true | .Both10 _ open1, true => open1

def firstFree (control : Control) : Option Bool :=
  if false ∉ fifo control then some false
  else if true ∉ fifo control then some true else none

/-- Fixed environmental capacity/retirement domains and truthful equality classes.
No condition depends on whether a successful response can be synthesized.
Packet validity/freshness and truth of native observations remain external facts. -/
def EnvironmentalDomain (store : Store) : Request → Prop
  | .Return => (fifo (mode store)).length < 2
  | .Maintain => True
  | .RetireOldest => fifo (mode store) ≠ []
  | .Use equal0 equal1 =>
      (equal0 = true → false ∈ fifo (mode store)) ∧
      (equal1 = true → true ∈ fifo (mode store)) ∧
      ¬ (equal0 = true ∧ equal1 = true)

def IsUse : Request → Prop
  | .Use _ _ => True
  | _ => False

def EntryAvailable (store : Store) (input : Request) (slot : Bool) : Prop :=
  match input with
  | .Use equal0 equal1 =>
      slot ∈ fifo (mode store) ∧
      (if slot then equal1 else equal0) = true ∧ permission store slot = true
  | _ => False

/-- The report's eight independent local domain equations. -/
def CodeDomain (store : Store) (input : Request) : ReplyCode → Prop
  | .Keep0 => input = .Return ∧ firstFree (mode store) = some false
  | .Keep1 => input = .Return ∧ firstFree (mode store) = some true
  | .Tick => input = .Maintain
  | .Drop0 => input = .RetireOldest ∧ (fifo (mode store)).head? = some false
  | .Drop1 => input = .RetireOldest ∧ (fifo (mode store)).head? = some true
  | .Enter0 => EntryAvailable store input false
  | .Enter1 => EntryAvailable store input true
  | .Unavailable => IsUse input ∧
      ¬ EntryAvailable store input false ∧ ¬ EntryAvailable store input true

theorem control_exact (store : Store) : control store = ok (mode store) := by
  cases store <;> rfl

theorem observe_total (store : Store) (input : Request) :
    ∃ result, observe store input = ok result := by
  cases input with
  | Return => cases store <;> simp [observe]
  | Maintain => simp [observe, control_exact]
  | RetireOldest => cases store <;> simp [observe]
  | Use equal0 equal1 =>
      cases equal0 <;> cases equal1 <;> cases store <;> simp [observe]

/-- Every legal model row is admitted, including closed cells and query misses. -/
theorem observe_some_iff (store : Store) (input : Request) :
    (∃ boundary, observe store input = ok (some boundary)) ↔
      EnvironmentalDomain store input := by
  cases input with
  | Return => cases store <;> simp [observe, EnvironmentalDomain, mode, fifo]
  | Maintain => simp [observe, control_exact, EnvironmentalDomain]
  | RetireOldest => cases store <;> simp [observe, EnvironmentalDomain, mode, fifo]
  | Use equal0 equal1 =>
      cases equal0 <;> cases equal1 <;> cases store <;>
        simp [observe, EnvironmentalDomain, mode, fifo]

/-- A rejected observation is an input-contract violation, never Unavailable. -/
theorem observe_none_iff (store : Store) (input : Request) :
    observe store input = ok none ↔ ¬ EnvironmentalDomain store input := by
  obtain ⟨result, equation⟩ := observe_total store input
  rw [← observe_some_iff, equation]
  cases result <;> simp

/-- Accepted observations preserve exactly the public FIFO and equality request. -/
theorem observe_faithful {store : Store} {input : Request} {boundary : Boundary}
    (observed : observe store input = ok (some boundary)) :
    before boundary = ok (mode store) ∧ request boundary = ok input := by
  cases input with
  | Return =>
      cases store <;> simp [observe] at observed <;> subst boundary <;> exact ⟨rfl, rfl⟩
  | Maintain =>
      simp [observe, control_exact] at observed
      subst boundary
      exact ⟨rfl, rfl⟩
  | RetireOldest =>
      cases store <;> simp [observe] at observed <;> subst boundary <;> exact ⟨rfl, rfl⟩
  | Use equal0 equal1 =>
      cases equal0 <;> cases equal1 <;> cases store <;>
        simp [observe] at observed <;> subst boundary <;> exact ⟨rfl, rfl⟩

/-- Hidden permissions are erased at every non-Use boundary. -/
theorem non_use_hides_permissions {first second : Store} (same : mode first = mode second)
    (input : Request) (nonUse : ¬ IsUse input) :
    observe first input = observe second input := by
  cases input <;> cases first <;> cases second <;>
    simp_all [mode, IsUse, observe, public_controller.control]

/-- The selector has precisely the required code domain at every accepted row. -/
theorem choose_exact {store : Store} {input : Request} {boundary : Boundary}
    (observed : observe store input = ok (some boundary)) (code : ReplyCode) :
    choose boundary = ok code ↔ CodeDomain store input code := by
  cases input with
  | Return =>
      cases store <;> simp [observe] at observed <;> subst boundary <;> cases code <;>
        simp [choose, CodeDomain, EntryAvailable, IsUse, mode, fifo, firstFree]
  | Maintain =>
      cases store <;> simp [observe, public_controller.control] at observed <;>
        subst boundary <;> cases code <;> simp [choose, CodeDomain, EntryAvailable, IsUse]
  | RetireOldest =>
      cases store <;> simp [observe] at observed <;> subst boundary <;> cases code <;>
        simp [choose, CodeDomain, EntryAvailable, IsUse, mode, fifo]
  | Use equal0 equal1 =>
      cases equal0 <;> cases equal1 <;> cases store <;>
        simp [observe] at observed <;> subst boundary <;> cases code <;>
        simp [choose, CodeDomain, EntryAvailable, IsUse, mode, fifo, permission]
      all_goals split <;> simp_all

theorem choose_total (boundary : Boundary) : ∃ code, choose boundary = ok code := by
  cases boundary with
  | Returning view => cases view <;> simp [choose]
  | Maintaining _ => simp [choose]
  | Retiring view => cases view <;> simp [choose]
  | Using view =>
      cases view with
      | Empty => simp [choose]
      | Only0 open0 equal0 => cases open0 <;> cases equal0 <;> simp [choose]
      | Only1 open1 equal1 => cases open1 <;> cases equal1 <;> simp [choose]
      | Both01 open0 open1 query =>
          cases query <;> cases open0 <;> cases open1 <;> simp [choose]
      | Both10 open0 open1 query =>
          cases query <;> cases open0 <;> cases open1 <;> simp [choose]

/-- Exactness provides one required code, and forbids any other admitted code. -/
theorem unique_code {store : Store} {input : Request} {boundary : Boundary}
    (observed : observe store input = ok (some boundary)) :
    ∃ code, choose boundary = ok code ∧
      ∀ other, CodeDomain store input other ↔ other = code := by
  obtain ⟨code, selected⟩ := choose_total boundary
  refine ⟨code, selected, fun other => ?_⟩
  rw [← choose_exact observed other, selected]
  simp [eq_comm]

/-- Equal public observations have exactly the same required local code domains,
even when the actual observer-side states and requests differ. -/
theorem same_observation_same_domains {first second : Store} {left right : Request}
    {boundary : Boundary} (observedLeft : observe first left = ok (some boundary))
    (observedRight : observe second right = ok (some boundary)) (code : ReplyCode) :
    CodeDomain first left code ↔ CodeDomain second right code :=
  (choose_exact observedLeft code).symm.trans (choose_exact observedRight code)

/-- A single actual generated selection is correct at every compatible world. -/
theorem same_observation_uniform {first second : Store} {left right : Request}
    {boundary : Boundary} (observedLeft : observe first left = ok (some boundary))
    (observedRight : observe second right = ok (some boundary)) :
    ∃ code, choose boundary = ok code ∧
      CodeDomain first left code ∧ CodeDomain second right code := by
  obtain ⟨code, selected⟩ := choose_total boundary
  exact ⟨code, selected, (choose_exact observedLeft code).mp selected,
    (choose_exact observedRight code).mp selected⟩

/-- A concrete representative for every public descriptor. Non-Use permission
bits are arbitrary here; they are not reconstructed from the public descriptor. -/
def representative : Boundary → Store
  | .Returning .Empty => .Empty
  | .Returning .Only0 => .Only0 false
  | .Returning .Only1 => .Only1 false
  | .Maintaining .Empty => .Empty
  | .Maintaining .Only0 => .Only0 false
  | .Maintaining .Only1 => .Only1 false
  | .Maintaining .Both01 => .Both01 false false
  | .Maintaining .Both10 => .Both10 false false
  | .Retiring .Only0 => .Only0 false
  | .Retiring .Only1 => .Only1 false
  | .Retiring .Both01 => .Both01 false false
  | .Retiring .Both10 => .Both10 false false
  | .Using .Empty => .Empty
  | .Using (.Only0 open0 _) => .Only0 open0
  | .Using (.Only1 open1 _) => .Only1 open1
  | .Using (.Both01 open0 open1 _) => .Both01 open0 open1
  | .Using (.Both10 open0 open1 _) => .Both10 open0 open1

theorem representation_complete (boundary : Boundary) :
    ∃ input, request boundary = ok input ∧
      observe (representative boundary) input = ok (some boundary) := by
  cases boundary with
  | Returning view => cases view <;> simp [request, representative, observe]
  | Maintaining view => cases view <;> simp [request, representative, observe, public_controller.control]
  | Retiring view => cases view <;> simp [request, representative, observe]
  | Using view =>
      cases view with
      | Empty => simp [request, representative, observe]
      | Only0 open0 equal0 => cases equal0 <;> simp [request, representative, observe]
      | Only1 open1 equal1 => cases equal1 <;> simp [request, representative, observe]
      | Both01 open0 open1 query => cases query <;> simp [request, representative, observe]
      | Both10 open0 open1 query => cases query <;> simp [request, representative, observe]

/-- The actual generated chooser factors through public observation even when
the hidden packages inhabit entirely different, unrelated dependent families. -/
def chooseWithFibre {Fibre : Boundary → Type u}
    (actual : (boundary : Boundary) × Fibre boundary) : Result ReplyCode :=
  choose actual.1

theorem same_public_different_fibres {Fibre : Boundary → Type u}
    {Other : Boundary → Type v} (first : (boundary : Boundary) × Fibre boundary)
    (second : (boundary : Boundary) × Other boundary) (same : first.1 = second.1) :
    chooseWithFibre first = chooseWithFibre second :=
  congrArg choose same

/-- Every FIFO mode is legal and has at most two distinct enrolled cells. -/
theorem fifo_invariant (control : Control) :
    (fifo control).Nodup ∧ (fifo control).length ≤ 2 := by
  cases control <;> simp [fifo]

def permissionCount (store : Store) : Nat :=
  (if permission store false then 1 else 0) + (if permission store true then 1 else 0)

theorem permission_count_le (store : Store) :
    permissionCount store ≤ (fifo (mode store)).length := by
  cases store with
  | Empty => decide
  | Only0 open0 => cases open0 <;> decide
  | Only1 open1 => cases open1 <;> decide
  | Both01 open0 open1 => cases open0 <;> cases open1 <;> decide
  | Both10 open0 open1 => cases open0 <;> cases open1 <;> decide

def pending : Boundary → Nat
  | .Returning _ => 1
  | _ => 0

/-- The pending Return is counted before Keep, rather than being erased by the
enrolled-cell bound. Counts describe model permissions, not native ownership. -/
theorem boundary_capacity (store : Store) (boundary : Boundary)
    (same : before boundary = ok (mode store)) :
    permissionCount store + pending boundary ≤
        (fifo (mode store)).length + pending boundary ∧
      (fifo (mode store)).length + pending boundary ≤ 2 := by
  refine ⟨Nat.add_le_add_right (permission_count_le store) _, ?_⟩
  cases boundary with
  | Returning view => cases view <;> cases store <;> simp_all [before, mode, fifo, pending]
  | Maintaining view =>
      cases view <;> cases store <;> simp_all [before, mode, fifo, pending]
  | Retiring view => cases view <;> cases store <;> simp_all [before, mode, fifo, pending]
  | Using view => cases view <;> cases store <;> simp_all [before, mode, fifo, pending]

/-- This is public bookkeeping for a completed response, independent of bits
and packet execution. Use and Maintain preserve FIFO; Return appends first-free;
Retire removes exactly the FIFO head. -/
theorem next_control_exact (boundary : Boundary) :
    ∃ prior next, before boundary = ok prior ∧ next_control boundary = ok next ∧
      match boundary with
      | .Returning _ => ∃ slot, firstFree prior = some slot ∧ fifo next = fifo prior ++ [slot]
      | .Maintaining _ | .Using _ => next = prior
      | .Retiring _ => fifo next = (fifo prior).tail := by
  cases boundary with
  | Returning view => cases view <;> simp [before, next_control, firstFree, fifo]
  | Maintaining _ => simp [before, next_control]
  | Retiring view => cases view <;> simp [before, next_control, fifo]
  | Using view => cases view <;> simp [before, next_control]

end Minerva.Verification.DependentPayload.PublicController
/-- info: 'Minerva.Verification.DependentPayload.PublicController.fifo' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.fifo

/-- info: 'Minerva.Verification.DependentPayload.PublicController.mode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.mode

/-- info: 'Minerva.Verification.DependentPayload.PublicController.permission' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.permission

/-- info: 'Minerva.Verification.DependentPayload.PublicController.firstFree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.firstFree

/-- info: 'Minerva.Verification.DependentPayload.PublicController.EnvironmentalDomain' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.EnvironmentalDomain

/-- info: 'Minerva.Verification.DependentPayload.PublicController.IsUse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.IsUse

/-- info: 'Minerva.Verification.DependentPayload.PublicController.EntryAvailable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.EntryAvailable

/-- info: 'Minerva.Verification.DependentPayload.PublicController.CodeDomain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.CodeDomain

/-- info: 'Minerva.Verification.DependentPayload.PublicController.control_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.control_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicController.observe_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.observe_total

/-- info: 'Minerva.Verification.DependentPayload.PublicController.observe_some_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.observe_some_iff

/-- info: 'Minerva.Verification.DependentPayload.PublicController.observe_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.observe_none_iff

/-- info: 'Minerva.Verification.DependentPayload.PublicController.observe_faithful' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.observe_faithful

/-- info: 'Minerva.Verification.DependentPayload.PublicController.non_use_hides_permissions' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.non_use_hides_permissions

/-- info: 'Minerva.Verification.DependentPayload.PublicController.choose_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.choose_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicController.choose_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.choose_total

/-- info: 'Minerva.Verification.DependentPayload.PublicController.unique_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.unique_code

/-- info: 'Minerva.Verification.DependentPayload.PublicController.same_observation_same_domains' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.same_observation_same_domains

/-- info: 'Minerva.Verification.DependentPayload.PublicController.same_observation_uniform' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.same_observation_uniform

/-- info: 'Minerva.Verification.DependentPayload.PublicController.representative' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.representative

/-- info: 'Minerva.Verification.DependentPayload.PublicController.representation_complete' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.representation_complete

/-- info: 'Minerva.Verification.DependentPayload.PublicController.chooseWithFibre' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.chooseWithFibre

/-- info: 'Minerva.Verification.DependentPayload.PublicController.same_public_different_fibres' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.same_public_different_fibres

/-- info: 'Minerva.Verification.DependentPayload.PublicController.fifo_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.fifo_invariant

/-- info: 'Minerva.Verification.DependentPayload.PublicController.permissionCount' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.permissionCount

/-- info: 'Minerva.Verification.DependentPayload.PublicController.permission_count_le' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.permission_count_le

/-- info: 'Minerva.Verification.DependentPayload.PublicController.pending' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.pending

/-- info: 'Minerva.Verification.DependentPayload.PublicController.boundary_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.boundary_capacity

/-- info: 'Minerva.Verification.DependentPayload.PublicController.next_control_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.next_control_exact

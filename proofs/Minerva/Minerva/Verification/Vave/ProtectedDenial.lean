import Minerva.Verification.Desc.PreparedDenial
import Minerva.Verification.Vave.ProtectedCaller

/-! Tail preparation denial at the actual protected caller. Generated caller
return, internal denial inventory, supplied cleanup execution and native frame
attachment are distinct evidence. A generic error's interpreted owners already
belong to the enclosing inventory; fresh error allocation needs another law. -/

namespace Minerva.Verification.Vave.ProtectedDenial

open Aeneas Aeneas.Std Result affectio vav_core
open _root_.Desc
open _root_.Desc.Prepared
open _root_.Desc.Vave.Continuation _root_.Desc.Vave.Protected
open Minerva.Verification.Desc.PreparedCustody
open Minerva.Verification.Desc.PreparedDenial

def tailInput {R : Type} (source : owned.continuation.Captured) (checked : Checked source)
    (endpoint : vave.Endpoint) (middle : desc.Store) (limits : desc.prepared.Limits) (second : R) : Input R :=
  ⟨middle, Source.primitive source.program.«then» (checked.binding endpoint).bit,
    endpoint.owner, Slice.new Bool, limits, second⟩

/-- The actual first receipt is retained by the generated caller while every
returning tail-preparation failure yields its own source-specific internal cut.
This needs no cleanup totality and claims no actual cleanup execution. -/
theorem tail_inventory {R E : Type} (reserve : desc.prepared.Reservation R E)
    (snapshot : R → Pool.Snapshot) (native : Pool.NativeBacking R)
    (cells : R → List Cell) (observe : R → Payload → R → Native.Observation)
    (pool : Pool.Law reserve snapshot native) (occurrences : Occurrences reserve snapshot cells observe)
    (source : owned.continuation.Captured) (bit : Bool) (checked : Checked source)
    (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
    (rep : Represents receipt (.Returned endpoint))
    (before middle : desc.Store) (wf : _root_.Desc.Wf middle) (owner : desc.Handle)
    (limits : desc.prepared.Limits) (initial second final : R)
    (error : desc.prepared.PrepareError E)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (firstCall : (factory reserve).invoke initial before
      (Source.primitive source.program.first bit) owner limits = ok (.Ok receipt, second, middle))
    (tailCall : desc.prepared.prepared_factory_extraction_root reserve middle
      (Source.primitive source.program.«then» (checked.binding endpoint).bit) endpoint.owner
      (Slice.new Bool) limits second = ok (.Err error, back, final))
    {platform : Platform} {owns : Token → Backing.Storage → Prop}
    (storeFields : StoreFields) (receiptFields : ReceiptFields) (frame : List Cell)
    (storeFits : storeFields.Fits middle) (receiptFits : receiptFields.Fits receipt)
    (interpretError : E → List Cell)
    (custody : Custody platform owns
      (cells second ++ (storeFields.cells ++ receiptFields.cells ++ frame) ++ errorFootprint interpretError error)) :
    ∃ cut : Cut reserve (tailInput source checked endpoint middle limits second) error final,
    ∃ inventory : Inventory reserve snapshot cells observe (tailInput source checked endpoint middle limits second)
        cut platform owns (storeFields.cells ++ receiptFields.cells ++ frame) interpretError,
      vave.continuation.protected.run (factory reserve) (prepare source bit) before owner limits initial =
        ok (⟨source, .Continued ⟨receipt⟩ (.Err error)⟩, middle, final) ∧
      vave.continuation.protected.Execution.retained
        (E := E) ⟨source, .Continued ⟨receipt⟩ (.Err error)⟩ = ok (some ⟨source, ⟨receipt⟩⟩) ∧
      vave.continuation.protected.protected_result_extraction_root
        (vave.continuation.protected.Execution.mk source (.Continued ⟨receipt⟩ (.Err error))) =
        ok (some ⟨source, ⟨receipt⟩⟩, .Then, .NotStarted error endpoint.owner) ∧
      vave.continuation.protected.Retained.record ⟨source, ⟨receipt⟩⟩ =
        ok (rewitness (vave.continuation.protected.Endpoint.mk receipt) (checked.binding endpoint).record) ∧
      storeFields.Fits middle ∧ receiptFields.Fits receipt ∧
      inventory.locals.map Cell.payload = cut.payloads := by
  obtain ⟨⟨cut⟩, _⟩ := factory_cut reserve (tailInput source checked endpoint middle limits second)
    error final back tailCall
  obtain ⟨inventory⟩ := inventory_at_cut pool occurrences
    (tailInput source checked endpoint middle limits second) wf cut
    (storeFields.cells ++ receiptFields.cells ++ frame) interpretError custody
  obtain ⟨ran, result, record⟩ := tail_denied reserve source bit checked receipt endpoint rep
    before middle owner limits initial second final error back firstCall tailCall
  exact ⟨cut, inventory, ran, rfl, result, record, storeFits, receiptFits, inventory.payloads⟩

/-- Every supplied actual cleanup prefix retains the exact first-receipt fields
and the actual middle Store. Completion leaves zero construction debt; the
generated protected return never exposes vanished locals as residual owners. -/
theorem tail_actual_cleanup {R E W : Type} {reserve : desc.prepared.Reservation R E}
    {snapshot : R → Pool.Snapshot} {cells : R → List Cell}
    {observe : R → Payload → R → Native.Observation} {source : owned.continuation.Captured}
    {checked : Checked source} {endpoint : vave.Endpoint} {middle : desc.Store}
    {limits : desc.prepared.Limits} {second final : R} {error : desc.prepared.PrepareError E}
    {cut : Cut reserve (tailInput source checked endpoint middle limits second) error final}
    {platform : Platform} {owns : W → Token → Backing.Storage → Prop}
    {release : W → Cell → W → Prop} {spent : W → Nat}
    (effects : Cleanup.Effects platform owns release spent)
    {before after : W} {storeFields : StoreFields} {receiptFields : ReceiptFields} {frame : List Cell}
    {interpretError : E → List Cell}
    (inventory : Inventory reserve snapshot cells observe (tailInput source checked endpoint middle limits second)
      cut platform (owns before) (storeFields.cells ++ receiptFields.cells ++ frame) interpretError)
    (observations : CutObservations W) (initialized : InitializedAt observations before inventory)
    {actions remaining : List Cell}
    (actual : Cleanup.Steps release before inventory.locals.reverse actions after remaining) :
    InitializedAt observations before inventory ∧
      Custody platform (owns after) receiptFields.cells ∧
      Custody platform (owns after) storeFields.cells ∧
      Custody platform (owns after)
        (remaining ++ cells final ++ storeFields.cells ++ receiptFields.cells ++ frame ++
          errorFootprint interpretError error) ∧
      spent after = spent before + actions.length ∧
      (∀ cell ∈ actions, ∀ token, cell.token = some token → ¬ owns after token cell.buffer.storage) ∧
      (remaining = [] ↔ actions = inventory.locals.reverse) ∧
      inventory.attempts.length + (spent after - spent before) ≤ 11 := by
  obtain ⟨retained, charged, retired, complete, bound⟩ := inventory.actual_cleanup effects actual
  have restrict {small large : List Cell} (sub : small.Sublist large)
      (custody : Custody platform (owns after) large) : Custody platform (owns after) small :=
    ⟨fun cell member => custody.valid cell (sub.subset member),
      custody.exclusive.sublist (sub.map Cell.buffer), custody.unique.sublist (sub.filterMap Cell.token)⟩
  have embed (left middle right : List Cell) : middle.Sublist (left ++ middle ++ right) := by
    simpa only [List.append_assoc] using
      (List.sublist_append_left middle right).trans (List.sublist_append_right left (middle ++ right))
  have store : storeFields.cells.Sublist
      (remaining ++ cells final ++ (storeFields.cells ++ receiptFields.cells ++ frame) ++
        errorFootprint interpretError error) := by
    simpa only [List.append_assoc] using embed (remaining ++ cells final) storeFields.cells
      (receiptFields.cells ++ frame ++ errorFootprint interpretError error)
  have receipt : receiptFields.cells.Sublist
      (remaining ++ cells final ++ (storeFields.cells ++ receiptFields.cells ++ frame) ++
        errorFootprint interpretError error) := by
    simpa only [List.append_assoc] using embed (remaining ++ cells final ++ storeFields.cells)
      receiptFields.cells (frame ++ errorFootprint interpretError error)
  exact ⟨initialized, restrict receipt retained, restrict store retained,
    by simpa [List.append_assoc] using retained, charged, retired, complete, bound⟩

/-- One closed protected-return cut: the witnessed generated tail branch and
the supplied completed cleanup share the same initialized native entry world.
Only the provider remainder, actual middle Store, exact first Receipt, enclosing
frame and interpreted error owners remain. No transient local escapes as debt. -/
theorem tail_return {R E W : Type} {reserve : desc.prepared.Reservation R E}
    {snapshot : R → Pool.Snapshot} {cells : R → List Cell}
    {observe : R → Payload → R → Native.Observation}
    (source : owned.continuation.Captured) (bit : Bool) (checked : Checked source)
    (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
    (rep : Represents receipt (.Returned endpoint))
    (before middle : desc.Store) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (initial second final : R) (error : desc.prepared.PrepareError E)
    (cut : Cut reserve (tailInput source checked endpoint middle limits second) error final)
    (firstCall : (factory reserve).invoke initial before
      (Source.primitive source.program.first bit) owner limits = ok (.Ok receipt, second, middle))
    {platform : Platform} {owns : W → Token → Backing.Storage → Prop}
    {release : W → Cell → W → Prop} {spent : W → Nat}
    (effects : Cleanup.Effects platform owns release spent)
    {entry returned : W} (storeFields : StoreFields) (receiptFields : ReceiptFields) (frame : List Cell)
    (storeFits : storeFields.Fits middle) (receiptFits : receiptFields.Fits receipt)
    (interpretError : E → List Cell)
    (inventory : Inventory reserve snapshot cells observe (tailInput source checked endpoint middle limits second)
      cut platform (owns entry) (storeFields.cells ++ receiptFields.cells ++ frame) interpretError)
    (observations : CutObservations W) (initialized : InitializedAt observations entry inventory)
    {actions : List Cell}
    (actual : Cleanup.Steps release entry inventory.locals.reverse actions returned []) :
    vave.continuation.protected.run (factory reserve) (prepare source bit) before owner limits initial =
      ok (⟨source, .Continued ⟨receipt⟩ (.Err error)⟩, middle, final) ∧
      vave.continuation.protected.Execution.retained
        (E := E) ⟨source, .Continued ⟨receipt⟩ (.Err error)⟩ = ok (some ⟨source, ⟨receipt⟩⟩) ∧
      Custody platform (owns returned)
        (cells final ++ storeFields.cells ++ receiptFields.cells ++ frame ++ errorFootprint interpretError error) ∧
      storeFields.Fits middle ∧ receiptFields.Fits receipt ∧
      actions = inventory.locals.reverse ∧
      spent returned = spent entry + inventory.locals.length ∧
      (∀ cell ∈ inventory.locals, ∀ token, cell.token = some token →
        ¬ owns returned token cell.buffer.storage) ∧
      inventory.attempts.length + (spent returned - spent entry) ≤ 11 := by
  have tailCall := cut.factory_returns
  obtain ⟨ran, _, _⟩ := tail_denied reserve source bit checked receipt endpoint rep before middle owner limits
    initial second final error (fun _ => middle) firstCall tailCall
  obtain ⟨_, _, _, retained, charged, retired, complete, bound⟩ :=
    tail_actual_cleanup effects inventory observations initialized actual
  have actions := complete.mp rfl
  refine ⟨ran, rfl, by simpa using retained, storeFits, receiptFits, actions, ?_, ?_, bound⟩
  · simpa [actions] using charged
  · intro cell member token stamped
    apply retired cell _ token stamped
    simpa [actions] using member

/-- Dropping the historical first receipt is not a protected tail-denial return. -/
theorem dropped_retained_receipt_rejected {E : Type} (source : owned.continuation.Captured)
    (receipt : desc.prepared.Receipt) (error : desc.prepared.PrepareError E) :
    vave.continuation.protected.Execution.retained
      (E := E) ⟨source, .Continued ⟨receipt⟩ (.Err error)⟩ ≠ ok none := by
  simp [vave.continuation.protected.Execution.retained]

end Minerva.Verification.Vave.ProtectedDenial

/-- info: 'Minerva.Verification.Vave.ProtectedDenial.tailInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedDenial.tailInput

/-- info: 'Minerva.Verification.Vave.ProtectedDenial.tail_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedDenial.tail_inventory

/-- info: 'Minerva.Verification.Vave.ProtectedDenial.tail_actual_cleanup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedDenial.tail_actual_cleanup

/-- info: 'Minerva.Verification.Vave.ProtectedDenial.tail_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedDenial.tail_return

/-- info: 'Minerva.Verification.Vave.ProtectedDenial.dropped_retained_receipt_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedDenial.dropped_retained_receipt_rejected

import Desc.Client.Funs
import Desc.Source

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Client

theorem primitive_eq (operation : vav_core.owned.Operation) (bit : Bool) :
    desc_client.primitive (Source.kind operation) bit =
      ok (.Ok (Source.primitive operation bit)) := by
  change desc.Program.new (Source.primitive operation bit).arity
    (Source.primitive operation bit).steps = _
  exact Source.primitive_admitted operation bit

theorem cursor_eq (outcome : desc.Outcome) :
    desc_client.cursor outcome = ok (match outcome.tag with
      | .Ok => outcome.resource.map (fun state => alloc.vec.Vec.len state.prefix)
      | .Refusal | .Fault => none) := by
  unfold desc_client.cursor
  cases outcome.tag <;> cases outcome.resource <;> rfl

theorem cursor_total (outcome : desc.Outcome) :
    ∃ result, desc_client.cursor outcome = ok result := ⟨_, cursor_eq outcome⟩

theorem cursor_success (success : RunResult.Success) :
    desc_client.cursor success.outcome = ok (some (alloc.vec.Vec.len success.claim.state.prefix)) := by
  simp only [cursor_eq, success.tag, success.resource, Option.map_some]

theorem cursor_packet (packet : Sigma Source.Cursor) :
    ∃ index, desc_client.cursor packet.1.outcome = ok (some index) ∧
      index.val = packet.2.index.val := by
  refine ⟨alloc.vec.Vec.len packet.1.claim.state.prefix, cursor_success packet.1, ?_⟩
  simpa [alloc.vec.Vec.len] using packet.2.terminal.symm

theorem cursor_stopped {outcome : desc.Outcome}
    (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault) :
    desc_client.cursor outcome = ok none := by
  rcases tag with tag | tag <;> simp only [cursor_eq, tag]

theorem cursor_missing {outcome : desc.Outcome} (resource : outcome.resource = none) :
    desc_client.cursor outcome = ok none := by
  rw [cursor_eq]
  cases outcome.tag <;> simp only [resource, Option.map_none]

theorem run_eq : desc_client.run = desc.Store.run := rfl

theorem view_eq : desc_client.view = desc.Store.view := rfl

theorem advance_eq : desc_client.advance = desc.Store.advance := rfl

theorem allocate_eq : desc_client.allocate = desc.Store.allocate := rfl

theorem close_eq : desc_client.close = desc.Store.close := rfl

theorem run_judgment {before : desc.Store} {origin : Claim} {frame : List Claim}
    (h : Owns before (origin :: frame)) (program : desc.Program) (env : Slice Bool)
    (hs : Scoped program) (hroom : StoreRunRoom before program origin.state) :
    RunJudgment program env origin frame before
      (desc_client.run before program origin.handle env) :=
  h.run_judgment program env hs hroom

theorem run_exhausted {store : desc.Store} {handle : desc.Handle} {state : desc.State}
    {program : desc.Program} {env : Slice Bool}
    (hv : desc_client.view store handle = ok (.Ok state))
    (hlen : env.val.length = program.arity.val) (hmax : handle.lease.val = U64.max) :
    desc_client.run store program handle env = ok (.Err .Exhausted, store) :=
  Desc.run_exhausted hv hlen hmax

end Desc.Client

/-- info: 'Desc.Client.primitive_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.primitive_eq

/-- info: 'Desc.Client.cursor_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.cursor_eq

/-- info: 'Desc.Client.cursor_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.cursor_total

/-- info: 'Desc.Client.cursor_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.cursor_success

/-- info: 'Desc.Client.cursor_packet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.cursor_packet

/-- info: 'Desc.Client.cursor_stopped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.cursor_stopped

/-- info: 'Desc.Client.cursor_missing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.cursor_missing

/-- info: 'Desc.Client.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.run_eq

/-- info: 'Desc.Client.view_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.view_eq

/-- info: 'Desc.Client.advance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.advance_eq

/-- info: 'Desc.Client.allocate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.allocate_eq

/-- info: 'Desc.Client.close_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.close_eq

/-- info: 'Desc.Client.run_judgment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.run_judgment

/-- info: 'Desc.Client.run_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Client.run_exhausted

import DependentPayload.Writer.Types
import DependentPayload.PublicController.Types

/-! The replay checks complete declaration bodies and Rust provenance before
sharing these exact canonical carriers. Rust opacity of the consumer's held
grant is separate from the generated functional carrier. -/

namespace dependent_writer

namespace protocol
abbrev Slot := issy_lifecycle.protocol.Slot
@[match_pattern] abbrev Slot.Free := issy_lifecycle.protocol.Slot.Free
@[match_pattern] abbrev Slot.Active := issy_lifecycle.protocol.Slot.Active
@[match_pattern] abbrev Slot.Retiring := issy_lifecycle.protocol.Slot.Retiring
@[match_pattern] abbrev Slot.Exhausted := issy_lifecycle.protocol.Slot.Exhausted
abbrev Decision := issy_lifecycle.protocol.Decision
@[match_pattern] abbrev Decision.Stale := issy_lifecycle.protocol.Decision.Stale
@[match_pattern] abbrev Decision.NeedsOwner := issy_lifecycle.protocol.Decision.NeedsOwner
@[match_pattern] abbrev Decision.Ready := issy_lifecycle.protocol.Decision.Ready
abbrev Event := issy_lifecycle.protocol.Event
abbrev Pending := issy_lifecycle.protocol.Pending
@[match_pattern] abbrev Pending.Empty := issy_lifecycle.protocol.Pending.Empty
@[match_pattern] abbrev Pending.DiscardedStale := issy_lifecycle.protocol.Pending.DiscardedStale
@[match_pattern] abbrev Pending.NeedsOwner := issy_lifecycle.protocol.Pending.NeedsOwner
end protocol

namespace public_controller
abbrev Control := _root_.public_controller.Control
@[match_pattern] abbrev Control.Empty := _root_.public_controller.Control.Empty
@[match_pattern] abbrev Control.Only0 := _root_.public_controller.Control.Only0
@[match_pattern] abbrev Control.Only1 := _root_.public_controller.Control.Only1
@[match_pattern] abbrev Control.Both01 := _root_.public_controller.Control.Both01
@[match_pattern] abbrev Control.Both10 := _root_.public_controller.Control.Both10

abbrev Store := _root_.public_controller.Store
@[match_pattern] abbrev Store.Empty := _root_.public_controller.Store.Empty
@[match_pattern] abbrev Store.Only0 := _root_.public_controller.Store.Only0
@[match_pattern] abbrev Store.Only1 := _root_.public_controller.Store.Only1
@[match_pattern] abbrev Store.Both01 := _root_.public_controller.Store.Both01
@[match_pattern] abbrev Store.Both10 := _root_.public_controller.Store.Both10

abbrev Request := _root_.public_controller.Request
@[match_pattern] abbrev Request.Return := _root_.public_controller.Request.Return
@[match_pattern] abbrev Request.Maintain := _root_.public_controller.Request.Maintain
@[match_pattern] abbrev Request.RetireOldest := _root_.public_controller.Request.RetireOldest
@[match_pattern] abbrev Request.Use := _root_.public_controller.Request.Use

abbrev ReturnView := _root_.public_controller.ReturnView
@[match_pattern] abbrev ReturnView.Empty := _root_.public_controller.ReturnView.Empty
@[match_pattern] abbrev ReturnView.Only0 := _root_.public_controller.ReturnView.Only0
@[match_pattern] abbrev ReturnView.Only1 := _root_.public_controller.ReturnView.Only1

abbrev RetireView := _root_.public_controller.RetireView
@[match_pattern] abbrev RetireView.Only0 := _root_.public_controller.RetireView.Only0
@[match_pattern] abbrev RetireView.Only1 := _root_.public_controller.RetireView.Only1
@[match_pattern] abbrev RetireView.Both01 := _root_.public_controller.RetireView.Both01
@[match_pattern] abbrev RetireView.Both10 := _root_.public_controller.RetireView.Both10

abbrev Query := _root_.public_controller.Query
@[match_pattern] abbrev Query.Miss := _root_.public_controller.Query.Miss
@[match_pattern] abbrev Query.Slot0 := _root_.public_controller.Query.Slot0
@[match_pattern] abbrev Query.Slot1 := _root_.public_controller.Query.Slot1

abbrev UseView := _root_.public_controller.UseView
@[match_pattern] abbrev UseView.Empty := _root_.public_controller.UseView.Empty
@[match_pattern] abbrev UseView.Only0 := _root_.public_controller.UseView.Only0
@[match_pattern] abbrev UseView.Only1 := _root_.public_controller.UseView.Only1
@[match_pattern] abbrev UseView.Both01 := _root_.public_controller.UseView.Both01
@[match_pattern] abbrev UseView.Both10 := _root_.public_controller.UseView.Both10

abbrev Boundary := _root_.public_controller.Boundary
@[match_pattern] abbrev Boundary.Returning := _root_.public_controller.Boundary.Returning
@[match_pattern] abbrev Boundary.Maintaining := _root_.public_controller.Boundary.Maintaining
@[match_pattern] abbrev Boundary.Retiring := _root_.public_controller.Boundary.Retiring
@[match_pattern] abbrev Boundary.Using := _root_.public_controller.Boundary.Using

abbrev ReplyCode := _root_.public_controller.ReplyCode
@[match_pattern] abbrev ReplyCode.Keep0 := _root_.public_controller.ReplyCode.Keep0
@[match_pattern] abbrev ReplyCode.Keep1 := _root_.public_controller.ReplyCode.Keep1
@[match_pattern] abbrev ReplyCode.Tick := _root_.public_controller.ReplyCode.Tick
@[match_pattern] abbrev ReplyCode.Drop0 := _root_.public_controller.ReplyCode.Drop0
@[match_pattern] abbrev ReplyCode.Drop1 := _root_.public_controller.ReplyCode.Drop1
@[match_pattern] abbrev ReplyCode.Enter0 := _root_.public_controller.ReplyCode.Enter0
@[match_pattern] abbrev ReplyCode.Enter1 := _root_.public_controller.ReplyCode.Enter1
@[match_pattern] abbrev ReplyCode.Unavailable := _root_.public_controller.ReplyCode.Unavailable
end public_controller

end dependent_writer

/-- info: 'dependent_writer.protocol.Slot' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.protocol.Slot

/-- info: 'dependent_writer.protocol.Decision' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.protocol.Decision

/-- info: 'dependent_writer.protocol.Event' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.protocol.Event

/-- info: 'dependent_writer.protocol.Pending' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.protocol.Pending

/-- info: 'dependent_writer.public_controller.Control' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.public_controller.Control

/-- info: 'dependent_writer.public_controller.Store' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.public_controller.Store

/-- info: 'dependent_writer.public_controller.Request' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.public_controller.Request

/-- info: 'dependent_writer.public_controller.ReturnView' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.public_controller.ReturnView

/-- info: 'dependent_writer.public_controller.RetireView' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.public_controller.RetireView

/-- info: 'dependent_writer.public_controller.Query' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.public_controller.Query

/-- info: 'dependent_writer.public_controller.UseView' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.public_controller.UseView

/-- info: 'dependent_writer.public_controller.Boundary' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.public_controller.Boundary

/-- info: 'dependent_writer.public_controller.ReplyCode' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.public_controller.ReplyCode

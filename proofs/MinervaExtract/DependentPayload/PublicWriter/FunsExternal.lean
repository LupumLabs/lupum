import DependentPayload.Writer.Funs
import DependentPayload.PublicController.Funs
import Issy.Lifecycle.Funs

/-! Every opaque source call resolves to its existing canonical generated body.
Queue removal certifies the modeled acquisition only; it does not manufacture
any stronger native permission or replace the consuming writer callbacks. -/

namespace dependent_writer

abbrev protocol.dispatch := issy_lifecycle.protocol.dispatch
abbrev protocol.retire := issy_lifecycle.protocol.retire
abbrev protocol.take := issy_lifecycle.protocol.take
abbrev public_controller.observe := _root_.public_controller.observe
abbrev public_controller.choose := _root_.public_controller.choose
abbrev public_controller.next_control := _root_.public_controller.next_control

end dependent_writer

/-- info: 'dependent_writer.protocol.dispatch' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.protocol.dispatch

/-- info: 'dependent_writer.protocol.retire' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.protocol.retire

/-- info: 'dependent_writer.protocol.take' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.protocol.take

/-- info: 'dependent_writer.public_controller.observe' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.public_controller.observe

/-- info: 'dependent_writer.public_controller.choose' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.public_controller.choose

/-- info: 'dependent_writer.public_controller.next_control' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.public_controller.next_control

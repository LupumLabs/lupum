import DependentPayload.Dispatcher.Types

/-! Canonical carriers; external templates are checked snapshots, never Lean inputs. -/

namespace dependent_sequential

abbrev dispatcher.core.Term := vav_core.core.Term
@[match_pattern] abbrev dispatcher.core.Term.Literal := vav_core.core.Term.Literal
@[match_pattern] abbrev dispatcher.core.Term.Parameter := vav_core.core.Term.Parameter
@[match_pattern] abbrev dispatcher.core.Term.Choose := vav_core.core.Term.Choose
abbrev dispatcher.collection.Input := dependent_payload.collection.Input
@[match_pattern] abbrev dispatcher.collection.Input.Zero := dependent_payload.collection.Input.Zero
@[match_pattern] abbrev dispatcher.collection.Input.One := dependent_payload.collection.Input.One
@[match_pattern] abbrev dispatcher.collection.Input.Two := dependent_payload.collection.Input.Two
abbrev dispatcher.collection.Trit := dependent_payload.collection.Trit
@[match_pattern] abbrev dispatcher.collection.Trit.Zero := dependent_payload.collection.Trit.Zero
@[match_pattern] abbrev dispatcher.collection.Trit.One := dependent_payload.collection.Trit.One
@[match_pattern] abbrev dispatcher.collection.Trit.Two := dependent_payload.collection.Trit.Two
abbrev dispatcher.collection.Payload := dependent_payload.collection.Payload
@[match_pattern] abbrev dispatcher.collection.Payload.Zero := dependent_payload.collection.Payload.Zero
@[match_pattern] abbrev dispatcher.collection.Payload.One := dependent_payload.collection.Payload.One
@[match_pattern] abbrev dispatcher.collection.Payload.Two := dependent_payload.collection.Payload.Two
abbrev dispatcher.collection.Collection := dependent_payload.collection.Collection
abbrev continuation.Quart := dependent_payload.continuation.Quart
@[match_pattern] abbrev continuation.Quart.Zero := dependent_payload.continuation.Quart.Zero
@[match_pattern] abbrev continuation.Quart.One := dependent_payload.continuation.Quart.One
@[match_pattern] abbrev continuation.Quart.Two := dependent_payload.continuation.Quart.Two
@[match_pattern] abbrev continuation.Quart.Three := dependent_payload.continuation.Quart.Three
abbrev continuation.Advanced := dependent_payload.continuation.Advanced
@[match_pattern] abbrev continuation.Advanced.Zero := dependent_payload.continuation.Advanced.Zero
@[match_pattern] abbrev continuation.Advanced.One := dependent_payload.continuation.Advanced.One
@[match_pattern] abbrev continuation.Advanced.Two := dependent_payload.continuation.Advanced.Two
abbrev continuation.Selection := dependent_payload.continuation.Selection
abbrev continuation.Completion := dependent_payload.continuation.Completion
abbrev continuation.Error := dependent_payload.continuation.Error
abbrev dispatcher.AdmissionError := dependent_dispatcher.AdmissionError
@[match_pattern] abbrev dispatcher.AdmissionError.Work := dependent_dispatcher.AdmissionError.Work
@[match_pattern] abbrev dispatcher.AdmissionError.Depth := dependent_dispatcher.AdmissionError.Depth
@[match_pattern] abbrev dispatcher.AdmissionError.Parameter := dependent_dispatcher.AdmissionError.Parameter

end dependent_sequential

/-- info: 'dependent_sequential.dispatcher.core.Term' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_sequential.dispatcher.core.Term

/-- info: 'dependent_sequential.dispatcher.collection.Input' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_sequential.dispatcher.collection.Input

/-- info: 'dependent_sequential.dispatcher.collection.Trit' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_sequential.dispatcher.collection.Trit

/-- info: 'dependent_sequential.dispatcher.collection.Payload' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_sequential.dispatcher.collection.Payload

/-- info: 'dependent_sequential.dispatcher.collection.Collection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms dependent_sequential.dispatcher.collection.Collection

/-- info: 'dependent_sequential.continuation.Quart' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_sequential.continuation.Quart

/-- info: 'dependent_sequential.continuation.Advanced' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_sequential.continuation.Advanced

/-- info: 'dependent_sequential.continuation.Selection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms dependent_sequential.continuation.Selection

/-- info: 'dependent_sequential.continuation.Completion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms dependent_sequential.continuation.Completion

/-- info: 'dependent_sequential.continuation.Error' depends on axioms: [propext] -/
#guard_msgs in
#print axioms dependent_sequential.continuation.Error

/-- info: 'dependent_sequential.dispatcher.AdmissionError' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_sequential.dispatcher.AdmissionError

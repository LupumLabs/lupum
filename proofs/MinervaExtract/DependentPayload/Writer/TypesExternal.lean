import DependentPayload.Types
import Issy.Lifecycle.Runtime

/-! Checked extraction roots reuse the existing producer and writer carriers. -/

namespace dependent_writer

abbrev core.marker.PhantomData := issy_lifecycle.core.marker.PhantomData
abbrev runtime.Retiring := issy_lifecycle.runtime.Retiring

abbrev collection.Input := dependent_payload.collection.Input
@[match_pattern] abbrev collection.Input.Zero := dependent_payload.collection.Input.Zero
@[match_pattern] abbrev collection.Input.One := dependent_payload.collection.Input.One
@[match_pattern] abbrev collection.Input.Two := dependent_payload.collection.Input.Two
abbrev collection.Trit := dependent_payload.collection.Trit
@[match_pattern] abbrev collection.Trit.Zero := dependent_payload.collection.Trit.Zero
@[match_pattern] abbrev collection.Trit.One := dependent_payload.collection.Trit.One
@[match_pattern] abbrev collection.Trit.Two := dependent_payload.collection.Trit.Two
abbrev collection.Payload := dependent_payload.collection.Payload
@[match_pattern] abbrev collection.Payload.Zero := dependent_payload.collection.Payload.Zero
@[match_pattern] abbrev collection.Payload.One := dependent_payload.collection.Payload.One
@[match_pattern] abbrev collection.Payload.Two := dependent_payload.collection.Payload.Two
abbrev collection.Refusal := dependent_payload.collection.Refusal
@[match_pattern] abbrev collection.Refusal.Capacity := dependent_payload.collection.Refusal.Capacity
@[match_pattern] abbrev collection.Refusal.Work := dependent_payload.collection.Refusal.Work
abbrev collection.Collection := dependent_payload.collection.Collection
abbrev continuation.Quart := dependent_payload.continuation.Quart
@[match_pattern] abbrev continuation.Quart.Zero := dependent_payload.continuation.Quart.Zero
@[match_pattern] abbrev continuation.Quart.One := dependent_payload.continuation.Quart.One
@[match_pattern] abbrev continuation.Quart.Two := dependent_payload.continuation.Quart.Two
@[match_pattern] abbrev continuation.Quart.Three := dependent_payload.continuation.Quart.Three
abbrev continuation.Advanced := dependent_payload.continuation.Advanced
@[match_pattern] abbrev continuation.Advanced.Zero := dependent_payload.continuation.Advanced.Zero
@[match_pattern] abbrev continuation.Advanced.One := dependent_payload.continuation.Advanced.One
@[match_pattern] abbrev continuation.Advanced.Two := dependent_payload.continuation.Advanced.Two
abbrev continuation.Completion := dependent_payload.continuation.Completion
abbrev continuation.Error := dependent_payload.continuation.Error
@[match_pattern] abbrev continuation.Error.Collection := dependent_payload.continuation.Error.Collection
@[match_pattern] abbrev continuation.Error.Selection := dependent_payload.continuation.Error.Selection
@[match_pattern] abbrev continuation.Error.Tail := dependent_payload.continuation.Error.Tail
abbrev release.Quarantined := issy_lifecycle.release.Quarantined
abbrev release.Attempt := issy_lifecycle.release.Attempt
@[match_pattern] abbrev release.Attempt.Released {X : Type} := issy_lifecycle.release.Attempt.Released (X := X)
@[match_pattern] abbrev release.Attempt.Retryable {X : Type} := issy_lifecycle.release.Attempt.Retryable (X := X)
@[match_pattern] abbrev release.Attempt.Uncertain {X : Type} := issy_lifecycle.release.Attempt.Uncertain (X := X)
abbrev release.borrowed.ReleaseResource := issy_lifecycle.release.borrowed.ReleaseResource
abbrev release.borrowed.Borrowed := issy_lifecycle.release.borrowed.Borrowed
abbrev release.borrowed.field.WriteOnce := issy_lifecycle.release.borrowed.field.WriteOnce
@[match_pattern] abbrev release.borrowed.field.WriteOnce.Pending := issy_lifecycle.release.borrowed.field.WriteOnce.Pending
@[match_pattern] abbrev release.borrowed.field.WriteOnce.Ready := issy_lifecycle.release.borrowed.field.WriteOnce.Ready

end dependent_writer

/-- info: 'dependent_writer.core.marker.PhantomData' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.core.marker.PhantomData

/-- info: 'dependent_writer.runtime.Retiring' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.runtime.Retiring

/-- info: 'dependent_writer.collection.Input' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.collection.Input

/-- info: 'dependent_writer.collection.Trit' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.collection.Trit

/-- info: 'dependent_writer.collection.Payload' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.collection.Payload

/-- info: 'dependent_writer.collection.Refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.collection.Refusal

/-- info: 'dependent_writer.collection.Collection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms dependent_writer.collection.Collection

/-- info: 'dependent_writer.continuation.Quart' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.continuation.Quart

/-- info: 'dependent_writer.continuation.Advanced' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.continuation.Advanced

/-- info: 'dependent_writer.continuation.Completion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms dependent_writer.continuation.Completion

/-- info: 'dependent_writer.continuation.Error' depends on axioms: [propext] -/
#guard_msgs in
#print axioms dependent_writer.continuation.Error

/-- info: 'dependent_writer.release.Quarantined' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.release.Quarantined

/-- info: 'dependent_writer.release.Attempt' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.release.Attempt

/-- info: 'dependent_writer.release.borrowed.ReleaseResource' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.release.borrowed.ReleaseResource

/-- info: 'dependent_writer.release.borrowed.Borrowed' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.release.borrowed.Borrowed

/-- info: 'dependent_writer.release.borrowed.field.WriteOnce' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_writer.release.borrowed.field.WriteOnce

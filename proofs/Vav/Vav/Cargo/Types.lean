import Vav.Types

/-! Cargo spellings preserve the canonical extracted type identity. -/

namespace vav.vector

abbrev CapturedView := vav_core.vector.CapturedView
abbrev ViewApplication := vav_core.vector.ViewApplication

end vav.vector

namespace vav.owned

abbrev Program := vav_core.owned.Program
abbrev Operation := vav_core.owned.Operation
abbrev Pure := vav_core.owned.Pure
abbrev Body := vav_core.owned.Body

@[match_pattern] abbrev Operation.Append := vav_core.owned.Operation.Append
@[match_pattern] abbrev Operation.RefuseAfterAppend := vav_core.owned.Operation.RefuseAfterAppend
@[match_pattern] abbrev Operation.FaultAfterAppend := vav_core.owned.Operation.FaultAfterAppend
@[match_pattern] abbrev Pure.Constant := vav_core.owned.Pure.Constant
@[match_pattern] abbrev Pure.Parameter := vav_core.owned.Pure.Parameter
@[match_pattern] abbrev Body.Pure := vav_core.owned.Body.Pure
@[match_pattern] abbrev Body.CursorParity := vav_core.owned.Body.CursorParity

end vav.owned

/-- info: 'vav.owned.Program' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Program

/-- info: 'vav.owned.Operation' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Operation

/-- info: 'vav.owned.Pure' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Pure

/-- info: 'vav.owned.Body' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Body

/-- info: 'vav.owned.Operation.Append' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Operation.Append

/-- info: 'vav.owned.Operation.RefuseAfterAppend' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Operation.RefuseAfterAppend

/-- info: 'vav.owned.Operation.FaultAfterAppend' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Operation.FaultAfterAppend

/-- info: 'vav.owned.Pure.Constant' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Pure.Constant

/-- info: 'vav.owned.Pure.Parameter' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Pure.Parameter

/-- info: 'vav.owned.Body.Pure' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Body.Pure

/-- info: 'vav.owned.Body.CursorParity' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Body.CursorParity

namespace vav.record

abbrev Program := vav_core.record.Program
abbrev Record := vav_core.record.Record
abbrev Error := vav_core.record.Error

@[match_pattern] abbrev Error.Arity := vav_core.record.Error.Arity
@[match_pattern] abbrev Error.Scope := vav_core.record.Error.Scope
@[match_pattern] abbrev Error.Overflow := vav_core.record.Error.Overflow
@[match_pattern] abbrev Error.Nodes := vav_core.record.Error.Nodes
@[match_pattern] abbrev Error.Depth := vav_core.record.Error.Depth
@[match_pattern] abbrev Error.Captures := vav_core.record.Error.Captures

end vav.record

/-- info: 'vav.record.Program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.record.Program

/-- info: 'vav.record.Record' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.record.Record

/-- info: 'vav.record.Error' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.record.Error

/-- info: 'vav.record.Error.Arity' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.record.Error.Arity

/-- info: 'vav.record.Error.Scope' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.record.Error.Scope

/-- info: 'vav.record.Error.Overflow' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.record.Error.Overflow

/-- info: 'vav.record.Error.Nodes' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.record.Error.Nodes

/-- info: 'vav.record.Error.Depth' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.record.Error.Depth

/-- info: 'vav.record.Error.Captures' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.record.Error.Captures

namespace vav.owned.continuation

abbrev Program := vav_core.owned.continuation.Program
abbrev Captured := vav_core.owned.continuation.Captured
abbrev Error := vav_core.owned.continuation.Error

@[match_pattern] abbrev Error.Parameter := vav_core.owned.continuation.Error.Parameter
@[match_pattern] abbrev Error.Captures := vav_core.owned.continuation.Error.Captures

end vav.owned.continuation

/-- info: 'vav.owned.continuation.Program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.owned.continuation.Program

/-- info: 'vav.owned.continuation.Captured' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.continuation.Captured

namespace vav.boolean.encoding

abbrev Quotation := vav_core.encoding.Quotation

end vav.boolean.encoding

namespace vav.record.continuation

abbrev Continuation := vav_core.record.continuation.Continuation
abbrev ScopeError := vav_core.record.continuation.ScopeError

end vav.record.continuation

/-- info: 'vav.owned.continuation.Error' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.continuation.Error

/-- info: 'vav.owned.continuation.Error.Parameter' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.continuation.Error.Parameter

/-- info: 'vav.owned.continuation.Error.Captures' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.continuation.Error.Captures

/-- info: 'vav.boolean.encoding.Quotation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.boolean.encoding.Quotation

/-- info: 'vav.record.continuation.Continuation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.record.continuation.Continuation

/-- info: 'vav.record.continuation.ScopeError' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.record.continuation.ScopeError

/-- info: 'vav.vector.CapturedView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.vector.CapturedView

/-- info: 'vav.vector.ViewApplication' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.vector.ViewApplication

namespace vav.owned.continuation

abbrev TailView := vav_core.owned.continuation.TailView

end vav.owned.continuation

namespace vav.owned.sequence

abbrev First := vav_core.owned.sequence.First
abbrev Tail := vav_core.owned.sequence.Tail
abbrev Source := vav_core.owned.sequence.Source
abbrev AdmissionError := vav_core.owned.sequence.AdmissionError
abbrev AdmissionFailure := vav_core.owned.sequence.AdmissionFailure
abbrev Program := vav_core.owned.sequence.Program
abbrev Captured := vav_core.owned.sequence.Captured
abbrev CaptureError := vav_core.owned.sequence.CaptureError
abbrev CaptureFailure := vav_core.owned.sequence.CaptureFailure

end vav.owned.sequence

/-- info: 'vav.owned.continuation.TailView' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.owned.continuation.TailView

/-- info: 'vav.owned.sequence.First' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.sequence.First

/-- info: 'vav.owned.sequence.Tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.owned.sequence.Tail

/-- info: 'vav.owned.sequence.Source' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.owned.sequence.Source

/-- info: 'vav.owned.sequence.AdmissionError' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.sequence.AdmissionError

/-- info: 'vav.owned.sequence.AdmissionFailure' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.sequence.AdmissionFailure

/-- info: 'vav.owned.sequence.Program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.owned.sequence.Program

/-- info: 'vav.owned.sequence.Captured' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.owned.sequence.Captured

/-- info: 'vav.owned.sequence.CaptureError' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.sequence.CaptureError

/-- info: 'vav.owned.sequence.CaptureFailure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.owned.sequence.CaptureFailure

namespace vav.finite

abbrev Code := vav_core.finite.Code
abbrev Value := vav_core.finite.Value
abbrev Error := vav_core.finite.Error
abbrev Normal := vav_core.finite.Normal

end vav.finite

namespace vav.sequence_family

abbrev Family := vav_core.sequence_family.Family
abbrev Refusal := vav_core.sequence_family.Refusal

end vav.sequence_family

/-- info: 'vav.finite.Code' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.finite.Code

/-- info: 'vav.finite.Value' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.finite.Value

/-- info: 'vav.finite.Error' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.finite.Error

/-- info: 'vav.finite.Normal' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.finite.Normal

/-- info: 'vav.sequence_family.Family' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.sequence_family.Family

/-- info: 'vav.sequence_family.Refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.sequence_family.Refusal

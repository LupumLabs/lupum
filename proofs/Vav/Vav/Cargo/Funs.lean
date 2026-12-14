import Vav.Cargo.Types
import Vav.Funs

namespace vav.vector

abbrev CapturedView.apply := vav_core.vector.CapturedView.apply
abbrev ViewApplication.impl.index := vav_core.vector.ViewApplication.impl.index
abbrev ViewApplication.impl.value := vav_core.vector.ViewApplication.impl.value

end vav.vector

namespace vav.owned.Program

abbrev arity := vav_core.owned.Program.impl.arity
abbrev first := vav_core.owned.Program.impl.first
abbrev «then» := vav_core.owned.Program.impl.«then»

end vav.owned.Program

/-- info: 'vav.owned.Program.arity' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Program.arity

/-- info: 'vav.owned.Program.first' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Program.first

/-- info: 'vav.owned.Program.then' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Program.«then»

namespace vav.record.Program

abbrev bind {W : Type} := vav_core.record.Program.bind (W := W)

end vav.record.Program

/-- info: 'vav.record.Program.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.record.Program.bind

namespace vav.owned.continuation

abbrev Program.new := vav_core.owned.continuation.Program.new
abbrev Program.capture := vav_core.owned.continuation.Program.capture
abbrev Captured.first := vav_core.owned.continuation.Captured.first
abbrev Captured.program := vav_core.owned.continuation.Captured.impl.program
abbrev Program.«then» := vav_core.owned.continuation.Program.impl.then
abbrev Captured.bind {W : Type} := vav_core.owned.continuation.Captured.bind (W := W)
abbrev Captured.select {W : Type} := vav_core.owned.continuation.Captured.select (W := W)

end vav.owned.continuation

namespace vav.record.continuation

abbrev Continuation.new := vav_core.record.continuation.Continuation.new

end vav.record.continuation

/-- info: 'vav.owned.continuation.Captured.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.owned.continuation.Captured.first

/-- info: 'vav.owned.continuation.Captured.program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.owned.continuation.Captured.program

/-- info: 'vav.owned.continuation.Program.then' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.owned.continuation.Program.then

/-- info: 'vav.owned.continuation.Captured.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.owned.continuation.Captured.bind

/-- info: 'vav.owned.continuation.Captured.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.owned.continuation.Captured.select

/-- info: 'vav.owned.continuation.Program.new' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.owned.continuation.Program.new

/-- info: 'vav.owned.continuation.Program.capture' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms vav.owned.continuation.Program.capture

/-- info: 'vav.record.continuation.Continuation.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.record.continuation.Continuation.new

/-- info: 'vav.vector.CapturedView.apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.vector.CapturedView.apply

/-- info: 'vav.vector.ViewApplication.impl.index' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.vector.ViewApplication.impl.index

/-- info: 'vav.vector.ViewApplication.impl.value' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.vector.ViewApplication.impl.value

namespace vav.owned.continuation

abbrev TailView.bind {W : Type} := vav_core.owned.continuation.TailView.bind (W := W)
abbrev TailView.select {W : Type} := vav_core.owned.continuation.TailView.select (W := W)

end vav.owned.continuation

namespace vav.owned.sequence

abbrev Tail.impl.operation := vav_core.owned.sequence.Tail.impl.operation
abbrev Program.admit := vav_core.owned.sequence.Program.admit
abbrev Program.capture := vav_core.owned.sequence.Program.capture
abbrev Program.impl.source := vav_core.owned.sequence.Program.impl.source
abbrev Program.invocations := vav_core.owned.sequence.Program.invocations
abbrev Captured.impl.program := vav_core.owned.sequence.Captured.impl.program
abbrev Captured.first := vav_core.owned.sequence.Captured.first
abbrev Captured.tail := vav_core.owned.sequence.Captured.tail

end vav.owned.sequence

/-- info: 'vav.owned.continuation.TailView.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.owned.continuation.TailView.bind

/-- info: 'vav.owned.continuation.TailView.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.owned.continuation.TailView.select

/-- info: 'vav.owned.sequence.Tail.impl.operation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.owned.sequence.Tail.impl.operation

/-- info: 'vav.owned.sequence.Program.admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.owned.sequence.Program.admit

/-- info: 'vav.owned.sequence.Program.capture' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms vav.owned.sequence.Program.capture

/-- info: 'vav.owned.sequence.Program.impl.source' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.owned.sequence.Program.impl.source

/-- info: 'vav.owned.sequence.Program.invocations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.owned.sequence.Program.invocations

/-- info: 'vav.owned.sequence.Captured.impl.program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.owned.sequence.Captured.impl.program

/-- info: 'vav.owned.sequence.Captured.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.owned.sequence.Captured.first

/-- info: 'vav.owned.sequence.Captured.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.owned.sequence.Captured.tail

namespace vav.sequence_family

abbrev Family.new := vav_core.sequence_family.Family.new
abbrev Family.rows := vav_core.sequence_family.Family.rows
abbrev Family.code := vav_core.sequence_family.Family.code
abbrev Family.impl.source := vav_core.sequence_family.Family.impl.source

end vav.sequence_family

namespace vav.finite

abbrev Code.normalize := vav_core.finite.Code.normalize
abbrev Code.decode := vav_core.finite.Code.decode

end vav.finite

/-- info: 'vav.sequence_family.Family.new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.sequence_family.Family.new

/-- info: 'vav.sequence_family.Family.rows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.sequence_family.Family.rows

/-- info: 'vav.sequence_family.Family.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.sequence_family.Family.code

/-- info: 'vav.sequence_family.Family.impl.source' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vav.sequence_family.Family.impl.source

/-- info: 'vav.finite.Code.normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.finite.Code.normalize

/-- info: 'vav.finite.Code.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vav.finite.Code.decode

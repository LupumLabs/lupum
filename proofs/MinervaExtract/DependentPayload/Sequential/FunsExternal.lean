import DependentPayload.Dispatcher.Funs

/-! Reuse the exact generated implementations across extraction roots. -/

namespace dependent_sequential

abbrev dispatcher.core.evaluate := vav_core.core.evaluate
abbrev dispatcher.enter := dependent_dispatcher.enter
abbrev dispatcher.guard := dependent_dispatcher.guard
abbrev continuation.collect := dependent_payload.continuation.collect
abbrev continuation.select := dependent_payload.continuation.select
abbrev continuation.Selection.finish := dependent_payload.continuation.Selection.finish

end dependent_sequential

/-- info: 'dependent_sequential.dispatcher.core.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dependent_sequential.dispatcher.core.evaluate

/-- info: 'dependent_sequential.dispatcher.enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dependent_sequential.dispatcher.enter

/-- info: 'dependent_sequential.dispatcher.guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dependent_sequential.dispatcher.guard

/-- info: 'dependent_sequential.continuation.collect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dependent_sequential.continuation.collect

/-- info: 'dependent_sequential.continuation.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dependent_sequential.continuation.select

/-- info: 'dependent_sequential.continuation.Selection.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dependent_sequential.continuation.Selection.finish

import DependentPayload.Dispatcher.Types
import DependentPayload.Funs
import Vav.Funs

/-! Dependency calls are canonical definitions, not external-model axioms. -/

namespace dependent_dispatcher

abbrev core.evaluate := vav_core.core.evaluate
abbrev collection.collect := dependent_payload.collection.collect

end dependent_dispatcher

/-- info: 'dependent_dispatcher.core.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dependent_dispatcher.core.evaluate

/-- info: 'dependent_dispatcher.collection.collect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dependent_dispatcher.collection.collect

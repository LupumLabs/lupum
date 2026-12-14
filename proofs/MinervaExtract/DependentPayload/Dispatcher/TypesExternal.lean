import DependentPayload.Types
import Vav.Types

/-! Canonical carriers for the separately extracted dispatcher. -/

namespace dependent_dispatcher

abbrev collection.Input := dependent_payload.collection.Input
abbrev collection.Collection := dependent_payload.collection.Collection
abbrev collection.Refusal := dependent_payload.collection.Refusal
abbrev core.Term := vav_core.core.Term

@[match_pattern] abbrev core.Term.Literal := vav_core.core.Term.Literal
@[match_pattern] abbrev core.Term.Parameter := vav_core.core.Term.Parameter
@[match_pattern] abbrev core.Term.Choose := vav_core.core.Term.Choose

end dependent_dispatcher

/-- info: 'dependent_dispatcher.collection.Input' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_dispatcher.collection.Input

/-- info: 'dependent_dispatcher.collection.Collection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms dependent_dispatcher.collection.Collection

/-- info: 'dependent_dispatcher.collection.Refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_dispatcher.collection.Refusal

/-- info: 'dependent_dispatcher.core.Term' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_dispatcher.core.Term

/-- info: 'dependent_dispatcher.core.Term.Literal' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_dispatcher.core.Term.Literal

/-- info: 'dependent_dispatcher.core.Term.Parameter' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_dispatcher.core.Term.Parameter

/-- info: 'dependent_dispatcher.core.Term.Choose' does not depend on any axioms -/
#guard_msgs in
#print axioms dependent_dispatcher.core.Term.Choose

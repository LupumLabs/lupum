import Vav.Cargo.Types

/-! Exact Cargo aliases for the existing Cartesian substitution error boundary. -/
namespace vav.owned
abbrev ReindexError := vav_core.owned.ReindexError
@[match_pattern] abbrev ReindexError.SourceArity := vav_core.owned.ReindexError.SourceArity
@[match_pattern] abbrev ReindexError.TargetArity := vav_core.owned.ReindexError.TargetArity
@[match_pattern] abbrev ReindexError.Parameter := vav_core.owned.ReindexError.Parameter
end vav.owned

/-- info: 'vav.owned.ReindexError' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.ReindexError

/-- info: 'vav.owned.ReindexError.SourceArity' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.ReindexError.SourceArity

/-- info: 'vav.owned.ReindexError.TargetArity' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.ReindexError.TargetArity

/-- info: 'vav.owned.ReindexError.Parameter' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.ReindexError.Parameter

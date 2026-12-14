import Vav.Cargo.Types

/-! Complete declarations are compared before this admission-only boundary reuses them. -/

namespace vav.owned

abbrev Owner := vav_core.owned.Owner
abbrev Argument := vav_core.owned.Argument
abbrev Invocation := vav_core.owned.Invocation
abbrev Source := vav_core.owned.Source
abbrev Site := vav_core.owned.Site
abbrev Error := vav_core.owned.Error

@[match_pattern] abbrev Owner.Input := vav_core.owned.Owner.Input
@[match_pattern] abbrev Owner.AfterFirst := vav_core.owned.Owner.AfterFirst
@[match_pattern] abbrev Owner.AfterSecond := vav_core.owned.Owner.AfterSecond
@[match_pattern] abbrev Argument.Constant := vav_core.owned.Argument.Constant
@[match_pattern] abbrev Argument.Parameter := vav_core.owned.Argument.Parameter
@[match_pattern] abbrev Argument.CursorParity := vav_core.owned.Argument.CursorParity
@[match_pattern] abbrev Site.First := vav_core.owned.Site.First
@[match_pattern] abbrev Site.Then := vav_core.owned.Site.Then
@[match_pattern] abbrev Site.Return := vav_core.owned.Site.Return
@[match_pattern] abbrev Error.Arity := vav_core.owned.Error.Arity
@[match_pattern] abbrev Error.Owner := vav_core.owned.Error.Owner
@[match_pattern] abbrev Error.Parameter := vav_core.owned.Error.Parameter
@[match_pattern] abbrev Error.Support := vav_core.owned.Error.Support

end vav.owned

/-- info: 'vav.owned.Owner' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Owner

/-- info: 'vav.owned.Argument' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Argument

/-- info: 'vav.owned.Invocation' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Invocation

/-- info: 'vav.owned.Source' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Source

/-- info: 'vav.owned.Site' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Site

/-- info: 'vav.owned.Error' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Error

/-- info: 'vav.owned.Owner.Input' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Owner.Input

/-- info: 'vav.owned.Owner.AfterFirst' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Owner.AfterFirst

/-- info: 'vav.owned.Owner.AfterSecond' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Owner.AfterSecond

/-- info: 'vav.owned.Argument.Constant' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Argument.Constant

/-- info: 'vav.owned.Argument.Parameter' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Argument.Parameter

/-- info: 'vav.owned.Argument.CursorParity' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Argument.CursorParity

/-- info: 'vav.owned.Site.First' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Site.First

/-- info: 'vav.owned.Site.Then' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Site.Then

/-- info: 'vav.owned.Site.Return' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Site.Return

/-- info: 'vav.owned.Error.Arity' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Error.Arity

/-- info: 'vav.owned.Error.Owner' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Error.Owner

/-- info: 'vav.owned.Error.Parameter' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Error.Parameter

/-- info: 'vav.owned.Error.Support' does not depend on any axioms -/
#guard_msgs in
#print axioms vav.owned.Error.Support

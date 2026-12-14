import Vav.Client.Funs
import Vav.Owned

namespace Vav.Client

theorem arity_eq : vav_owned_client.arity_owned = vav_core.arity_owned := rfl

theorem first_eq : vav_owned_client.first_owned = vav_core.first_owned := rfl

theorem then_eq : vav_owned_client.then_owned = vav_core.then_owned := rfl

end Vav.Client

/-- info: 'Vav.Client.arity_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Client.arity_eq

/-- info: 'Vav.Client.first_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Client.first_eq

/-- info: 'Vav.Client.then_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Client.then_eq

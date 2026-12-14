import Vav.AdmissionClient.Funs
import Vav.Owned

/-! Identities of the directly extracted Cargo bodies, with no external admission model. -/
namespace Vav.AdmissionClient

theorem pure_eq : vav_owned_client.vav.owned.pure = vav_core.owned.pure := rfl

theorem implementation_eq :
    vav_owned_client.vav.owned.Program.admit = vav_core.owned.Program.admit := rfl

theorem caller_eq : vav_owned_client.admit_owned = vav_core.admit_owned := rfl

end Vav.AdmissionClient

/-- info: 'Vav.AdmissionClient.pure_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.AdmissionClient.pure_eq
/-- info: 'Vav.AdmissionClient.implementation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AdmissionClient.implementation_eq
/-- info: 'Vav.AdmissionClient.caller_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AdmissionClient.caller_eq

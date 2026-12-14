import Vav.ReindexClient.Funs
import Vav.OwnedSubstitution

/-! Direct identities of every Cargo reindex helper, its loop and actual caller. -/
namespace Vav.ReindexClient

theorem pure_eq : vav_owned_client.vav.owned.reindex_pure = vav_core.owned.reindex_pure := rfl

theorem loop_body_eq :
    vav_owned_client.vav.owned.check_substitution_loop.body =
      vav_core.owned.check_substitution_loop.body := rfl

theorem loop_eq :
    vav_owned_client.vav.owned.check_substitution_loop = vav_core.owned.check_substitution_loop := rfl

theorem check_eq :
    vav_owned_client.vav.owned.check_substitution = vav_core.owned.check_substitution := rfl

theorem implementation_eq :
    vav_owned_client.vav.owned.Program.reindex = vav_core.owned.Program.reindex := rfl

theorem caller_eq : vav_owned_client.reindex_owned = vav_core.reindex_owned := rfl

end Vav.ReindexClient

/-- info: 'Vav.ReindexClient.pure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.ReindexClient.pure_eq

/-- info: 'Vav.ReindexClient.loop_body_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.ReindexClient.loop_body_eq

/-- info: 'Vav.ReindexClient.loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.ReindexClient.loop_eq

/-- info: 'Vav.ReindexClient.check_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.ReindexClient.check_eq

/-- info: 'Vav.ReindexClient.implementation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.ReindexClient.implementation_eq

/-- info: 'Vav.ReindexClient.caller_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.ReindexClient.caller_eq

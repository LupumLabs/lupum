/- Membership coherence for generated stability states. -/
import Epoch.Types

open Aeneas Aeneas.Std
open minerva

namespace Epoch.StabilityMembership

abbrev Stability := minerva.metis.stability.Stability

/-- Every attested departure belongs to a member already outside the live
    stability family. -/
def AttestationsAbandoned (stability : Stability) : Prop :=
  ∀ entry ∈ stability.attested.entries,
    entry.1 ∈ stability.abandoned.entries

end Epoch.StabilityMembership

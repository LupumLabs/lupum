/- Opaque clock carriers at the checked producer extraction boundary.

   Horatio validates the full concrete Clock layout and atomic method body
   before this Aeneas view is admitted. The opaque carrier prevents Lean from
   representing interior atomic mutation as ordinary pure record updates. -/
import Aeneas

open Aeneas Aeneas.Std Result ControlFlow Error

namespace minerva

/-- The constructor's validated station-id or progress-capability refusal. -/
axiom kairos.clock.error.ClockError : Type

/-- A production clock hidden behind the atomic relation in `Producer.Atomic`. -/
axiom kairos.clock.Clock (TS : Type) : Type

end minerva

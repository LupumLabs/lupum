-- Generated from the admitted LLBC context by Horatio.
-- Normal reference origins only; no loan-validity or native-adequacy claim.
import Minerva.Verification.Issy.BorrowOrigins

namespace Issy.Lifecycle.ReferenceBodies

open Minerva.Verification.Issy.BorrowOrigins

def borrowedType : Nat := 1
def retiringType : Nat := 0
def borrowedDeclaration : Nat := 9
def retiringDeclaration : Nat := 4

def borrowed : Body := [.live 1792 0,
  .live 1793 2,
  .borrow 1794 2 .mutable (.deref (.field (.deref (.local 1)) 1 0)),
  .borrow 1795 0 .mutable (.deref (.local 2)),
  .dead 1796 2,
  .dead 1797 1,
  .ret 1798]

def retiring : Body := [.live 725 0,
  .live 726 2,
  .live 727 3,
  .live 728 4,
  .borrow 729 4 .reserved (.field (.deref (.local 1)) 0 2),
  .call 732 9 4 3 [.dead 730 1,
  .unwind 731],
  .borrow 733 2 .mutable (.deref (.local 3)),
  .dead 734 4,
  .dead 735 3,
  .borrow 736 0 .mutable (.deref (.local 2)),
  .dead 737 2,
  .dead 738 1,
  .ret 739]

end Issy.Lifecycle.ReferenceBodies

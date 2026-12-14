import Minerva.Process.Deadlock.JoinOrder
import Minerva.Process.Deadlock.JoinEncoding

/-!
# Resource-order certificates for encoded scripts

The existing exact correspondence transfers the mixed resource-order law to
the scoped process encoding. The certificate still concerns the closed scripts;
native spawning, unwinding and join-handle behavior are outside this model.
-/

namespace Minerva.Process.Deadlock.Join.Order

open MinervaOrder.Spine
open Minerva.Process.Scoped (expose)
open Minerva.Process.Deadlock.Encoding (TokensOnly)

variable {k m : ℕ} {P : Fin m → List (Op (Fin k) (Fin m))}

/-- A resource-ordered script certifies deadlock freedom of its scoped encoding. -/
theorem encode_deadlockFree_of_resourceOrdered
    (lt : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → Prop)
    [IsStrictOrder (Fin k ⊕ Fin m) lt] (wf : WF P) (bal : Balanced P)
    (lin : JoinLinear P) (ord : ResourceOrdered lt P) :
    DeadlockFree Scoped.system TokensOnly (expose (JoinEncoding.encode P) Fin.elim0) :=
  (JoinEncoding.deadlockFree_encode_iff wf).mp
    (deadlockFree_of_resourceOrdered lt wf bal lin ord)

end Minerva.Process.Deadlock.Join.Order

/-- info: 'Minerva.Process.Deadlock.Join.Order.encode_deadlockFree_of_resourceOrdered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.encode_deadlockFree_of_resourceOrdered

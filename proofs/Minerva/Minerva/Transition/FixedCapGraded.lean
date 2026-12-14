import Minerva.Transition.FixedCapJoin
import Minerva.Transition.FixedCapCover

set_option autoImplicit false

/-! # Graded generator equations at one fixed cap

A trace records a finite sequence of typed generator occurrences. Its grade
is the suffix horizon required at every occurrence. Command descent is the
only operation that consumes depth, even when the dependency graph is cyclic.
-/

namespace Minerva.Transition.FixedCapGraded

open TypedExitTesting PairedRowSpend FixedCapHistory FixedCapNormal FixedCapJoin
open FixedCapCover (Family Ref Horizon Local Covers)

universe i
variable {I : Interface.{i}} {b : Nat} {v : I.View} {p : Pricing I}
variable {family : Family I b} {grade : Horizon} {x y z : Node I b v}

/-- One use of a generator, in either direction, underneath same-view joins. -/
inductive Move (family : Family I b) (grade : Horizon) {v : I.View} :
    Node I b v → Node I b v → Type i where
  | use (ref : Ref family v) (enough : Horizon.Enough grade ref.horizon) :
      Move family grade ref.pair.1 ref.pair.2
  | reverse {x y : Node I b v} (step : Move family grade x y) : Move family grade y x
  | under {x y : Node I b v} (step : Move family grade x y) (context : Node I b v) :
      Move family grade (join x context) (join y context)

/-- A finite, endpoint-checked rewrite sequence, including the empty trace. -/
inductive Trace (family : Family I b) (grade : Horizon) {v : I.View} :
    Node I b v → Node I b v → Type i where
  | done (x : Node I b v) : Trace family grade x x
  | cons {x y z : Node I b v} (head : Move family grade x y) (tail : Trace family grade y z) :
      Trace family grade x z

def Trace.single (s : Move family grade x y) : Trace family grade x y := .cons s (.done _)

def Trace.append {x y z : Node I b v} (s : Trace family grade x y) (t : Trace family grade y z) :
    Trace family grade x z :=
  match s with
  | .done _ => t
  | .cons head tail => .cons head (tail.append t)

private def Trace.reverseOnto {x y z : Node I b v} (s : Trace family grade x y)
    (suffix : Trace family grade x z) : Trace family grade y z :=
  match s with
  | .done _ => suffix
  | .cons head tail => tail.reverseOnto (.cons (.reverse head) suffix)

def Trace.reverse {x y : Node I b v} (s : Trace family grade x y) : Trace family grade y x :=
  s.reverseOnto (.done x)

def Trace.under {x y : Node I b v} (s : Trace family grade x y) (context : Node I b v) :
    Trace family grade (join x context) (join y context) :=
  match s with
  | .done _ => .done _
  | .cons head tail => .cons (.under head context) (tail.under context)

private theorem Move.bits (q : Query I v) (step : Move family grade x y)
    (valid : ∀ ref : Ref family v, ref.horizon.Allows q.depth →
      (Bit p ref.pair.1 q ↔ Bit p ref.pair.2 q))
    (ok : grade.Allows q.depth) : Bit p x q ↔ Bit p y q := by
  induction step with
  | use ref enough => exact valid ref (enough ok)
  | reverse _ ih => exact ih.symm
  | under _ context ih => rw [bit_join, bit_join, propext ih]

theorem Trace.bits (q : Query I v) (t : Trace family grade x y)
    (valid : ∀ ref : Ref family v, ref.horizon.Allows q.depth →
      (Bit p ref.pair.1 q ↔ Bit p ref.pair.2 q))
    (ok : grade.Allows q.depth) : Bit p x q ↔ Bit p y q := by
  induction t with
  | done => rfl
  | cons head _ ih => exact (head.bits q valid ok).trans ih

/-- The generator family has finite cardinality. Each derivative obligation is
indexed by its actual selected command and reply, including undelivered replies.
Action leaves have depth one even when the response type is empty. -/
structure Certificate (p : Pricing I) (family : Family I b) where
  outputs {v : I.View} (ref : Ref family v) (q : Query I v) :
    Local q → ref.horizon.Allows q.depth → (Bit p ref.pair.1 q ↔ Bit p ref.pair.2 q)
  derivatives {v : I.View} (ref : Ref family v) (a : I.Command v) (r : I.Response a) :
    ref.horizon.Allows 1 → Trace family ref.horizon.afterCommand
      (next p ref.pair.1 a r) (next p ref.pair.2 a r)

private theorem bit_follow (x : Node I b v) (a : I.Command v) (r : I.Response a)
    (q : Query I (I.next r)) : Bit p x (.follow a r q) ↔ Bit p (next p x a r) q := by
  unfold Bit
  simp only [Query.channel, propext (eval_follow x a r q)]

/-- Induction on the query certifies every generator simultaneously. -/
theorem Certificate.generatorBits (cert : Certificate p family) (q : Query I v)
    (ref : Ref family v) (ok : ref.horizon.Allows q.depth) :
    Bit p ref.pair.1 q ↔ Bit p ref.pair.2 q := by
  induction q with
  | follow a r q ih =>
    rw [bit_follow, bit_follow]
    apply (cert.derivatives ref a r
      (Horizon.allows_le (Nat.succ_le_succ (Nat.zero_le q.depth)) ok)).bits q ih
    exact Horizon.allows_suffix ok
  | _ => exact cert.outputs ref _ trivial ok

theorem Certificate.agree (cert : Certificate p family) (trace : Trace family grade x y)
    (q : Query I v) (ok : grade.Allows q.depth) : Eval p x q ↔ Eval p y q := by
  have bits := trace.bits q (cert.generatorBits q) ok
  cases h : q.channel <;> simpa [Bit, h, not_iff_not] using bits

/-- A directed cover compiles into two applications of the harder inclusion
trace, using only same-view joins and literal equalities from the node order.
Both applications have exactly the grade supplied for the harder pair. -/
def Trace.cover {l r : Node I b v} (harder : Trace family grade (join l r) r)
    (cover : Covers (x, y) (l, r)) : Trace family grade (join x y) y := by
  have rxy : join r (join x y) = join x y :=
    (join_eq_right_iff ..).2 (cover.right.trans (le_join_right x y))
  have lrx : join (join l r) x = join l r :=
    (join_comm ..).trans ((join_eq_right_iff ..).2 (cover.left.trans (le_join_left l r)))
  have enter := harder.reverse.under (join x y)
  rw [rxy, ← join_assoc, lrx] at enter
  have leave := harder.under y
  rw [(join_eq_right_iff ..).2 cover.right] at leave
  exact enter.append leave

theorem Certificate.agreeOnClients (cert : Certificate p family) {F G : Residual I v}
    (trace : Trace family grade (normalize b F) (normalize b G)) {d : Nat}
    (c : Client I d v) (allowed : grade.Allows d) : ClientAgree p b F G c := by
  apply FixedCapCover.client_of_bounded_queries
  intro q depth
  exact (eval_normalize ..).trans ((cert.agree trace q (Horizon.allows_le depth allowed)).trans
    (eval_normalize ..).symm)

theorem Certificate.contextual (cert : Certificate p family) {H G : History I v}
    (trace : Trace family .unbounded (normalize b (root H)) (normalize b (root G))) :
    Contextual p b H G := by
  intro d c
  obtain ⟨verdict, source, cap⟩ := cert.agreeOnClients trace c trivial
  refine ⟨fun e => ?_, ?_⟩
  · cases e with
    | verdict t => exact verdict t
    | source z => simpa only [Source, root, false_or] using source z
  · simpa only [Fits, root, true_and] using cap

/-- Lowering a trace's required horizon preserves every generator occurrence. -/
def Move.weaken {x y : Node I b v} {h k : Horizon} (s : Move family h x y)
    (le : Horizon.Enough k h) : Move family k x y :=
  match s with
  | .use ref ok => .use ref (fun d => ok (le d))
  | .reverse m => .reverse (m.weaken le)
  | .under m t => .under (m.weaken le) t

def Trace.weaken {x y : Node I b v} {h k : Horizon} (t : Trace family h x y)
    (le : Horizon.Enough k h) : Trace family k x y :=
  match t with
  | .done _ => .done _
  | .cons m tail => .cons (m.weaken le) (tail.weaken le)

private theorem enough_after {h k : Horizon} (le : Horizon.Enough h k) (issue : h.Allows 1) :
    Horizon.Enough h.afterCommand k.afterCommand := by
  intro d bound
  apply Horizon.allows_suffix
  apply le
  cases h with
  | bounded n =>
    change d ≤ n - 1 at bound
    change 1 ≤ n at issue
    change d + 1 ≤ n
    omega
  | unbounded => trivial

/-- A trace at an arbitrary root can itself be differentiated, producing a
trace on the exact two successors. Each join context follows the same reply. -/
private noncomputable def Move.derivative (cert : Certificate p family)
    (m : Move family grade x y) (a : I.Command v) (r : I.Response a) (issue : grade.Allows 1) :
    Trace family grade.afterCommand (next p x a r) (next p y a r) := by
  induction m with
  | use ref ok => exact (cert.derivatives ref a r (ok issue)).weaken (enough_after ok issue)
  | reverse _ ih => exact ih.reverse
  | under _ context ih =>
    rw [next_join, next_join]
    exact ih.under (next p context a r)

noncomputable def Trace.derivative (cert : Certificate p family)
    (trace : Trace family grade x y) (a : I.Command v) (r : I.Response a)
    (issue : grade.Allows 1) :
    Trace family grade.afterCommand (next p x a r) (next p y a r) := by
  induction trace with
  | done => exact .done _
  | cons m _ ih => exact (m.derivative cert a r issue).append ih

/-- Both oriented inclusions compose to an equality trace. -/
def Trace.ofInclusions (forward : Trace family grade (join x y) y)
    (backward : Trace family grade (join y x) x) : Trace family grade x y := by
  rw [join_comm y x] at backward
  exact backward.reverse.append forward

theorem Certificate.included (cert : Certificate p family)
    (trace : Trace family grade (join x y) y) (q : Query I v) (ok : grade.Allows q.depth) :
    Bit p x q → Bit p y q := by
  intro yes
  exact (trace.bits q (cert.generatorBits q) ok).1 ((bit_join q x y).2 (.inl yes))

end Minerva.Transition.FixedCapGraded

/-- info: 'Minerva.Transition.FixedCapGraded.Move' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Move

/-- info: 'Minerva.Transition.FixedCapGraded.Trace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Trace

/-- info: 'Minerva.Transition.FixedCapGraded.Trace.single' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Trace.single

/-- info: 'Minerva.Transition.FixedCapGraded.Trace.append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Trace.append

/-- info: 'Minerva.Transition.FixedCapGraded.Trace.reverse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Trace.reverse

/-- info: 'Minerva.Transition.FixedCapGraded.Trace.under' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Trace.under

/-- info: 'Minerva.Transition.FixedCapGraded.Trace.bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Trace.bits

/-- info: 'Minerva.Transition.FixedCapGraded.Certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Certificate

/-- info: 'Minerva.Transition.FixedCapGraded.Certificate.generatorBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Certificate.generatorBits

/-- info: 'Minerva.Transition.FixedCapGraded.Certificate.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Certificate.agree

/-- info: 'Minerva.Transition.FixedCapGraded.Trace.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Trace.cover

/-- info: 'Minerva.Transition.FixedCapGraded.Certificate.agreeOnClients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Certificate.agreeOnClients

/-- info: 'Minerva.Transition.FixedCapGraded.Certificate.contextual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Certificate.contextual

/-- info: 'Minerva.Transition.FixedCapGraded.Move.weaken' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Move.weaken

/-- info: 'Minerva.Transition.FixedCapGraded.Trace.weaken' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Trace.weaken

/-- info: 'Minerva.Transition.FixedCapGraded.Trace.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Trace.derivative

/-- info: 'Minerva.Transition.FixedCapGraded.Trace.ofInclusions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Trace.ofInclusions

/-- info: 'Minerva.Transition.FixedCapGraded.Certificate.included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGraded.Certificate.included

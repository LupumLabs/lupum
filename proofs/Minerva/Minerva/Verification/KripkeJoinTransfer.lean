import Minerva.Verification.KripkeJoinOrder
import Minerva.Process.Deadlock.Transfer

/-!
# Generated join certificates at a protocol boundary

Actual constructor and order-checker returns certify their stored scripts.
A consumer supplies endpoint coverage, blocking reflection and finality
reflection over one relation. These premises carry native availability and
lifecycle obligations; successful script checking does not discharge them.
-/

namespace Minerva.Verification.KripkeJoinTransfer

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine Minerva.Process.Deadlock
open Minerva.Verification.KripkeJoin

private theorem checkRef_site (site site' : deadlock.Site) (held : List Bool)
    (op : deadlock.join.Op) (locks threads : ℕ) :
    Kripke.Join.checkRef site held op locks threads = .Ok () ↔
      Kripke.Join.checkRef site' held op locks threads = .Ok () := by
  cases op <;> simp only [Kripke.Join.checkRef] <;> split <;> simp_all

private theorem thread_refusal_impossible (thread : deadlock.ThreadId)
    (ops : Slice deadlock.join.Op) (locks threads : ℕ)
    (hlen : ops.val.length ≤ 4096)
    (hwf : ∀ k < ops.val.length, Kripke.Join.WellFormedAt locks threads ops.val k)
    (e : deadlock.join.ProgramError) :
    ¬Kripke.Join.ThreadRefusal thread ops locks threads e := by
  rintro (⟨hlong, -⟩ | ⟨-, k, hk, -, op, hop, hrefusal⟩)
  · exact (Nat.not_lt_of_ge hlen) hlong
  · have hpass := (checkRef_site ⟨0#u8, 0#u16⟩
      ⟨thread, UScalar.cast .U16 k⟩ _ op locks threads).mp (hwf k.val hk op hop)
    rw [hpass] at hrefusal
    cases hrefusal

/-- Bounded well-formed inputs construct an actual stored script family. -/
theorem new_complete_of_threadsWF (locks : Std.Usize)
    (threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op))
    (hthreads : threads.val.length ≤ 64) (hlocks : locks.val ≤ 4096)
    (hwf : Kripke.Join.ThreadsWF locks.val threads.val.length threads.val threads.val.length) :
    ∃ p, deadlock.join.Programs.new locks threads = ok (.Ok p) ∧
      p.threads = threads ∧ p.locks.val = locks.val := by
  obtain ⟨r, hr, hpost⟩ := Kripke.Join.new_spec locks threads
  cases r with
  | Ok p => exact ⟨p, hr, hpost.1, hpost.2.1⟩
  | Err e =>
    rcases hpost with ⟨hlong, -⟩ | ⟨-, hmany, -⟩ | ⟨-, -, j, hj, -, thread, ops, -, hops, hrefusal⟩
    · exact False.elim ((Nat.not_lt_of_ge hthreads) hlong)
    · exact False.elim ((Nat.not_lt_of_ge hlocks) hmany)
    · obtain ⟨hlen, hthread⟩ := hwf j hj ops hops
      exact False.elim (thread_refusal_impossible thread (alloc.vec.Vec.deref ops)
        locks.val threads.val.length hlen hthread e hrefusal)

/-- Actual accepted calls transfer through the consumer's directional laws. -/
theorem ordered_protocol_deadlockFree {C A : Type*}
    (p : deadlock.join.Programs) {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op)}
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p))
    (mutexRanks completionRanks : Slice Std.U32)
    (horder : deadlock.join.order.check_order p mutexRanks completionRanks = ok (.Ok ()))
    (T : LTS C A) (final : C → Prop) (c₀ : C)
    (R : C → Join.State (Lock p) (Thread p) → Prop)
    (coverage : ∀ ⦃c⦄, T.Reach c₀ c → ∃ s,
      Join.system.Reach
        (Join.root (program p (KripkeJoinAdmission.built_of_new p hnew).valid)) s ∧ R c s)
    (blocking : ∀ ⦃c s⦄, T.Reach c₀ c →
      Join.system.Reach
        (Join.root (program p (KripkeJoinAdmission.built_of_new p hnew).valid)) s →
      R c s → T.Terminal c → Join.system.Terminal s)
    (finality : ∀ ⦃c s⦄, T.Reach c₀ c →
      Join.system.Reach
        (Join.root (program p (KripkeJoinAdmission.built_of_new p hnew).valid)) s →
      R c s → T.Terminal c → Join.Final s → final c) : DeadlockFree T final c₀ := by
  exact deadlockFree_of_endpoint_coverage T Join.system final Join.Final c₀
    (Join.root (program p (KripkeJoinAdmission.built_of_new p hnew).valid)) R
    coverage blocking finality
    (KripkeJoinOrder.ordered_deadlockFree p hnew mutexRanks completionRanks horder)

end Minerva.Verification.KripkeJoinTransfer

/-- info: 'Minerva.Verification.KripkeJoinTransfer.new_complete_of_threadsWF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinTransfer.new_complete_of_threadsWF

/-- info: 'Minerva.Verification.KripkeJoinTransfer.ordered_protocol_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinTransfer.ordered_protocol_deadlockFree

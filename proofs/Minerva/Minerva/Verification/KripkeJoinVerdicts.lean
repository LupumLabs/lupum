import Minerva.Verification.KripkeJoin
import Minerva.Verification.KripkeJoinAdmission
import Minerva.Verification.KripkeDeadlock
import Minerva.Process.Deadlock.JoinEncodingLaws
import Minerva.Process.Deadlock.Relabel

/-!
# Generated mutex/join verdicts and their scoped process reading

The actual `check_mixed` callbacks supply totality, equality, roots, and final
designation. Complete and stuck verdicts transport to the finite script model
and its scoped encoding. Constructor admission supplies release-WF; balanced
mutexes and unique consumers are needed only for wait-cycle diagnosis.

These are model correspondence results. An incomplete verdict supplies no
claim, and no native thread, spawning, panic, unwind, or `JoinHandle` semantics
are interpreted here.
-/

namespace Minerva.Verification.KripkeJoinVerdicts

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open Minerva.Process.Deadlock
open Minerva.Verification.KripkeJoin
open Minerva.Verification.KripkeJoinAdmission
open Kripke.Join (Valid)

variable (p : deadlock.join.Programs)

/-- The actual model's enumerated relation carries its actual final designation. -/
theorem designated :
    Kripke.Designated Kripke.Join.model Kripke.Join.final p p
      (Kripke.enumerated Kripke.Join.model p) (Kripke.Root Kripke.Join.model p)
      (Kripke.Accepts Kripke.Join.final p) :=
  { toExact := Kripke.Exact.enumeration _ _, designates := fun _ => Iff.rfl }

/-- Valid raw scripts suffice for complete-verdict correspondence; no balance or
consumer-linearity premise is needed. -/
theorem complete_deadlockFree_of_valid (hv : Valid p)
    {limits : kripke.Limits} {stats : kripke.Statistics}
    (run : deadlock.join.check_mixed p limits = ok (.Complete stats)) :
    DeadlockFree Join.system Join.Final (Join.root (program p hv)) := by
  obtain ⟨s₀, hs₀⟩ := root_exists p
  have free := KripkeDeadlock.complete_deadlockFree (designated p) Kripke.Join.invariant p
    (Kripke.Join.callbacks_total p) Kripke.Join.eq_sound (Kripke.Join.final_answers p)
    limits stats run s₀ hs₀
  apply (relabel_deadlockFree_iff (Join.system (L := Lock p) (Θ := Thread p))
    (enc p) Join.Final (Join.root (program p hv))).mp
  exact (bisimulation_deadlockFree_iff (bisimulation hv)
    (fun _ _ h _ => final_iff hv h) (root_encodes p hv hs₀)).mpr free

/-- A stuck trace ends at an encoded reachable stuck script state, including for
leaked guards and repeated consumers. -/
theorem stuck_reachable_of_valid (hv : Valid p)
    {limits : kripke.Limits} {refusal : deadlock.join.FinalRefusal}
    {trace : kripke.Trace deadlock.join.JoinState deadlock.ThreadId} {stats : kripke.Statistics}
    (run : deadlock.join.check_mixed p limits = ok (.Stuck refusal trace stats)) :
    ∃ s, Join.system.Reach (Join.root (program p hv)) s ∧ Stuck Join.system Join.Final s ∧
      Encodes p hv (Kripke.lastState trace.initial trace.steps.val) s := by
  obtain ⟨hroot, hpath, hterm, hnot⟩ := (designated p).stuck Kripke.Join.invariant p
    (Kripke.Join.callbacks_total p) Kripke.Join.eq_sound (Kripke.Join.final_answers p)
    limits refusal trace stats run
  have hbis := bisimulation hv
  obtain ⟨s, hreach, hs⟩ := hbis.2.reach (root_encodes p hv hroot) hpath.reach
  have hstuck := (bisimulation_stuck_iff hbis (fun _ _ h _ => final_iff hv h) hs).mpr
    ⟨hterm, hnot⟩
  rw [relabel_stuck_iff] at hstuck
  rw [LTS.relabel_reach_iff] at hreach
  exact ⟨s, hreach, hstuck, hs⟩

section Admitted

variable {locks : Std.Usize} {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op)}

/-- Accepted construction and a complete exploration certify the finite script root. -/
theorem complete_deadlockFree
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p))
    {limits : kripke.Limits} {stats : kripke.Statistics}
    (run : deadlock.join.check_mixed p limits = ok (.Complete stats)) :
    DeadlockFree Join.system Join.Final (Join.root (program p (built_of_new p hnew).valid)) :=
  complete_deadlockFree_of_valid p (built_of_new p hnew).valid run

/-- The stuck endpoint is exact without policy premises. Recorded balance and
linearity additionally identify a mixed wait cycle at that same endpoint. -/
theorem stuck_reachable
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p))
    {limits : kripke.Limits} {refusal : deadlock.join.FinalRefusal}
    {trace : kripke.Trace deadlock.join.JoinState deadlock.ThreadId} {stats : kripke.Statistics}
    (run : deadlock.join.check_mixed p limits = ok (.Stuck refusal trace stats)) :
    ∃ s, Join.system.Reach (Join.root (program p (built_of_new p hnew).valid)) s ∧
      Stuck Join.system Join.Final s ∧
      Encodes p (built_of_new p hnew).valid (Kripke.lastState trace.initial trace.steps.val) s ∧
      (p.balance = .Balanced → p.join_linearity = .Linear → Join.WaitCycle s) := by
  obtain ⟨s, hreach, hstuck, hs⟩ := stuck_reachable_of_valid p (built_of_new p hnew).valid run
  refine ⟨s, hreach, hstuck, hs, fun hbal hlin => ?_⟩
  exact Join.stuck_waitCycle (validate_wf p hnew) ((balanced_iff p hnew).mp hbal)
    ((joinLinear_iff p hnew).mp hlin) hreach hstuck

/-- A recorded balanced, linear family has a concrete reachable mixed wait cycle
at the last state of its stuck trace. -/
theorem stuck_waitCycle
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p))
    (hbal : p.balance = .Balanced) (hlin : p.join_linearity = .Linear)
    {limits : kripke.Limits} {refusal : deadlock.join.FinalRefusal}
    {trace : kripke.Trace deadlock.join.JoinState deadlock.ThreadId} {stats : kripke.Statistics}
    (run : deadlock.join.check_mixed p limits = ok (.Stuck refusal trace stats)) :
    ∃ s, Join.system.Reach (Join.root (program p (built_of_new p hnew).valid)) s ∧
      Stuck Join.system Join.Final s ∧
      Encodes p (built_of_new p hnew).valid (Kripke.lastState trace.initial trace.steps.val) s ∧
      Join.WaitCycle s := by
  obtain ⟨s, hreach, hstuck, hs, hcycle⟩ := stuck_reachable p hnew run
  exact ⟨s, hreach, hstuck, hs, hcycle hbal hlin⟩

/-- A complete exploration certifies the scoped encoding with residual tokens
designated final, including unjoined completions and final scripts retaining mutexes. -/
theorem complete_scoped_deadlockFree
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p))
    {limits : kripke.Limits} {stats : kripke.Statistics}
    (run : deadlock.join.check_mixed p limits = ok (.Complete stats)) :
    DeadlockFree Minerva.Process.Scoped.system Encoding.TokensOnly
      (Minerva.Process.Scoped.expose
        (JoinEncoding.encode (program p (built_of_new p hnew).valid)) Fin.elim0) :=
  (JoinEncoding.deadlockFree_encode_iff (validate_wf p hnew)).mp
    (complete_deadlockFree p hnew run)

/-- A stuck trace realizes a reachable stuck scoped state representing the same
decoded endpoint. Policy metadata is used only by its optional cycle diagnosis. -/
theorem stuck_scoped_reachable
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p))
    {limits : kripke.Limits} {refusal : deadlock.join.FinalRefusal}
    {trace : kripke.Trace deadlock.join.JoinState deadlock.ThreadId} {stats : kripke.Statistics}
    (run : deadlock.join.check_mixed p limits = ok (.Stuck refusal trace stats)) :
    ∃ s σ, Join.system.Reach (Join.root (program p (built_of_new p hnew).valid)) s ∧
      Stuck Join.system Join.Final s ∧
      Encodes p (built_of_new p hnew).valid (Kripke.lastState trace.initial trace.steps.val) s ∧
      Minerva.Process.Scoped.system.Reach
        (Minerva.Process.Scoped.expose
          (JoinEncoding.encode (program p (built_of_new p hnew).valid)) Fin.elim0) σ ∧
      Stuck Minerva.Process.Scoped.system Encoding.TokensOnly σ ∧
      JoinEncoding.Represents JoinEncoding.resourceOrigin
        (program p (built_of_new p hnew).valid) s σ ∧
      (p.balance = .Balanced → p.join_linearity = .Linear → Join.WaitCycle s) := by
  obtain ⟨s, hreach, hstuck, hs, hcycle⟩ := stuck_reachable p hnew run
  obtain ⟨σ, hσ, hr⟩ :=
    (JoinEncoding.represents_encode (program p (built_of_new p hnew).valid)).reach hreach
  have hscoped := (JoinEncoding.stuck_iff JoinEncoding.resourceOrigin_injective
    (validate_wf p hnew) hr).mp hstuck
  exact ⟨s, σ, hreach, hstuck, hs, hσ, hscoped, hr, hcycle⟩

end Admitted
end Minerva.Verification.KripkeJoinVerdicts

/-- info: 'Minerva.Verification.KripkeJoinVerdicts.designated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinVerdicts.designated

/-- info: 'Minerva.Verification.KripkeJoinVerdicts.complete_deadlockFree_of_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinVerdicts.complete_deadlockFree_of_valid

/-- info: 'Minerva.Verification.KripkeJoinVerdicts.stuck_reachable_of_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinVerdicts.stuck_reachable_of_valid

/-- info: 'Minerva.Verification.KripkeJoinVerdicts.complete_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinVerdicts.complete_deadlockFree

/-- info: 'Minerva.Verification.KripkeJoinVerdicts.stuck_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinVerdicts.stuck_reachable

/-- info: 'Minerva.Verification.KripkeJoinVerdicts.stuck_waitCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinVerdicts.stuck_waitCycle

/-- info: 'Minerva.Verification.KripkeJoinVerdicts.complete_scoped_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinVerdicts.complete_scoped_deadlockFree

/-- info: 'Minerva.Verification.KripkeJoinVerdicts.stuck_scoped_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinVerdicts.stuck_scoped_reachable

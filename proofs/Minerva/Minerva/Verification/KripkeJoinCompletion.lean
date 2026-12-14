import Minerva.Verification.KripkeJoinAdmission
import Minerva.Process.Deadlock.JoinCompletionState

/-!
# Generated join metadata and canonical completion accounting

Successful construction projects the same indexed scripts used by the completion
checker. Recorded linearity therefore admits their canonical profile, and every
raw source path preserves its subject and occurrence laws. The spent-state link
requires the existing generated-state and scoped-state representation witnesses.
These contracts concern the executable finite model, not native join handles.
-/

namespace Minerva.Verification.KripkeJoinCompletion

open Aeneas Aeneas.Std Result
open minerva Minerva.Process.Deadlock
open Minerva.Process.Scoped.Completion
open Minerva.Verification.KripkeJoin
open Minerva.Verification.KripkeJoinAdmission (built_of_new joinLinear_iff)

variable (p : deadlock.join.Programs) {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op)}

/-- Recorded linearity is exactly checker admission of the projected source profile. -/
theorem completion_check_iff
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p)) :
    p.join_linearity = .Linear ↔
      check (JoinEncoding.completionPorts (program p (built_of_new p hnew).valid))
        (JoinEncoding.encodeSource (program p (built_of_new p hnew).valid)) = true :=
  (joinLinear_iff p hnew).trans
    (JoinEncoding.completion_check_iff (program p (built_of_new p hnew).valid)).symm

/-- The recorded policy supplies the checked canonical source contract. -/
theorem completion_valid
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p))
    (hlin : p.join_linearity = .Linear) :
    Valid (JoinEncoding.completionPorts (program p (built_of_new p hnew).valid))
      (JoinEncoding.encodeSource (program p (built_of_new p hnew).valid)) :=
  JoinEncoding.completion_valid ((joinLinear_iff p hnew).mp hlin)

/-- Every raw branch retains both budgets, exact pair counts, and name knowledge. -/
theorem completion_run_contract
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p))
    (hlin : p.join_linearity = .Linear) {after : Minerva.Process.Scoped.State}
    {word : List Minerva.Process.Scoped.Action}
    (path : Minerva.Process.Scoped.system.Path word
      (JoinEncoding.encodeSource (program p (built_of_new p hnew).valid)).initial after) :
    let P := program p (built_of_new p hnew).valid
    let ports := JoinEncoding.completionPorts P
    State.Safe ports after ∧ after.Known ∧ ∀ i,
      after.frontier.count (.output (ports i).producer) +
          (suspended after).count (.output (ports i).producer) +
          (Minerva.Process.Scoped.consumed word).count (.output (ports i).producer) = 1 ∧
      after.frontier.count (.input (ports i).consumer) +
          (suspended after).count (.input (ports i).consumer) +
          (Minerva.Process.Scoped.consumed word).count (.input (ports i).consumer) = 1 ∧
      word.count (.communicate (ports i).producer (ports i).consumer) =
          (Minerva.Process.Scoped.consumed word).count (.output (ports i).producer) ∧
      word.count (.communicate (ports i).producer (ports i).consumer) =
          (Minerva.Process.Scoped.consumed word).count (.input (ports i).consumer) ∧
      word.count (.communicate (ports i).producer (ports i).consumer) ≤ 1 := by
  have valid := completion_valid p hnew hlin
  refine ⟨valid.run_safe path, (JoinEncoding.encodeSource _).run_known path, ?_⟩
  intro i
  exact ⟨valid.producer_budget path i, valid.consumer_budget path i,
    valid.rendezvous_count path i⟩

/-- Collection is exactly one recorded rendezvous for each actual indexed join site. -/
theorem completion_collected_iff
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p))
    (hlin : p.join_linearity = .Linear) {after : Minerva.Process.Scoped.State}
    {word : List Minerva.Process.Scoped.Action}
    (path : Minerva.Process.Scoped.system.Path word
      (JoinEncoding.encodeSource (program p (built_of_new p hnew).valid)).initial after) :
    let ports := JoinEncoding.completionPorts (program p (built_of_new p hnew).valid)
    Collected ports after ↔
      ∀ i, word.count (.communicate (ports i).producer (ports i).consumer) = 1 :=
  (completion_valid p hnew hlin).collected_iff path

/-- Retirement agrees with the exact generated joined bitmap through both relations. -/
theorem completion_retired_iff_spent
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p))
    (hlin : p.join_linearity = .Linear) {state : deadlock.join.JoinState}
    {model : Join.State (Lock p) (Thread p)} {after : Minerva.Process.Scoped.State}
    {word : List Minerva.Process.Scoped.Action}
    (path : Minerva.Process.Scoped.system.Path word
      (JoinEncoding.encodeSource (program p (built_of_new p hnew).valid)).initial after)
    (encoded : Encodes p (built_of_new p hnew).valid state model)
    (represented : JoinEncoding.Represents JoinEncoding.resourceOrigin
      (program p (built_of_new p hnew).valid) model after)
    (i : Fin (Join.sites (program p (built_of_new p hnew).valid)).length) :
    let site := (Join.sites (program p (built_of_new p hnew).valid)).get i
    Minerva.Process.Scoped.Prefix.output
        (JoinEncoding.completionPorts (program p (built_of_new p hnew).valid) i).producer ∈
      Minerva.Process.Scoped.consumed word ↔
      state.joined.val[site.target.val]'(by
        rw [encoded.fits.shaped.joined]
        exact site.target.isLt) = true := by
  have spent := JoinEncoding.completion_retired_iff_joined
    ((joinLinear_iff p hnew).mp hlin) path represented i
  rw [← encoded.state] at spent
  exact spent

end Minerva.Verification.KripkeJoinCompletion

/-- info: 'Minerva.Verification.KripkeJoinCompletion.completion_check_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinCompletion.completion_check_iff
/-- info: 'Minerva.Verification.KripkeJoinCompletion.completion_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinCompletion.completion_valid
/-- info: 'Minerva.Verification.KripkeJoinCompletion.completion_run_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinCompletion.completion_run_contract
/-- info: 'Minerva.Verification.KripkeJoinCompletion.completion_collected_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinCompletion.completion_collected_iff
/-- info: 'Minerva.Verification.KripkeJoinCompletion.completion_retired_iff_spent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinCompletion.completion_retired_iff_spent

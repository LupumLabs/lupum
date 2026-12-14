import Minerva.Verification.Issy.LifecycleRuntimePath

namespace Minerva.Verification.Issy.LifecycleRuntimePathExamples

open Aeneas Aeneas.Std issy_lifecycle release.borrowed
open Minerva.Verification.Issy LifecycleRuntimePath

def replacements : Slice U32 := ⟨[9#u32], by scalar_tac⟩

def failure : ReleaseResource Bool U32 where
  try_release ready resource := if ready then .fail .panic else .ok (.Retryable true, resource)

def divergence : ReleaseResource Bool U32 where
  try_release ready resource := if ready then .div else .ok (.Retryable true, resource)

def first : Input Unit Bool :=
  ((fun value => value), 1#u32, (), 3#u32, false, (), ⟨.Retiring 1#u32, none, ()⟩, 0#usize)

def second : Input Unit Bool :=
  ((fun value => value), 1#u32, (), 9#u32, true, (), ⟨.Retiring 1#u32, none, ()⟩, 1#usize)

private theorem advance : (0#usize + 1#usize : Result Usize) = .ok 1#usize := by
  obtain ⟨next, returned, value⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have same : next = 1#usize := by scalar_tac
  simpa [same] using returned

theorem failure_prefix :
    (AeneasLoop.system (body failure replacements)).Path [first] first second := by
  apply MinervaOrder.Spine.LTS.Path.cons ?_ (.nil _)
  refine ⟨rfl, ?_⟩
  apply (continue_iff failure replacements (fun value => value) 1#u32 ()
    3#u32 false none 0#usize (by decide) second).mpr
  exact ⟨true, 3#u32, 1#usize, by decide, rfl, advance, rfl, rfl⟩

theorem failure_stop : body failure replacements second = .fail .panic := by
  simp [body, second, scheduled_retry.finish_scheduled_loop.body,
    LifecycleRuntime.backend_failure failure 1#u32 () 9#u32 true none .panic rfl]

theorem failure_erasure :
    scheduled_retry.finish_scheduled failure ⟨1#u32, (), ⟨3#u32, false⟩, ()⟩
      ⟨.Retiring 1#u32, none, ()⟩ replacements = .fail .panic := by
  exact schedule_erasure failure replacements 1#u32 () 3#u32 false
    ⟨.Retiring 1#u32, none, ()⟩ (result := .fail .panic) failure_prefix failure_stop

theorem divergence_prefix :
    (AeneasLoop.system (body divergence replacements)).Path [first] first second := by
  apply MinervaOrder.Spine.LTS.Path.cons ?_ (.nil _)
  refine ⟨rfl, ?_⟩
  apply (continue_iff divergence replacements (fun value => value) 1#u32 ()
    3#u32 false none 0#usize (by decide) second).mpr
  exact ⟨true, 3#u32, 1#usize, by decide, rfl, advance, rfl, rfl⟩

theorem divergence_stop : body divergence replacements second = .div := by
  simp [body, second, scheduled_retry.finish_scheduled_loop.body,
    LifecycleRuntime.divergence divergence 1#u32 () 9#u32 true none rfl]

theorem divergence_erasure :
    scheduled_retry.finish_scheduled divergence ⟨1#u32, (), ⟨3#u32, false⟩, ()⟩
      ⟨.Retiring 1#u32, none, ()⟩ replacements = .div := by
  exact schedule_erasure divergence replacements 1#u32 () 3#u32 false
    ⟨.Retiring 1#u32, none, ()⟩ (result := .div) divergence_prefix divergence_stop

def retryProvider : ReleaseResource Bool U32 where
  try_release capability resource := .ok (.Retryable capability, resource)

def exhausted : Input Unit Bool :=
  ((fun value => value), 1#u32, (), 9#u32, false, (), ⟨.Retiring 1#u32, none, ()⟩, 1#usize)

theorem retry_prefix :
    (AeneasLoop.system (body retryProvider replacements)).Path [first] first exhausted := by
  apply MinervaOrder.Spine.LTS.Path.cons ?_ (.nil _)
  refine ⟨rfl, ?_⟩
  apply (continue_iff retryProvider replacements (fun value => value) 1#u32 ()
    3#u32 false none 0#usize (by decide) exhausted).mpr
  exact ⟨false, 3#u32, 1#usize, by decide, rfl, advance, rfl, rfl⟩

theorem retry_stop : body retryProvider replacements exhausted =
    .ok (.done (.Retryable ⟨1#u32, (), ⟨9#u32, false⟩, ()⟩,
      ⟨.Retiring 1#u32, none, ()⟩, fun final => match final with
        | .Retryable pending => pending.release.resource | _ => 9#u32)) := by
  have finished : 1#usize = Slice.len replacements := by
    simp [replacements, Slice.len]
    scalar_tac
  simp [body, exhausted, scheduled_retry.finish_scheduled_loop.body, finished,
    LifecycleRuntime.retry retryProvider 1#u32 () 9#u32 9#u32 false false none rfl]
  funext final
  cases final <;> rfl

def completeProvider : ReleaseResource Bool U32 where
  try_release _ resource := .ok (.Released, resource)

def uncertainProvider : ReleaseResource Bool U32 where
  try_release capability resource := .ok (.Uncertain capability, resource)

theorem released_no_continuation (after : Input Unit Bool) :
    body completeProvider replacements first ≠ .ok (.cont after) := by
  intro continued
  obtain ⟨_, _, _, _, returned, _⟩ :=
    (continue_iff completeProvider replacements (fun value => value) 1#u32 ()
      3#u32 false none 0#usize (by decide) after).mp continued
  simp [completeProvider] at returned

theorem uncertain_no_continuation (after : Input Unit Bool) :
    body uncertainProvider replacements first ≠ .ok (.cont after) := by
  intro continued
  obtain ⟨_, _, _, _, returned, _⟩ :=
    (continue_iff uncertainProvider replacements (fun value => value) 1#u32 ()
      3#u32 false none 0#usize (by decide) after).mp continued
  simp [uncertainProvider] at returned

end Minerva.Verification.Issy.LifecycleRuntimePathExamples

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePathExamples.failure_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePathExamples.failure_prefix

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePathExamples.failure_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePathExamples.failure_stop

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePathExamples.failure_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePathExamples.failure_erasure

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePathExamples.divergence_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePathExamples.divergence_prefix

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePathExamples.divergence_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePathExamples.divergence_stop

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePathExamples.divergence_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePathExamples.divergence_erasure

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePathExamples.retry_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePathExamples.retry_prefix

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePathExamples.retry_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePathExamples.retry_stop

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePathExamples.released_no_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePathExamples.released_no_continuation

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePathExamples.uncertain_no_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePathExamples.uncertain_no_continuation

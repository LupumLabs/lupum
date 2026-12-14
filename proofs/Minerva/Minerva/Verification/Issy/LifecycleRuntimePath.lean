import Minerva.Verification.Issy.AeneasLoop
import Minerva.Verification.Issy.LifecycleRuntime

/-!
Paths through the generated schedule body retain its complete continuation state.
The word excludes the final body, which has a separate done, failure or divergence
equation. These are generated-model boundaries, not native I/O histories or
external settlement evidence.
-/

namespace Minerva.Verification.Issy.LifecycleRuntimePath

open Aeneas Aeneas.Std Aeneas.Std.WP issy_lifecycle release.borrowed
open Minerva.Verification.Issy

abbrev Input (S X : Type) :=
  (U32 → U32) × U32 × S × U32 × X × Unit × runtime.Runtime × Usize

abbrev Output (S X : Type) :=
  runtime.Finish S (Borrowed U32 X) × runtime.Runtime ×
    (runtime.Finish S (Borrowed U32 X) → U32)

def body {S X : Type} (operation : ReleaseResource X U32) (replacements : Slice U32)
    (input : Input S X) : Result (ControlFlow (Input S X) (Output S X)) :=
  let (back, owner, state, resource, capability, brand, runtime, next) := input
  scheduled_retry.finish_scheduled_loop.body operation replacements
    back owner state resource capability brand runtime next

def cursor {S X : Type} (input : Input S X) : Usize := input.2.2.2.2.2.2.2

def Valid {S X : Type} (replacements : Slice U32) (input : Input S X) : Prop :=
  let (_, owner, _, _, _, _, runtime, next) := input
  runtime.slot = .Retiring owner ∧ next.val ≤ replacements.val.length

attribute [local irreducible]
  runtime.RetiringIdSBorrowed.try_finish_resource
  runtime.Retiring0SBorrowed.resource_mut

private theorem index_eq (row : Slice U32) (index : Usize) (inside : index.val < row.val.length) :
    Slice.index_usize row index = .ok row.val[index.val] := by
  obtain ⟨value, equation, rfl⟩ := spec_imp_exists (Slice.index_usize_spec row index inside)
  exact equation

theorem continue_iff {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (back : U32 → U32) (owner : U32) (state : S)
    (resource : U32) (capability : X) (queued : Option protocol.Event) (next : Usize)
    (within : next.val ≤ replacements.val.length) (after : Input S X) :
    body operation replacements
      (back, owner, state, resource, capability, (), ⟨.Retiring owner, queued, ()⟩, next) =
        .ok (.cont after) ↔
    ∃ (remaining : X) (changed : U32) (next' : Usize), ∃ inside : next.val < replacements.val.length,
      operation.try_release capability resource = .ok (.Retryable remaining, changed) ∧
      (next + 1#usize : Result Usize) = .ok next' ∧ next'.val = next.val + 1 ∧
      after = (back, owner, state, replacements.val[next.val], remaining, (),
        ⟨.Retiring owner, queued, ()⟩, next') := by
  unfold body scheduled_retry.finish_scheduled_loop.body
  dsimp only
  cases attempted : operation.try_release capability resource with
  | fail error =>
    simp [LifecycleRuntime.backend_failure operation owner state resource capability queued error attempted]
  | div =>
    simp [LifecycleRuntime.divergence operation owner state resource capability queued attempted]
  | ok pair =>
    obtain ⟨attempt, changed⟩ := pair
    cases attempt with
    | Released =>
      simp [LifecycleRuntime.released operation owner state resource changed capability queued attempted]
    | Uncertain remaining =>
      simp [LifecycleRuntime.uncertain operation owner state resource changed capability remaining queued attempted]
    | Retryable remaining =>
      rw [LifecycleRuntime.retry operation owner state resource changed capability remaining queued attempted]
      simp only [bind_tc_ok, uncurry_apply_pair]
      split_ifs with exhausted
      · have exhausted : next = Slice.len replacements := exhausted
        simp [exhausted]
      · have exhausted : next ≠ Slice.len replacements := exhausted
        have inside : next.val < replacements.val.length := by scalar_tac
        obtain ⟨next', increment, value⟩ := spec_imp_exists
          (Usize.add_spec (x := next) (y := 1#usize) (by have := replacements.property; scalar_tac))
        have value' : next'.val = next.val + 1 := by simpa using value
        simp [index_eq replacements next inside,
          LifecycleRuntime.resource_mut_exact owner state changed remaining, increment,
          value', inside, eq_comm]

theorem continue_preserves {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) {before after : Input S X}
    (admitted : Valid replacements before)
    (continued : body operation replacements before = .ok (.cont after)) :
    Valid replacements after ∧ (cursor after).val = (cursor before).val + 1 := by
  rcases before with ⟨back, owner, state, resource, capability, ⟨⟩, ⟨slot, queued, ⟨⟩⟩, next⟩
  change slot = .Retiring owner ∧ next.val ≤ replacements.val.length at admitted
  rcases admitted with ⟨rfl, within⟩
  obtain ⟨remaining, changed, next', inside, _, _, value, rfl⟩ :=
    (continue_iff operation replacements back owner state resource capability queued next within after).mp continued
  exact ⟨⟨rfl, by omega⟩, value⟩

theorem path_cursor {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) {word : List (Input S X)} {first last : Input S X}
    (path : (AeneasLoop.system (body operation replacements)).Path word first last) :
    Valid replacements first →
      Valid replacements last ∧ (cursor last).val = (cursor first).val + word.length := by
  induction path with
  | nil => intro admitted; exact ⟨admitted, by simp⟩
  | cons step _ ih =>
    intro admitted
    obtain ⟨nextValid, advanced⟩ := continue_preserves operation replacements admitted step.2
    obtain ⟨lastValid, distance⟩ := ih nextValid
    exact ⟨lastValid, by simp only [List.length_cons]; omega⟩

theorem path_bound {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) {word : List (Input S X)} {first last : Input S X}
    (path : (AeneasLoop.system (body operation replacements)).Path word first last)
    (admitted : Valid replacements first) :
    word.length ≤ replacements.val.length - (cursor first).val := by
  obtain ⟨validLast, distance⟩ := path_cursor operation replacements path admitted
  have within : (cursor last).val ≤ replacements.val.length := validLast.2
  omega

theorem exists_path {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (first : Input S X) (admitted : Valid replacements first) :
    ∃ word last result, (AeneasLoop.system (body operation replacements)).Path word first last ∧
      Valid replacements last ∧ body operation replacements last = AeneasLoop.stop result ∧
      word.length ≤ replacements.val.length - (cursor first).val := by
  apply AeneasLoop.exists_path (body operation replacements)
    (fun input => replacements.val.length - (cursor input).val) (Valid replacements) ?_ first admitted
  intro before after validBefore continued
  obtain ⟨validAfter, advanced⟩ := continue_preserves operation replacements validBefore continued
  have within : (cursor after).val ≤ replacements.val.length := validAfter.2
  exact ⟨validAfter, by omega⟩

theorem loop_erasure {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (back : U32 → U32) (owner : U32) (state : S)
    (resource : U32) (capability : X) (live : runtime.Runtime) (next : Usize)
    {word : List (Input S X)} {last : Input S X} {result : Result (Output S X)}
    (path : (AeneasLoop.system (body operation replacements)).Path word
      (back, owner, state, resource, capability, (), live, next) last)
    (ended : body operation replacements last = AeneasLoop.stop result) :
    scheduled_retry.finish_scheduled_loop operation back owner state resource capability ()
      live replacements next = result := by
  exact AeneasLoop.erasure path ended

theorem schedule_erasure {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (owner : U32) (state : S) (resource : U32)
    (capability : X) (live : runtime.Runtime)
    {word : List (Input S X)} {last : Input S X} {result : Result (Output S X)}
    (path : (AeneasLoop.system (body operation replacements)).Path word
      ((fun value => value), owner, state, resource, capability, (), live, 0#usize) last)
    (ended : body operation replacements last = AeneasLoop.stop result) :
    scheduled_retry.finish_scheduled operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ live replacements = (do
        let (finish, finalRuntime, back) ← result
        .ok (finish, fun final => runtime.Retiring.mk owner state ⟨back final, capability⟩ (),
          finalRuntime)) := by
  rw [scheduled_retry.finish_scheduled]
  dsimp only
  rw [loop_erasure operation replacements (fun value => value)
    owner state resource capability live 0#usize path ended]

theorem mismatch_stop {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (back : U32 → U32) (owner : U32) (state : S)
    (resource : U32) (capability : X) (slot : protocol.Slot) (queued : Option protocol.Event)
    (next : Usize) (different : slot ≠ .Retiring owner) :
    body operation replacements
      (back, owner, state, resource, capability, (), ⟨slot, queued, ()⟩, next) =
      .ok (.done (.ReservationMismatch ⟨owner, state, ⟨resource, capability⟩, ()⟩,
        ⟨slot, queued, ()⟩, fun final => back (match final with
          | .ReservationMismatch pending => pending.release.resource | _ => resource))) := by
  simp [body, scheduled_retry.finish_scheduled_loop.body,
    LifecycleRuntime.mismatch operation slot owner state resource capability queued different]
  funext final
  cases final <;> rfl

theorem schedule_has_path {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (owner : U32) (state : S) (resource : U32)
    (capability : X) (live : runtime.Runtime) :
    ∃ word last result, (AeneasLoop.system (body operation replacements)).Path word
      ((fun value => value), owner, state, resource, capability, (), live, 0#usize) last ∧
      body operation replacements last = AeneasLoop.stop result ∧ word.length ≤ replacements.val.length := by
  rcases live with ⟨slot, queued, ⟨⟩⟩
  by_cases matched : slot = .Retiring owner
  · subst slot
    obtain ⟨word, last, result, path, _, ended, bound⟩ := exists_path operation replacements
      ((fun value => value), owner, state, resource, capability, (), ⟨.Retiring owner, queued, ()⟩, 0#usize)
      ⟨rfl, by simp⟩
    exact ⟨word, last, result, path, ended, by simpa [cursor] using bound⟩
  · refine ⟨[], _, .ok (.ReservationMismatch ⟨owner, state, ⟨resource, capability⟩, ()⟩,
      ⟨slot, queued, ()⟩, fun final => match final with
        | .ReservationMismatch pending => pending.release.resource | _ => resource),
      .nil _, ?_, by simp⟩
    exact mismatch_stop operation replacements (fun value => value)
      owner state resource capability slot queued 0#usize matched

end Minerva.Verification.Issy.LifecycleRuntimePath

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePath.continue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePath.continue_iff

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePath.continue_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePath.continue_preserves

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePath.path_cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePath.path_cursor

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePath.path_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePath.path_bound

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePath.exists_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePath.exists_path

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePath.loop_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePath.loop_erasure

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePath.schedule_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePath.schedule_erasure

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePath.mismatch_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePath.mismatch_stop

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimePath.schedule_has_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimePath.schedule_has_path

import Minerva.Verification.Desc.ResourceRealization

/-!
Finite one-owner schedules use the existing `FrameSchedule.exec`. `Along` is
proof evidence for that execution, not a second command syntax or interpreter.
Admission covers actual successor results; it promises neither retry progress
nor a theorem about recursive clients or divergence.
-/

open Aeneas Aeneas.Std Result
open affectio

namespace Minerva.Verification.Desc.ResourceRealization.Sequence

open _root_.Desc _root_.Desc.FrameSchedule

/-- Readiness is checked at each actual successor, not a predicted successful result. -/
def ReadyAlong : Schedule 1 → Holding → Status → desc.Store → Prop
  | [], _, _, _ => True
  | (_, command) :: rest, holding, status, store =>
      Admissible store command holding status ∧
        ∀ reply output after, step command holding store = ok ((reply, output), after) →
          ReadyAlong rest output (nextStatus status reply) after

/-- The complete replies determine the authority status in execution order. -/
def statusAfter (status : Status) (replies : List (Fin 1 × Reply)) : Status :=
  replies.foldl (fun current entry => nextStatus current entry.2) status

theorem statusAfter_append (status : Status) (pre post : List (Fin 1 × Reply)) :
    statusAfter status (pre ++ post) = statusAfter (statusAfter status pre) post := by
  simp [statusAfter, List.foldl_append]

/-- Derived per-invocation facts, indexed by the existing schedule, replies and log.
Every constructor retains the actual step equation and its own store baseline.
The tail's initial realization supplies the head's realized successor and frame. -/
inductive Along (frame : List Claim) : Schedule 1 → Holding → Status → desc.Store →
    List (Fin 1 × Reply) → List Block → Holding → desc.Store → Prop where
  | nil {holding status store} (owned : Realizes store holding status frame) :
      Along frame [] holding status store [] [] holding store
  | cons {i command rest holding status store reply output middle replies log final after}
      (owned : Realizes store holding status frame)
      (admitted : Admissible store command holding status)
      (executed : step command holding store = ok ((reply, output), middle))
      (trace : middle.trace.val = store.trace.val ++ emitted holding status reply)
      (saved : Saved holding reply)
      (refused : StartupRefusal reply → middle = store ∧ output = holding)
      (tail : Along frame rest output (nextStatus status reply) middle replies log final after) :
      Along frame ((i, command) :: rest) holding status store ((i, reply) :: replies)
        ((holding.key, emitted holding status reply) :: log) final after

theorem Along.start {frame : List Claim} {schedule : Schedule 1} {holding final : Holding}
    {status : Status} {store after : desc.Store} {replies : List (Fin 1 × Reply)} {log : List Block}
    (history : Along frame schedule holding status store replies log final after) :
    Realizes store holding status frame := by
  cases history with
  | nil owned => exact owned
  | cons owned _ _ _ _ _ _ => exact owned

theorem Along.endpoint {frame : List Claim} {schedule : Schedule 1} {holding final : Holding}
    {status : Status} {store after : desc.Store} {replies : List (Fin 1 × Reply)} {log : List Block}
    (history : Along frame schedule holding status store replies log final after) :
    Realizes after final (statusAfter status replies) frame := by
  induction history with
  | nil owned => exact owned
  | cons _ _ _ _ _ _ _ ih => exact ih

/-- Serial evidence concatenates without changing the operational order. -/
theorem Along.append {frame : List Claim} {pre post : Schedule 1}
    {holding middle final : Holding} {status : Status} {store midStore after : desc.Store}
    {r₁ r₂ : List (Fin 1 × Reply)} {l₁ l₂ : List Block}
    (first : Along frame pre holding status store r₁ l₁ middle midStore)
    (second : Along frame post middle (statusAfter status r₁) midStore r₂ l₂ final after) :
    Along frame (pre ++ post) holding status store (r₁ ++ r₂) (l₁ ++ l₂) final after := by
  induction first with
  | nil _ => exact second
  | cons owned admitted executed trace saved refused tail ih =>
      exact .cons owned admitted executed trace saved refused (ih second)

private theorem update_single (holding output : Holding) (i : Fin 1) :
    Function.update (fun _ : Fin 1 => holding) i output = fun _ => output := by
  funext j
  have : j = i := Subsingleton.elim _ _
  subst j
  simp

/-- The derived history certifies the original runner, with its exact replies and log. -/
theorem Along.exec_eq {frame : List Claim} {schedule : Schedule 1} {holding final : Holding}
    {status : Status} {store after : desc.Store} {replies : List (Fin 1 × Reply)} {log : List Block}
    (history : Along frame schedule holding status store replies log final after) :
    exec schedule (fun _ => holding) store = ok ((replies, log, fun _ => final), after) := by
  induction history with
  | nil _ => rfl
  | @cons i command rest holding status store reply output middle replies log final after
      owned admitted executed trace saved refused tail ih =>
      have later : exec rest (Function.update (fun _ : Fin 1 => holding) i output) middle =
          ok ((replies, log, fun _ => final), after) := by
        simpa only [update_single] using ih
      have call := exec_cons_of (i := i) executed later
      simpa only [appended_eq trace] using call

private theorem run_along (schedule : Schedule 1) {holding : Holding} {status : Status}
    {store : desc.Store} {frame : List Claim} (owned : Realizes store holding status frame)
    (ready : ReadyAlong schedule holding status store) :
    ∃ replies log final after,
      exec schedule (fun _ => holding) store = ok ((replies, log, fun _ => final), after) ∧
      Along frame schedule holding status store replies log final after := by
  induction schedule generalizing holding status store with
  | nil => exact ⟨[], [], holding, store, rfl, .nil owned⟩
  | cons entry rest ih =>
      obtain ⟨i, command⟩ := entry
      obtain ⟨reply, output, middle, executed, renewed, trace, saved, refused⟩ :=
        step_realizes owned command ready.1
      obtain ⟨replies, log, final, after, later, history⟩ :=
        ih renewed (ready.2 reply output middle executed)
      have later' : exec rest (Function.update (fun _ : Fin 1 => holding) i output) middle =
          ok ((replies, log, fun _ => final), after) := by
        simpa only [update_single] using later
      have call := exec_cons_of (i := i) executed later'
      rw [appended_eq trace] at call
      exact ⟨_, _, final, after, call, .cons owned ready.1 executed trace saved refused history⟩

/-- Admission and current realization produce an actual finite execution. Outer
`ok` means the runner returned; individual replies may be startup/domain refusals
or committed faults. All intermediate facts are derived in `Along`. -/
theorem exec_realizes (schedule : Schedule 1) {holding : Holding} {status : Status}
    {store : desc.Store} {frame : List Claim} (owned : Realizes store holding status frame)
    (ready : ReadyAlong schedule holding status store) :
    ∃ replies log final after,
      exec schedule (fun _ => holding) store = ok ((replies, log, fun _ => final), after) ∧
      Along frame schedule holding status store replies log final after ∧
      Realizes after final (statusAfter status replies) frame ∧
      after.trace.val = store.trace.val ++ flatten log := by
  obtain ⟨replies, log, final, after, executed, history⟩ := run_along schedule owned ready
  exact ⟨replies, log, final, after, executed, history, history.endpoint,
    (trace_eq_flatten schedule _ _ store after replies log owned.frame.invariant.shape executed).2⟩

/-- An observed execution is the same concrete run supplied by the realization theorem. -/
theorem realizes_of_exec {schedule : Schedule 1} {holding final : Holding} {status : Status}
    {store after : desc.Store} {frame : List Claim} {replies : List (Fin 1 × Reply)} {log : List Block}
    (owned : Realizes store holding status frame) (ready : ReadyAlong schedule holding status store)
    (executed : exec schedule (fun _ => holding) store =
      ok ((replies, log, fun _ => final), after)) :
    Along frame schedule holding status store replies log final after ∧
      Realizes after final (statusAfter status replies) frame ∧
      after.trace.val = store.trace.val ++ flatten log := by
  obtain ⟨r, l, q, s, call, history, endpoint, trace⟩ := exec_realizes schedule owned ready
  have same := call.symm.trans executed
  simp only [Result.ok.injEq, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, eqHolding⟩, rfl⟩ := same
  have eqFinal : q = final := congrFun eqHolding 0
  subst final
  exact ⟨history, endpoint, trace⟩

/-- A pure selector receives the actual complete prefix result, including its
returned holding, derived status and endpoint store. The selected existing
schedule starts at that endpoint; no predicted tail or new evaluator is used.
This Lean-level selector may inspect ghost/private data. Its public native
implementability is a separate obligation, not a conclusion of this theorem. -/
theorem exec_selected_tail (pre : Schedule 1) {holding : Holding} {status : Status}
    {store : desc.Store} {frame : List Claim}
    (select : List (Fin 1 × Reply) → List Block → Holding → Status → desc.Store → Schedule 1)
    (owned : Realizes store holding status frame) (ready : ReadyAlong pre holding status store)
    (tailReady : ∀ r l q s,
      exec pre (fun _ => holding) store = ok ((r, l, fun _ => q), s) →
      ReadyAlong (select r l q (statusAfter status r) s) q (statusAfter status r) s) :
    ∃ r₁ l₁ q₁ s₁ r₂ l₂ q₂ s₂,
      let post := select r₁ l₁ q₁ (statusAfter status r₁) s₁
      exec pre (fun _ => holding) store = ok ((r₁, l₁, fun _ => q₁), s₁) ∧
      exec post (fun _ => q₁) s₁ = ok ((r₂, l₂, fun _ => q₂), s₂) ∧
      exec (pre ++ post) (fun _ => holding) store =
        ok ((r₁ ++ r₂, l₁ ++ l₂, fun _ => q₂), s₂) ∧
      Along frame (pre ++ post) holding status store (r₁ ++ r₂) (l₁ ++ l₂) q₂ s₂ ∧
      Realizes s₂ q₂ (statusAfter status (r₁ ++ r₂)) frame ∧
      s₂.trace.val = store.trace.val ++ flatten l₁ ++ flatten l₂ := by
  obtain ⟨r₁, l₁, q₁, s₁, first, history₁, owned₁, trace₁⟩ := exec_realizes pre owned ready
  obtain ⟨r₂, l₂, q₂, s₂, second, history₂, owned₂, trace₂⟩ :=
    exec_realizes (select r₁ l₁ q₁ (statusAfter status r₁) s₁) owned₁ (tailReady _ _ _ _ first)
  refine ⟨r₁, l₁, q₁, s₁, r₂, l₂, q₂, s₂, first, second,
    exec_append_of pre _ first second, history₁.append history₂, ?_, ?_⟩
  · simpa only [statusAfter_append] using owned₂
  · rw [trace₂, trace₁, List.append_assoc]

/-- An actual advance of a framed other key preserves this holding's status.
The live case reorients the existing ownership context; the consumed case uses
its terminal certificate and the actual step equation, not only a refused view.
This is a separate continuation, not a multi-slot realization redesign. -/
theorem other_advance_realizes {store : desc.Store} {holding : Holding} {status : Status}
    {other : Claim} {frame : List Claim}
    (owned : Realizes store holding status (other :: frame))
    (different : other.handle.key.val ≠ holding.key.val) :
    ∃ result after,
      step .advance (.handle other.handle) store =
        ok ((.advance result, Holding.ofAdvance other.handle result), after) ∧
      after.trace = store.trace ∧
      match result with
      | .Err _ => Realizes after holding status (other :: frame)
      | .Ok renewed => Realizes after holding status ({ handle := renewed, state := other.state } :: frame) := by
  cases status with
  | live state =>
      have moving : Owns store (other :: { handle := owner holding, state } :: frame) :=
        owned.perm (List.Perm.swap _ _ _)
      obtain ⟨result, after, call, post⟩ := moving.advance
      have trace := (advance_realizes moving call).2
      refine ⟨result, after, by simp [step, call], trace, ?_⟩
      cases result with
      | Err _ => subst after; exact owned
      | Ok renewed => exact post.1.perm (List.Perm.swap _ _ _)
  | consumed =>
      obtain ⟨result, after, call, post⟩ := owned.1.advance
      have trace := (advance_realizes owned.1 call).2
      have executed : step .advance (.handle other.handle) store =
          ok ((.advance result, Holding.ofAdvance other.handle result), after) := by
        simp [step, call]
      have certificate := consumed_frame_step (other := .handle other.handle)
        owned.2 owned.1.invariant.shape different executed
      refine ⟨result, after, executed, trace, ?_⟩
      cases result with
      | Err _ => subst after; exact owned
      | Ok renewed => exact ⟨post.1, certificate⟩

end Minerva.Verification.Desc.ResourceRealization.Sequence

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Sequence.ReadyAlong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Sequence.ReadyAlong

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Sequence.statusAfter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Sequence.statusAfter

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Sequence.statusAfter_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Sequence.statusAfter_append

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Sequence.Along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Sequence.Along

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Sequence.Along.start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Sequence.Along.start

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Sequence.Along.endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Sequence.Along.endpoint

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Sequence.Along.append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Sequence.Along.append

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Sequence.Along.exec_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Sequence.Along.exec_eq

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Sequence.exec_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Sequence.exec_realizes

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Sequence.realizes_of_exec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Sequence.realizes_of_exec

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Sequence.exec_selected_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Sequence.exec_selected_tail

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Sequence.other_advance_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Sequence.other_advance_realizes

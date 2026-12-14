import Minerva.Process.Scoped.Offers

/-!
# Exact component/peer cuts of closed scoped reductions

The active closures retain their component or peer side while allocation history
is stored once. Cross events record the actual resolved subject and payload.
Matching is exactly the existing subject equality, with no additional policy.
Erasure covers every raw reduction and retains finite execution bounds.
-/

namespace Minerva.Process.Scoped.Zipper

open Minerva.Process
open MinervaOrder.Spine

/-- Two active partitions with one complete shared allocation inventory. -/
structure Cut where
  component : Multiset Scoped.Closure
  peer : Multiset Scoped.Closure
  allocated : Multiset Scoped.Origin

/-- Forget the active partition without duplicating shared allocation history. -/
def Cut.erase (z : Cut) : Scoped.State :=
  ⟨z.component + z.peer, z.allocated⟩

/-- Local actions and both crossing directions retain their concrete metadata. -/
inductive Event
  | component (a : Scoped.Action)
  | peer (a : Scoped.Action)
  | send (output : Scoped.OutputId) (input : Scoped.InputId)
      (subject payload : Scoped.Origin)
  | receive (output : Scoped.OutputId) (input : Scoped.InputId)
      (subject payload : Scoped.Origin)
  deriving DecidableEq

/-- The original occurrence label of a partitioned reduction. -/
def Event.action : Event → Scoped.Action
  | .component a => a
  | .peer a => a
  | .send output input _ _ => .communicate output input
  | .receive output input _ _ => .communicate output input

/-- Local steps use the entire shared inventory. A cross step consumes the real
closures and forwards the sender's actual payload to the recipient continuation. -/
inductive Step : Cut → Event → Cut → Prop
  | component {before : Cut} {next : Scoped.State} {a : Scoped.Action}
      (step : Scoped.Step ⟨before.component, before.allocated⟩ a next) :
      Step before (.component a) ⟨next.active, before.peer, next.allocated⟩
  | peer {before : Cut} {next : Scoped.State} {a : Scoped.Action}
      (step : Scoped.Step ⟨before.peer, before.allocated⟩ a next) :
      Step before (.peer a) ⟨before.component, next.active, next.allocated⟩
  | send {n m : ℕ} (output : Scoped.OutputId) (input : Scoped.InputId)
      (subject payload : Fin n) (receiver : Fin m)
      (left : Scoped.Process n) (right : Scoped.Process (m + 1))
      (sender : Scoped.Environment n) (recipient : Scoped.Environment m)
      (component peer : Multiset Scoped.Closure) (allocated : Multiset Scoped.Origin)
      (matching : sender subject = recipient receiver) :
      Step ⟨.output output subject payload left sender ::ₘ component,
        .input input receiver right recipient ::ₘ peer, allocated⟩
        (.send output input (sender subject) (sender payload))
        ⟨(Scoped.expose left sender).active + component,
          (Scoped.expose right (recipient.extend (sender payload))).active + peer,
          (Scoped.expose left sender).allocated +
            (Scoped.expose right (recipient.extend (sender payload))).allocated + allocated⟩
  | receive {n m : ℕ} (output : Scoped.OutputId) (input : Scoped.InputId)
      (subject payload : Fin n) (receiver : Fin m)
      (left : Scoped.Process n) (right : Scoped.Process (m + 1))
      (sender : Scoped.Environment n) (recipient : Scoped.Environment m)
      (component peer : Multiset Scoped.Closure) (allocated : Multiset Scoped.Origin)
      (matching : sender subject = recipient receiver) :
      Step ⟨.input input receiver right recipient ::ₘ component,
        .output output subject payload left sender ::ₘ peer, allocated⟩
        (.receive output input (sender subject) (sender payload))
        ⟨(Scoped.expose right (recipient.extend (sender payload))).active + component,
          (Scoped.expose left sender).active + peer,
          (Scoped.expose left sender).allocated +
            (Scoped.expose right (recipient.extend (sender payload))).allocated + allocated⟩

def system : LTS Cut Event := ⟨Step⟩

/-- Every partitioned step is an actual scoped reduction with the original label. -/
theorem Step.erase {before after : Cut} {event : Event} (step : Step before event after) :
    Scoped.Step before.erase event.action after.erase := by
  cases step with
  | @component before next a localStep =>
    simpa [Cut.erase, Event.action, Scoped.State.merge] using
      localStep.frame ⟨before.peer, 0⟩
  | @peer before next a localStep =>
    simpa [Cut.erase, Event.action, Scoped.State.merge, add_comm] using
      localStep.frame ⟨before.component, 0⟩
  | send output input subject payload receiver left right sender recipient component peer allocated matching =>
    convert
      Scoped.Step.communicate output input subject payload receiver left right sender recipient
        ⟨component + peer, allocated⟩ matching using 1 <;>
      simp only [Cut.erase, Event.action, Scoped.State.merge, Scoped.State.pending,
        ← Multiset.singleton_add, zero_add] <;> congr 1 <;> ac_rfl
  | receive output input subject payload receiver left right sender recipient component peer allocated matching =>
    convert
      Scoped.Step.communicate output input subject payload receiver left right sender recipient
        ⟨component + peer, allocated⟩ matching using 1 <;>
      simp only [Cut.erase, Event.action, Scoped.State.merge, Scoped.State.pending,
        ← Multiset.singleton_add, zero_add] <;> congr 1 <;> ac_rfl

private theorem lift_step {z : Cut} {a : Scoped.Action} {after : Scoped.State}
    (step : Scoped.Step z.erase a after) :
    ∃ event next, event.action = a ∧ Step z event next ∧ next.erase = after := by
  rcases z with ⟨component, peer, allocated⟩
  change Scoped.Step (⟨component + peer, allocated⟩ : Scoped.State) a after at step
  generalize equation : (⟨component + peer, allocated⟩ : Scoped.State) = before at step
  cases step with
  | silent id body env frame =>
    have member : Scoped.Closure.silent id body env ∈ component + peer := by
      rw [show component + peer = _ from congrArg Scoped.State.active equation]
      simp [Scoped.State.merge, Scoped.State.pending]
    rcases Multiset.mem_add.mp member with owned | owned
    · obtain ⟨rest, equationComponent⟩ := Multiset.exists_cons_of_mem owned
      subst component
      have equationFrame : frame = ⟨rest + peer, allocated⟩ := by
        cases frame
        simpa [Scoped.State.merge, Scoped.State.pending, Multiset.cons_add] using equation.symm
      subst frame
      let nextLocal : Scoped.State := (Scoped.expose body env).merge ⟨rest, allocated⟩
      refine ⟨.component (.silent id), ⟨nextLocal.active, peer, nextLocal.allocated⟩, rfl,
        Step.component ?_, ?_⟩
      · simpa [nextLocal, Scoped.State.merge, Scoped.State.pending] using
          Scoped.Step.silent id body env ⟨rest, allocated⟩
      · simp [Cut.erase, nextLocal, Scoped.State.merge, add_assoc]
    · obtain ⟨rest, equationPeer⟩ := Multiset.exists_cons_of_mem owned
      subst peer
      have equationFrame : frame = ⟨component + rest, allocated⟩ := by
        cases frame
        simpa [Scoped.State.merge, Scoped.State.pending, Multiset.add_cons] using equation.symm
      subst frame
      let nextLocal : Scoped.State := (Scoped.expose body env).merge ⟨rest, allocated⟩
      refine ⟨.peer (.silent id), ⟨component, nextLocal.active, nextLocal.allocated⟩, rfl,
        Step.peer ?_, ?_⟩
      · simpa [nextLocal, Scoped.State.merge, Scoped.State.pending] using
          Scoped.Step.silent id body env ⟨rest, allocated⟩
      · simp [Cut.erase, nextLocal, Scoped.State.merge, add_assoc, add_comm]
  | communicate output input subject payload receiver left right sender recipient frame matching =>
    have outMember : Scoped.Closure.output output subject payload left sender ∈ component + peer := by
      rw [show component + peer = _ from congrArg Scoped.State.active equation]
      simp [Scoped.State.merge, Scoped.State.pending]
    have inMember : Scoped.Closure.input input receiver right recipient ∈ component + peer := by
      rw [show component + peer = _ from congrArg Scoped.State.active equation]
      simp [Scoped.State.merge, Scoped.State.pending]
    rcases Multiset.mem_add.mp outMember with outComponent | outPeer <;>
      rcases Multiset.mem_add.mp inMember with inComponent | inPeer
    · obtain ⟨rest, equationComponent⟩ := Multiset.exists_cons_of_mem outComponent
      have inRest : Scoped.Closure.input input receiver right recipient ∈ rest := by
        simpa [equationComponent] using inComponent
      obtain ⟨remaining, equationRest⟩ := Multiset.exists_cons_of_mem inRest
      subst component
      subst rest
      have equationFrame : frame = ⟨remaining + peer, allocated⟩ := by
        cases frame
        simpa [Scoped.State.merge, Scoped.State.pending, Multiset.cons_add] using equation.symm
      subst frame
      let nextLocal := ((Scoped.expose left sender).merge
        (Scoped.expose right (recipient.extend (sender payload)))).merge ⟨remaining, allocated⟩
      refine ⟨.component (.communicate output input),
        ⟨nextLocal.active, peer, nextLocal.allocated⟩, rfl, Step.component ?_, ?_⟩
      · simpa [nextLocal, Scoped.State.merge, Scoped.State.pending] using
          Scoped.Step.communicate output input subject payload receiver left right sender recipient
            ⟨remaining, allocated⟩ matching
      · simp [Cut.erase, nextLocal, Scoped.State.merge, add_assoc]
    · obtain ⟨componentRest, equationComponent⟩ := Multiset.exists_cons_of_mem outComponent
      obtain ⟨peerRest, equationPeer⟩ := Multiset.exists_cons_of_mem inPeer
      subst component
      subst peer
      have equationFrame : frame = ⟨componentRest + peerRest, allocated⟩ := by
        cases frame
        simpa [Scoped.State.merge, Scoped.State.pending, Multiset.cons_add,
          Multiset.add_cons, Multiset.cons_swap]
          using equation.symm
      subst frame
      refine ⟨.send output input (sender subject) (sender payload), _, rfl,
        Step.send output input subject payload receiver left right sender recipient
          componentRest peerRest allocated matching, ?_⟩
      simp [Cut.erase, Scoped.State.merge, add_assoc, add_comm, add_left_comm]
    · obtain ⟨componentRest, equationComponent⟩ := Multiset.exists_cons_of_mem inComponent
      obtain ⟨peerRest, equationPeer⟩ := Multiset.exists_cons_of_mem outPeer
      subst component
      subst peer
      have equationFrame : frame = ⟨componentRest + peerRest, allocated⟩ := by
        cases frame
        simpa [Scoped.State.merge, Scoped.State.pending, Multiset.cons_add,
          Multiset.add_cons, Multiset.cons_swap] using equation.symm
      subst frame
      refine ⟨.receive output input (sender subject) (sender payload), _, rfl,
        Step.receive output input subject payload receiver left right sender recipient
          componentRest peerRest allocated matching, ?_⟩
      simp [Cut.erase, Scoped.State.merge, add_assoc, add_comm, add_left_comm]
    · obtain ⟨rest, equationPeer⟩ := Multiset.exists_cons_of_mem outPeer
      have inRest : Scoped.Closure.input input receiver right recipient ∈ rest := by
        simpa [equationPeer] using inPeer
      obtain ⟨remaining, equationRest⟩ := Multiset.exists_cons_of_mem inRest
      subst peer
      subst rest
      have equationFrame : frame = ⟨component + remaining, allocated⟩ := by
        cases frame
        simpa [Scoped.State.merge, Scoped.State.pending, Multiset.add_cons] using equation.symm
      subst frame
      let nextLocal := ((Scoped.expose left sender).merge
        (Scoped.expose right (recipient.extend (sender payload)))).merge ⟨remaining, allocated⟩
      refine ⟨.peer (.communicate output input),
        ⟨component, nextLocal.active, nextLocal.allocated⟩, rfl, Step.peer ?_, ?_⟩
      · simpa [nextLocal, Scoped.State.merge, Scoped.State.pending] using
          Scoped.Step.communicate output input subject payload receiver left right sender recipient
            ⟨remaining, allocated⟩ matching
      · simp [Cut.erase, nextLocal, Scoped.State.merge, add_assoc, add_comm]

/-- Every raw step lifts with its actual local side or crossing metadata. -/
theorem zip_step_iff (z : Cut) (a : Scoped.Action) (after : Scoped.State) :
    Scoped.Step z.erase a after ↔
      ∃ event next, event.action = a ∧ Step z event next ∧ next.erase = after := by
  constructor
  · exact lift_step
  · rintro ⟨event, next, rfl, step, rfl⟩
    exact step.erase

theorem erase_path {before after : Cut} {events : List Event}
    (path : system.Path events before after) :
    Scoped.system.Path (events.map Event.action) before.erase after.erase := by
  induction path with
  | nil => exact .nil _
  | cons first _ ih => exact .cons first.erase ih

private theorem lift_path {z : Cut} {word : List Scoped.Action} {after : Scoped.State}
    (path : Scoped.system.Path word z.erase after) :
    ∃ events next, events.map Event.action = word ∧ system.Path events z next ∧ next.erase = after := by
  generalize equation : z.erase = before at path
  induction path generalizing z with
  | nil => exact ⟨[], z, rfl, .nil _, equation⟩
  | @cons a before middle after word first _ ih =>
    rw [← equation] at first
    obtain ⟨event, next, ha, hstep, herase⟩ := lift_step first
    obtain ⟨events, finish, hword, hpath, hfinish⟩ := ih herase
    exact ⟨event :: events, finish, by simp [ha, hword], .cons hstep hpath, hfinish⟩

/-- Complete path correspondence keeps a list of concrete events over the raw word. -/
theorem zip_path_iff (z : Cut) (word : List Scoped.Action) (after : Scoped.State) :
    Scoped.system.Path word z.erase after ↔
      ∃ events next, events.map Event.action = word ∧ system.Path events z next ∧ next.erase = after := by
  constructor
  · exact lift_path
  · rintro ⟨events, next, rfl, path, rfl⟩
    exact erase_path path

/-- Terminality is reflected as well as preserved by forgetting the partition. -/
theorem terminal_iff (z : Cut) : system.Terminal z ↔ Scoped.system.Terminal z.erase := by
  constructor
  · intro terminal a after step
    obtain ⟨event, next, _, hstep, _⟩ := lift_step step
    exact terminal event next hstep
  · intro terminal event next step
    exact terminal event.action next.erase step.erase

/-- Readiness has exactly the two local cases and both raw matching cross cases. -/
theorem enabled_iff (z : Cut) :
    z.erase.enabled = true ↔
      (∃ a next, Scoped.Step ⟨z.component, z.allocated⟩ a next) ∨
      (∃ a next, Scoped.Step ⟨z.peer, z.allocated⟩ a next) ∨
      (∃ output ∈ (⟨z.component, z.allocated⟩ : Scoped.State).offers,
        ∃ input ∈ (⟨z.peer, z.allocated⟩ : Scoped.State).offers,
          output.matches input = true) ∨
      (∃ output ∈ (⟨z.peer, z.allocated⟩ : Scoped.State).offers,
        ∃ input ∈ (⟨z.component, z.allocated⟩ : Scoped.State).offers,
          output.matches input = true) := by
  have h := Scoped.State.enabled_merge (⟨z.component, z.allocated⟩ : Scoped.State)
    (⟨z.peer, z.allocated⟩ : Scoped.State)
  have he : ((⟨z.component, z.allocated⟩ : Scoped.State).merge
      (⟨z.peer, z.allocated⟩ : Scoped.State)).enabled = z.erase.enabled := rfl
  rw [he] at h
  simpa only [Scoped.State.enabled_iff] using h

/-- A terminal cut has no local side reduction and neither direction can match. -/
theorem terminal_iff_locals (z : Cut) :
    system.Terminal z ↔
      Scoped.system.Terminal ⟨z.component, z.allocated⟩ ∧
      Scoped.system.Terminal ⟨z.peer, z.allocated⟩ ∧
      (∀ output ∈ (⟨z.component, z.allocated⟩ : Scoped.State).offers,
        ∀ input ∈ (⟨z.peer, z.allocated⟩ : Scoped.State).offers,
          output.matches input ≠ true) ∧
      (∀ output ∈ (⟨z.peer, z.allocated⟩ : Scoped.State).offers,
        ∀ input ∈ (⟨z.component, z.allocated⟩ : Scoped.State).offers,
          output.matches input ≠ true) := by
  rw [terminal_iff, Scoped.State.terminal_iff, ← Bool.not_eq_true, enabled_iff]
  simp [Scoped.system, LTS.Terminal]

/-- Each event consumes the existing finite scoped syntax measure. -/
theorem Step.rank_decreases {before after : Cut} {event : Event}
    (step : Step before event after) : after.erase.rank < before.erase.rank :=
  step.erase.rank_decreases

/-- Partition metadata adds no infinite administration to the finite raw machine. -/
theorem mustComplete (z : Cut) : system.MustComplete z :=
  LTS.mustComplete_of_map Cut.erase
    (fun _ _ ⟨_, step⟩ => ⟨_, step.erase⟩) z.erase.mustComplete

end Minerva.Process.Scoped.Zipper

/-- info: 'Minerva.Process.Scoped.Zipper.Step.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.Step.erase

/-- info: 'Minerva.Process.Scoped.Zipper.zip_step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.zip_step_iff

/-- info: 'Minerva.Process.Scoped.Zipper.zip_path_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.zip_path_iff

/-- info: 'Minerva.Process.Scoped.Zipper.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.terminal_iff

/-- info: 'Minerva.Process.Scoped.Zipper.enabled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.enabled_iff

/-- info: 'Minerva.Process.Scoped.Zipper.terminal_iff_locals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.terminal_iff_locals

/-- info: 'Minerva.Process.Scoped.Zipper.Step.rank_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.Step.rank_decreases

/-- info: 'Minerva.Process.Scoped.Zipper.mustComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.mustComplete

/-- info: 'Minerva.Process.Scoped.Zipper.erase_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.erase_path

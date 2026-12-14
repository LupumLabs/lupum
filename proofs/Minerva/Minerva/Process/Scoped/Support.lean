import Minerva.Process.Scoped.Basic

/-!
# Names in active closures belong to retained allocation history

An input extends its receiver environment with the sender's actual payload.
Dormant restrictions contribute no value until their continuation is exposed.
-/

namespace Minerva.Process.Scoped

def Environment.Known {n : ℕ} (env : Environment n) (world : Multiset Origin) : Prop :=
  ∀ i, env i ∈ world

theorem Environment.known_mono {n : ℕ} {env : Environment n} {before after : Multiset Origin}
    (known : env.Known before) (included : before ⊆ after) : env.Known after :=
  fun i => included (known i)

theorem Environment.extend_known {n : ℕ} {env : Environment n} {world : Multiset Origin}
    (known : env.Known world) {value : Origin} (allocated : value ∈ world) :
    (env.extend value).Known world := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact allocated
  · exact known j

def Closure.Known : Closure → Multiset Origin → Prop
  | .silent _ _ env, world => env.Known world
  | .output _ _ _ _ env, world => env.Known world
  | .input _ _ _ env, world => env.Known world

theorem Closure.known_mono {closure : Closure} {before after : Multiset Origin}
    (known : closure.Known before) (included : before ⊆ after) : closure.Known after := by
  cases closure <;> exact Environment.known_mono known included

def State.Known (state : State) : Prop :=
  ∀ closure ∈ state.active, closure.Known state.allocated

theorem expose_known {n : ℕ} (process : Process n) (env : Environment n)
    (world : Multiset Origin) (known : env.Known world) :
    ∀ closure ∈ (expose process env).active,
      closure.Known (world + (expose process env).allocated) := by
  induction process generalizing world with
  | zero => simp [expose]
  | parallel left right ihLeft ihRight =>
      intro closure member
      rcases Multiset.mem_add.mp member with member | member
      · apply Closure.known_mono (ihLeft env world known closure member)
        intro origin present
        rcases Multiset.mem_add.mp present with old | fresh
        · exact Multiset.mem_add.mpr (Or.inl old)
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl fresh)))
      · apply Closure.known_mono (ihRight env world known closure member)
        intro origin present
        rcases Multiset.mem_add.mp present with old | fresh
        · exact Multiset.mem_add.mpr (Or.inl old)
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr fresh)))
  | restrict origin body ih =>
      have extended : (env.extend origin).Known (origin ::ₘ world) :=
        Environment.extend_known
          (Environment.known_mono known (fun _ h => Multiset.mem_cons_of_mem h)) (by simp)
      intro closure member
      have result := ih (env.extend origin) (origin ::ₘ world) extended closure member
      simpa [expose, Multiset.cons_add, Multiset.add_cons] using result
  | silent => simpa [expose, State.pending, Closure.Known] using known
  | output => simpa [expose, State.pending, Closure.Known] using known
  | input => simpa [expose, State.pending, Closure.Known] using known

theorem expose_merge_known {n : ℕ} (process : Process n) (env : Environment n) (frame : State)
    (known : env.Known frame.allocated) (frame_known : frame.Known) :
    ((expose process env).merge frame).Known := by
  intro closure member
  rcases Multiset.mem_add.mp member with member | member
  · simpa [State.merge, add_comm] using expose_known process env frame.allocated known closure member
  · exact Closure.known_mono (frame_known closure member) (by
      intro origin allocated
      exact Multiset.mem_add.mpr (Or.inr allocated))

theorem Step.known {before after : State} {action : Action} (step : Step before action after)
    (known : before.Known) : after.Known := by
  cases step with
  | silent id body env frame =>
      have active : env.Known frame.allocated ∧ frame.Known := by
        simpa [State.Known, State.merge, State.pending, Closure.Known] using known
      exact expose_merge_known body env frame active.1 active.2
  | communicate output input subject payload receiver left right sender recipient frame compatible =>
      have active : sender.Known frame.allocated ∧ recipient.Known frame.allocated ∧ frame.Known := by
        simpa [State.Known, State.merge, State.pending, Closure.Known, and_assoc] using known
      have received := Environment.extend_known active.2.1 (active.1 payload)
      have right_known := expose_merge_known right (recipient.extend (sender payload)) frame received active.2.2
      have sender_known : sender.Known ((expose right (recipient.extend (sender payload))).merge frame).allocated :=
        Environment.known_mono active.1 (fun _ member => Multiset.mem_add.mpr (Or.inr member))
      simpa [State.merge_assoc] using
        expose_merge_known left sender _ sender_known right_known

theorem Source.initial_known (source : Source) : source.initial.Known := by
  have known : Environment.Known (Fin.elim0 : Environment 0) 0 := fun i => Fin.elim0 i
  simpa [Source.initial, State.Known] using expose_known source.process Fin.elim0 0 known

theorem path_known {before after : State} {word : List Action}
    (path : system.Path word before after) (known : before.Known) : after.Known := by
  induction path with
  | nil => exact known
  | cons first _ ih => exact ih (first.known known)

theorem Source.run_known (source : Source) {state : State} {word : List Action}
    (path : system.Path word source.initial state) : state.Known :=
  path_known path source.initial_known

end Minerva.Process.Scoped

/-- info: 'Minerva.Process.Scoped.Environment.known_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Environment.known_mono

/-- info: 'Minerva.Process.Scoped.Environment.extend_known' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Environment.extend_known

/-- info: 'Minerva.Process.Scoped.Closure.known_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Closure.known_mono

/-- info: 'Minerva.Process.Scoped.expose_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.expose_known

/-- info: 'Minerva.Process.Scoped.expose_merge_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.expose_merge_known

/-- info: 'Minerva.Process.Scoped.Step.known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Step.known

/-- info: 'Minerva.Process.Scoped.Source.initial_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Source.initial_known

/-- info: 'Minerva.Process.Scoped.Source.run_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Source.run_known

/-- info: 'Minerva.Process.Scoped.path_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.path_known

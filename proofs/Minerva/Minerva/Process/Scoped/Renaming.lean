import Minerva.Process.Scoped.Basic

/-!
# Origin renaming preserves scoped communication

A bijection renames restriction origins, retained allocation history, and every
closure environment together. Bound indices and prefix identities are unchanged.
This is equivariance of the existing closed finite reduction system; it is not
an open labelled semantics, a hiding theorem, or source-to-Rust correspondence.
-/

namespace Minerva.Process.Scoped

/-- Rename name identities while retaining binding indices and occurrence IDs. -/
def Process.rename (names : Origin ≃ Origin) {n : ℕ} : Process n → Process n
  | .zero => .zero
  | .parallel p q => .parallel (p.rename names) (q.rename names)
  | .restrict origin p => .restrict (names origin) (p.rename names)
  | .silent id p => .silent id (p.rename names)
  | .output id subject payload p => .output id subject payload (p.rename names)
  | .input id subject p => .input id subject (p.rename names)

def Environment.rename (names : Origin ≃ Origin) {n : ℕ} (env : Environment n) : Environment n :=
  names ∘ env

def Closure.rename (names : Origin ≃ Origin) : Closure → Closure
  | .silent id p env => .silent id (p.rename names) (env.rename names)
  | .output id subject payload p env =>
      .output id subject payload (p.rename names) (env.rename names)
  | .input id subject p env => .input id subject (p.rename names) (env.rename names)

def State.rename (names : Origin ≃ Origin) (state : State) : State :=
  ⟨state.active.map (Closure.rename names), state.allocated.map names⟩

theorem Process.rename_prefixes (names : Origin ≃ Origin) {n : ℕ} (p : Process n) :
    (p.rename names).prefixes = p.prefixes := by
  induction p <;> simp_all [rename, prefixes]

theorem Process.rename_origins (names : Origin ≃ Origin) {n : ℕ} (p : Process n) :
    (p.rename names).origins = p.origins.map names := by
  induction p <;> simp_all [rename, origins]

private theorem environment_extend (names : Origin ≃ Origin) {n : ℕ}
    (env : Environment n) (origin : Origin) :
    (env.extend origin).rename names = (env.rename names).extend (names origin) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem rename_merge (names : Origin ≃ Origin) (p q : State) :
    (p.merge q).rename names = (p.rename names).merge (q.rename names) := by
  simp [State.rename, State.merge]

private theorem rename_pending (names : Origin ≃ Origin) (c : Closure) :
    (State.pending c).rename names = State.pending (c.rename names) := by
  simp [State.rename, State.pending]

/-- Renaming commutes with exposure, including allocation of unguarded restrictions. -/
theorem expose_rename (names : Origin ≃ Origin) {n : ℕ} (p : Process n) (env : Environment n) :
    expose (p.rename names) (env.rename names) = (expose p env).rename names := by
  induction p with
  | zero => rfl
  | parallel p q hp hq => simp only [Process.rename, expose, hp, hq, rename_merge]
  | restrict origin p hp =>
    simp only [Process.rename, expose, ← environment_extend, hp, State.rename,
      Multiset.map_cons]
  | silent => simp [Process.rename, expose, rename_pending, Closure.rename]
  | output => simp [Process.rename, expose, rename_pending, Closure.rename]
  | input => simp [Process.rename, expose, rename_pending, Closure.rename]

private theorem process_inverse (names : Origin ≃ Origin) {n : ℕ} (p : Process n) :
    (p.rename names).rename names.symm = p := by
  induction p <;> simp_all [Process.rename]

private theorem environment_inverse (names : Origin ≃ Origin) {n : ℕ} (env : Environment n) :
    (env.rename names).rename names.symm = env := by
  funext i
  simp [Environment.rename]

private theorem closure_inverse (names : Origin ≃ Origin) (c : Closure) :
    (c.rename names).rename names.symm = c := by
  cases c <;> simp [Closure.rename, process_inverse, environment_inverse]

theorem State.rename_inverse (names : Origin ≃ Origin) (state : State) :
    (state.rename names).rename names.symm = state := by
  cases state
  simp [State.rename, Multiset.map_map, closure_inverse]

/-- The sender's renamed payload extends the same recipient continuation. -/
theorem Step.rename {before after : State} {action : Action}
    (step : Step before action after) (names : Origin ≃ Origin) :
    Step (before.rename names) action (after.rename names) := by
  cases step with
  | silent id body env frame =>
    simpa only [rename_merge, rename_pending, Closure.rename, ← expose_rename] using
      Step.silent id (body.rename names) (env.rename names) (frame.rename names)
  | communicate output input subject payload receiver left right sender recipient frame compatible =>
    have sent : (sender.rename names) payload = names (sender payload) := rfl
    have equal : (sender.rename names) subject = (recipient.rename names) receiver :=
      congrArg names compatible
    simpa only [rename_merge, rename_pending, Closure.rename, ← expose_rename,
      environment_extend, sent] using
      Step.communicate output input subject payload receiver (left.rename names) (right.rename names)
        (sender.rename names) (recipient.rename names) (frame.rename names) equal

/-- Bijectivity also reflects steps; no extra communication is introduced. -/
theorem step_rename_iff (names : Origin ≃ Origin) (before after : State) (action : Action) :
    Step (before.rename names) action (after.rename names) ↔ Step before action after := by
  constructor
  · intro step
    simpa only [system, State.rename_inverse] using step.rename names.symm
  · exact fun step => step.rename names

/-- Exact correspondence of all successors, preserving the existing occurrence labels. -/
theorem rename_bisimulation (names : Origin ≃ Origin) :
    MinervaOrder.Spine.Bisimulation system system (fun p q => q = p.rename names) := by
  constructor
  · intro p q related action p' step
    subst q
    exact ⟨p'.rename names, step.rename names, rfl⟩
  · intro q p related action q' step
    subst q
    refine ⟨q'.rename names.symm, ?_, ?_⟩
    · simpa only [system, State.rename_inverse] using step.rename names.symm
    · exact (State.rename_inverse names.symm q').symm

private theorem rename_path {before after : State} {word : List Action}
    (path : system.Path word before after) (names : Origin ≃ Origin) :
    system.Path word (before.rename names) (after.rename names) := by
  induction path with
  | nil p => exact .nil _
  | cons step rest ih => exact .cons (Step.rename step names) ih

/-- Every finite occurrence-labelled path has the same renamed execution. -/
theorem path_rename_iff (names : Origin ≃ Origin) (before after : State) (word : List Action) :
    system.Path word (before.rename names) (after.rename names) ↔
      system.Path word before after := by
  constructor
  · intro path
    simpa only [State.rename_inverse] using rename_path path names.symm
  · exact fun path => rename_path path names

/-- Renaming retains the source's unique prefix and restriction declarations. -/
def Source.rename (names : Origin ≃ Origin) (source : Source) : Source where
  process := source.process.rename names
  prefixes_unique := by simpa only [Process.rename_prefixes] using source.prefixes_unique
  origins_unique := by
    rw [Process.rename_origins]
    exact source.origins_unique.map names.injective

theorem Source.initial_rename (names : Origin ≃ Origin) (source : Source) :
    (source.rename names).initial = source.initial.rename names := by
  have empty : Environment.rename names (Fin.elim0 : Environment 0) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  simpa only [Source.initial, Source.rename, empty] using
    expose_rename names source.process Fin.elim0

end Minerva.Process.Scoped

/-- info: 'Minerva.Process.Scoped.Process.rename_prefixes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Process.rename_prefixes
/-- info: 'Minerva.Process.Scoped.Process.rename_origins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Process.rename_origins
/-- info: 'Minerva.Process.Scoped.expose_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.expose_rename
/-- info: 'Minerva.Process.Scoped.State.rename_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.rename_inverse
/-- info: 'Minerva.Process.Scoped.Step.rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Step.rename
/-- info: 'Minerva.Process.Scoped.step_rename_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.step_rename_iff
/-- info: 'Minerva.Process.Scoped.rename_bisimulation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.rename_bisimulation
/-- info: 'Minerva.Process.Scoped.path_rename_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.path_rename_iff
/-- info: 'Minerva.Process.Scoped.Source.initial_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Source.initial_rename

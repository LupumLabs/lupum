import Minerva.Process.Scoped.Support

/-!
# Reduction decomposition for components with separate names

Knowledge is checked against each component's own allocation history. Origin
inventories include dormant restrictions, so allocation preserves separation.
Occurrence uniqueness remains a separate source invariant; decomposition does
not require distinct action labels between components.
-/

namespace Minerva.Process.Scoped

structure Isolated (left right : State) : Prop where
  left_known : left.Known
  right_known : right.Known
  origins : Disjoint left.originInventory right.originInventory

theorem Isolated.symm {left right : State} (isolated : Isolated left right) :
    Isolated right left :=
  ⟨isolated.right_known, isolated.left_known, isolated.origins.symm⟩

theorem Isolated.step_left {left next right : State} {action : Action}
    (isolated : Isolated left right) (step : Step left action next) : Isolated next right :=
  ⟨step.known isolated.left_known, isolated.right_known, step.origin_inventory ▸ isolated.origins⟩

theorem Isolated.step_right {left right next : State} {action : Action}
    (isolated : Isolated left right) (step : Step right action next) : Isolated left next :=
  (isolated.symm.step_left step).symm

private theorem no_cross_match {left right : State} (isolated : Isolated left right)
    {n m : ℕ} {output : OutputId} {input : InputId} {subject payload : Fin n}
    {receiver : Fin m} {sendBody : Process n} {receiveBody : Process (m + 1)}
    {sender : Environment n} {recipient : Environment m}
    (outMember : Closure.output output subject payload sendBody sender ∈ left.active)
    (inMember : Closure.input input receiver receiveBody recipient ∈ right.active) :
    sender subject ≠ recipient receiver := by
  intro compatible
  have sent : sender subject ∈ left.originInventory :=
    Multiset.mem_add.mpr (Or.inl (isolated.left_known _ outMember subject))
  have received : recipient receiver ∈ right.originInventory :=
    Multiset.mem_add.mpr (Or.inl (isolated.right_known _ inMember receiver))
  exact Multiset.disjoint_left.mp isolated.origins sent (compatible ▸ received)

private theorem split_silent {left right frame : State} {n : ℕ}
    (id : SilentId) (body : Process n) (env : Environment n)
    (equation : left.merge right = (State.pending (.silent id body env)).merge frame)
    (member : Closure.silent id body env ∈ left.active) :
    ∃ next, Step left (.silent id) next ∧
      (expose body env).merge frame = next.merge right := by
  obtain ⟨rest, active⟩ := Multiset.exists_cons_of_mem member
  let localFrame : State := ⟨rest, left.allocated⟩
  have leftEq : left = (State.pending (.silent id body env)).merge localFrame := by
    cases left; simp_all [State.pending, State.merge, localFrame]
  have frameEq : frame = localFrame.merge right := by
    rw [leftEq, State.merge_assoc] at equation
    cases frame; cases right
    simpa [State.pending, State.merge, localFrame] using equation.symm
  refine ⟨(expose body env).merge localFrame, ?_, ?_⟩
  · rw [leftEq]; exact .silent id body env localFrame
  · simp only [frameEq, State.merge_assoc]

private theorem split_communication {left right frame : State} {n m : ℕ}
    (output : OutputId) (input : InputId) (subject payload : Fin n) (receiver : Fin m)
    (sendBody : Process n) (receiveBody : Process (m + 1))
    (sender : Environment n) (recipient : Environment m)
    (compatible : sender subject = recipient receiver)
    (equation : left.merge right =
      ((State.pending (.output output subject payload sendBody sender)).merge
        (State.pending (.input input receiver receiveBody recipient))).merge frame)
    (outMember : Closure.output output subject payload sendBody sender ∈ left.active)
    (inMember : Closure.input input receiver receiveBody recipient ∈ left.active) :
    ∃ next, Step left (.communicate output input) next ∧
      ((expose sendBody sender).merge
        (expose receiveBody (recipient.extend (sender payload)))).merge frame = next.merge right := by
  obtain ⟨rest, first⟩ := Multiset.exists_cons_of_mem outMember
  have inRest : Closure.input input receiver receiveBody recipient ∈ rest := by
    simpa [first] using inMember
  obtain ⟨remaining, second⟩ := Multiset.exists_cons_of_mem inRest
  let localFrame : State := ⟨remaining, left.allocated⟩
  have leftEq : left =
      ((State.pending (.output output subject payload sendBody sender)).merge
        (State.pending (.input input receiver receiveBody recipient))).merge localFrame := by
    cases left; simp_all [State.pending, State.merge, localFrame]
  have frameEq : frame = localFrame.merge right := by
    rw [leftEq, State.merge_assoc] at equation
    cases frame; cases right
    simpa [State.pending, State.merge, localFrame] using equation.symm
  refine ⟨((expose sendBody sender).merge
    (expose receiveBody (recipient.extend (sender payload)))).merge localFrame, ?_, ?_⟩
  · rw [leftEq]
    exact .communicate output input subject payload receiver sendBody receiveBody sender recipient
      localFrame compatible
  · simp only [frameEq, State.merge_assoc]

theorem Isolated.step_iff {left right : State} (isolated : Isolated left right)
    (action : Action) (next : State) :
    Step (left.merge right) action next ↔
      (∃ after, Step left action after ∧ next = after.merge right) ∨
      (∃ after, Step right action after ∧ next = left.merge after) := by
  constructor
  · intro step
    generalize equation : left.merge right = before at step
    cases step with
    | silent id body env frame =>
        have member : Closure.silent id body env ∈ left.active + right.active := by
          have active := congrArg State.active equation
          change left.active + right.active = _ at active
          rw [active]; simp [State.pending, State.merge]
        rcases Multiset.mem_add.mp member with owned | owned
        · exact Or.inl (split_silent id body env equation owned)
        · obtain ⟨after, step, result⟩ :=
            split_silent id body env ((State.merge_comm right left).trans equation) owned
          exact Or.inr ⟨after, step, result.trans (State.merge_comm after left)⟩
    | communicate output input subject payload receiver sendBody receiveBody sender recipient frame compatible =>
        have active := congrArg State.active equation
        change left.active + right.active = _ at active
        have outMember : Closure.output output subject payload sendBody sender ∈
            left.active + right.active := by rw [active]; simp [State.pending, State.merge]
        have inMember : Closure.input input receiver receiveBody recipient ∈
            left.active + right.active := by rw [active]; simp [State.pending, State.merge]
        rcases Multiset.mem_add.mp outMember with outLeft | outRight <;>
          rcases Multiset.mem_add.mp inMember with inLeft | inRight
        · exact Or.inl (split_communication output input subject payload receiver sendBody receiveBody
            sender recipient compatible equation outLeft inLeft)
        · exact False.elim (no_cross_match isolated outLeft inRight compatible)
        · exact False.elim (no_cross_match isolated.symm outRight inLeft compatible)
        · obtain ⟨after, step, result⟩ := split_communication output input subject payload receiver
            sendBody receiveBody sender recipient compatible
            ((State.merge_comm right left).trans equation) outRight inRight
          exact Or.inr ⟨after, step, result.trans (State.merge_comm after left)⟩
  · rintro (⟨after, step, rfl⟩ | ⟨after, step, rfl⟩)
    · exact step.frame right
    · simpa only [State.merge_comm] using step.frame left

def independent : MinervaOrder.Spine.LTS (State × State) Action :=
  MinervaOrder.Spine.sync system system (fun _ _ => none)

theorem isolated_bisimulation :
    MinervaOrder.Spine.Bisimulation independent system
      (fun pair combined => Isolated pair.1 pair.2 ∧ combined = pair.1.merge pair.2) := by
  constructor
  · rintro ⟨left, right⟩ combined ⟨isolated, rfl⟩ action ⟨afterLeft, afterRight⟩ step
    simp only [independent, MinervaOrder.Spine.sync, system, reduceCtorEq,
      false_and, exists_false, or_false] at step
    rcases step with ⟨stepped, rfl⟩ | ⟨stepped, rfl⟩
    · exact ⟨afterLeft.merge right, stepped.frame right, isolated.step_left stepped, rfl⟩
    · exact ⟨left.merge afterRight,
        by simpa only [system, State.merge_comm] using stepped.frame left,
        isolated.step_right stepped, rfl⟩
  · rintro combined ⟨left, right⟩ ⟨isolated, rfl⟩ action next step
    rcases (isolated.step_iff action next).mp step with ⟨after, stepped, rfl⟩ | ⟨after, stepped, rfl⟩
    · exact ⟨(after, right), Or.inl ⟨stepped, rfl⟩, isolated.step_left stepped, rfl⟩
    · exact ⟨(left, after), Or.inr (Or.inl ⟨stepped, rfl⟩), isolated.step_right stepped, rfl⟩

theorem Isolated.path_decompose {left right next : State} {word : List Action}
    (isolated : Isolated left right) (path : system.Path word (left.merge right) next) :
    ∃ afterLeft afterRight, independent.Path word (left, right) (afterLeft, afterRight) ∧
      Isolated afterLeft afterRight ∧ next = afterLeft.merge afterRight := by
  obtain ⟨⟨afterLeft, afterRight⟩, projected, related⟩ :=
    isolated_bisimulation.2.path (q := (left, right)) ⟨isolated, rfl⟩ path
  exact ⟨afterLeft, afterRight, projected, related⟩

theorem independent_path_components {before after : State × State} {word : List Action}
    (path : independent.Path word before after) :
    system.Reach before.1 after.1 ∧ system.Reach before.2 after.2 := by
  induction path with
  | nil => exact ⟨.refl _ _, .refl _ _⟩
  | @cons action before middle after word step tail ih =>
      simp only [independent, MinervaOrder.Spine.sync, system, reduceCtorEq,
        false_and, exists_false, or_false] at step
      rcases step with ⟨stepped, same⟩ | ⟨stepped, same⟩
      · exact ⟨MinervaOrder.Spine.LTS.Reach.head stepped ih.1, same ▸ ih.2⟩
      · exact ⟨same ▸ ih.1, MinervaOrder.Spine.LTS.Reach.head stepped ih.2⟩

theorem Isolated.terminal_iff {left right : State} (isolated : Isolated left right) :
    system.Terminal (left.merge right) ↔ system.Terminal left ∧ system.Terminal right := by
  constructor
  · intro terminal
    refine ⟨fun action next step => terminal action _ (step.frame right), ?_⟩
    intro action next step
    exact terminal action _ (by simpa only [system, State.merge_comm] using step.frame left)
  · rintro ⟨leftTerminal, rightTerminal⟩ action next step
    rcases (isolated.step_iff action next).mp step with ⟨after, stepped, _⟩ | ⟨after, stepped, _⟩
    · exact leftTerminal action after stepped
    · exact rightTerminal action after stepped

end Minerva.Process.Scoped

/-- info: 'Minerva.Process.Scoped.Isolated.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Isolated.symm

/-- info: 'Minerva.Process.Scoped.Isolated.step_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Isolated.step_left

/-- info: 'Minerva.Process.Scoped.Isolated.step_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Isolated.step_right

/-- info: 'Minerva.Process.Scoped.Isolated.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Isolated.step_iff

/-- info: 'Minerva.Process.Scoped.isolated_bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.isolated_bisimulation

/-- info: 'Minerva.Process.Scoped.Isolated.path_decompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Isolated.path_decompose

/-- info: 'Minerva.Process.Scoped.independent_path_components' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.independent_path_components

/-- info: 'Minerva.Process.Scoped.Isolated.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Isolated.terminal_iff

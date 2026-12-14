import DependentPayload.Dispatcher.Funs
import Vav.Indexed

/-! Total admission model and constructor-derived scope for the extracted dispatcher. -/

namespace DependentPayload.Dispatcher

open Aeneas Aeneas.Std Result dependent_dispatcher

abbrev Admission (A : Type) := (core.result.Result A AdmissionError) × Usize

def next (n : Usize) : Usize := ⟨n.val - 1, by have := n.hmax; omega⟩

def enterModel (depth remaining : Usize) : Admission Usize :=
  if depth.val = 0 then (.Err .Depth, remaining)
  else if remaining.val = 0 then (.Err .Work, remaining)
  else (.Ok (next depth), next remaining)

def andThen {A B : Type} (r : Admission A) (f : A → Usize → Admission B) : Admission B :=
  match r with
  | (.Ok a, remaining) => f a remaining
  | (.Err e, remaining) => (.Err e, remaining)

def guardModel (term : vav_core.core.Term) (captures depth remaining : Usize) : Admission Unit :=
  andThen (enterModel depth remaining) fun nextDepth after =>
    match term with
    | .Literal _ => (.Ok (), after)
    | .Parameter index => if index.val < captures.val + 1 then (.Ok (), after) else (.Err .Parameter, after)
    | .Choose c y n =>
        andThen (guardModel c captures nextDepth after) fun _ after =>
        andThen (guardModel y captures nextDepth after) fun _ after =>
        guardModel n captures nextDepth after

def validateModel (source : Source) (captures depth remaining : Usize) : Admission Unit :=
  andThen (enterModel depth remaining) fun nextDepth after =>
    match source with
    | .Collect _ => (.Ok (), after)
    | .Branch c y n =>
        andThen (guardModel c captures nextDepth after) fun _ after =>
        andThen (validateModel y captures nextDepth after) fun _ after =>
        validateModel n captures nextDepth after

theorem enter_exact (depth remaining : Usize) : enter depth remaining = ok (enterModel depth remaining) := by
  rw [enter]
  by_cases hd : depth.val = 0
  · have same : depth = 0#usize := UScalar.eq_of_val_eq hd
    simp [same, enterModel]
  · by_cases hr : remaining.val = 0
    · have same : remaining = 0#usize := UScalar.eq_of_val_eq hr
      simp [same, enterModel, hd, show depth ≠ 0#usize from fun h => hd (congrArg UScalar.val h)]
    · obtain ⟨d, subd, vald⟩ := WP.spec_imp_exists (Usize.sub_spec (x := depth) (y := 1#usize) (by scalar_tac))
      obtain ⟨r, subr, valr⟩ := WP.spec_imp_exists (Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
      have ed : d = next depth := UScalar.eq_of_val_eq vald.1
      have er : r = next remaining := UScalar.eq_of_val_eq valr.1
      simp [enterModel, hd, hr, subd, subr, ed, er,
        show depth ≠ 0#usize from fun h => hd (congrArg UScalar.val h),
        show remaining ≠ 0#usize from fun h => hr (congrArg UScalar.val h)]

theorem guard_exact (term : vav_core.core.Term) (captures depth remaining : Usize) :
    guard term captures depth remaining = ok (guardModel term captures depth remaining) := by
  induction term generalizing depth remaining with
  | Literal value =>
      rw [dependent_dispatcher.guard, guardModel, enter_exact]
      rcases h : enterModel depth remaining with ⟨r, after⟩
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, andThen]
  | Parameter index =>
      rw [dependent_dispatcher.guard, guardModel, enter_exact]
      rcases h : enterModel depth remaining with ⟨r, after⟩
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, andThen]
      | Ok d =>
          by_cases hz : index.val = 0
          · have same : index = 0#usize := UScalar.eq_of_val_eq hz
            simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, andThen, same]
          · obtain ⟨i, sub, val⟩ := WP.spec_imp_exists (Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
            have eq : (i.val < captures.val) ↔ index.val < captures.val + 1 := by have hv : i.val = index.val - 1 := val.1; omega
            simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, andThen, show index ≠ 0#usize from fun h => hz (congrArg UScalar.val h), sub, eq]
            split <;> rfl
  | Choose c y n ihc ihy ihn =>
      rw [dependent_dispatcher.guard, guardModel, enter_exact]
      rcases h : enterModel depth remaining with ⟨r, after⟩
      cases r with
      | Err e => simp [andThen, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok d =>
          rcases hc : guardModel c captures d after with ⟨rc, sc⟩
          rcases hy : guardModel y captures d sc with ⟨ry, sy⟩
          cases rc <;> cases ry <;>
            simp [andThen, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              ihc, ihy, ihn, hc, hy]

theorem validate_exact (source : Source) (captures depth remaining : Usize) :
    validate source captures depth remaining = ok (validateModel source captures depth remaining) := by
  induction source generalizing depth remaining with
  | Collect input =>
      rw [validate, validateModel, enter_exact]
      rcases h : enterModel depth remaining with ⟨r, after⟩
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, andThen]
  | Branch c y n ihy ihn =>
      rw [validate, validateModel, enter_exact]
      rcases h : enterModel depth remaining with ⟨r, after⟩
      cases r with
      | Err e => simp [andThen, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok d =>
          rcases hc : guardModel c captures d after with ⟨rc, sc⟩
          rcases hy : validateModel y captures d sc with ⟨ry, sy⟩
          cases rc <;> cases ry <;>
            simp [andThen, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              guard_exact, ihy, ihn, hc, hy]

theorem andThen_ok {A B : Type} (r : Admission A) (f : A → Usize → Admission B)
    (b : B) (after : Usize) :
    andThen r f = (.Ok b, after) ↔
      ∃ a middle, r = (.Ok a, middle) ∧ f a middle = (.Ok b, after) := by
  rcases r with ⟨r, remaining⟩
  cases r <;> simp [andThen]

def Scoped (arity : Nat) : Source → Prop
  | .Collect _ => True
  | .Branch c y n => Vav.targetScoped arity c ∧ Scoped arity y ∧ Scoped arity n

theorem guard_scoped (term : vav_core.core.Term) (captures depth remaining after : Usize)
    (accepted : guardModel term captures depth remaining = (.Ok (), after)) :
    Vav.targetScoped (captures.val + 1) term := by
  induction term generalizing depth remaining after with
  | Literal => trivial
  | Parameter index =>
      obtain ⟨d, middle, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      split at accepted
      · assumption
      · cases accepted
  | Choose c y n ihc ihy ihn =>
      obtain ⟨d, middle, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨u, sc, hc, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨v, sy, hy, hn⟩ := (andThen_ok _ _ _ _).mp accepted
      exact ⟨ihc d middle sc hc, ihy d sc sy hy, ihn d sy after hn⟩

theorem validate_scoped (source : Source) (captures depth remaining after : Usize)
    (accepted : validateModel source captures depth remaining = (.Ok (), after)) :
    Scoped (captures.val + 1) source := by
  induction source generalizing depth remaining after with
  | Collect => trivial
  | Branch c y n ihy ihn =>
      obtain ⟨d, middle, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨u, sc, hc, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨v, sy, hy, hn⟩ := (andThen_ok _ _ _ _).mp accepted
      exact ⟨guard_scoped c captures d middle sc hc, ihy d sc sy hy, ihn d sy after hn⟩

def newModel (source : Source) (captures : Slice Bool) (remaining : Usize) : Admission Program :=
  andThen (validateModel source (Slice.len captures) 32#usize remaining) fun _ after =>
    (.Ok ⟨source, captures⟩, after)

theorem new_exact (source : Source) (captures : Slice Bool) (remaining : Usize) :
    Program.new source captures remaining = ok (newModel source captures remaining) := by
  rw [Program.new, validate_exact]
  rcases h : validateModel source (Slice.len captures) 32#usize remaining with ⟨r, after⟩
  cases r <;> simp [newModel, h, andThen, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem new_success_iff (source : Source) (captures : Slice Bool) (remaining after : Usize)
    (program : Program) :
    Program.new source captures remaining = ok (.Ok program, after) ↔
      validateModel source (Slice.len captures) 32#usize remaining = (.Ok (), after) ∧
      program = ⟨source, captures⟩ := by
  rw [new_exact]
  rcases h : validateModel source (Slice.len captures) 32#usize remaining with ⟨r, middle⟩
  cases r <;> simp [newModel, h, andThen, eq_comm, and_comm]

/-- Scope concerns the exact borrowed source and captures returned by the constructor. -/
def Checked (program : Program) : Prop :=
  Scoped (program.captures.val.length + 1) program.source

theorem formed {source : Source} {captures : Slice Bool} {remaining after : Usize}
    {program : Program}
    (accepted : Program.new source captures remaining = ok (.Ok program, after)) :
    Checked program := by
  obtain ⟨validated, rfl⟩ := (new_success_iff _ _ _ _ _).mp accepted
  exact validate_scoped source (Slice.len captures) 32#usize remaining after validated

end DependentPayload.Dispatcher

/-- info: 'DependentPayload.Dispatcher.Admission' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Admission

/-- info: 'DependentPayload.Dispatcher.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.next

/-- info: 'DependentPayload.Dispatcher.enterModel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.enterModel

/-- info: 'DependentPayload.Dispatcher.andThen' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.andThen

/-- info: 'DependentPayload.Dispatcher.guardModel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.guardModel

/-- info: 'DependentPayload.Dispatcher.validateModel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.validateModel

/-- info: 'DependentPayload.Dispatcher.enter_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.enter_exact

/-- info: 'DependentPayload.Dispatcher.guard_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.guard_exact

/-- info: 'DependentPayload.Dispatcher.validate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.validate_exact

/-- info: 'DependentPayload.Dispatcher.andThen_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.andThen_ok

/-- info: 'DependentPayload.Dispatcher.Scoped' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Scoped

/-- info: 'DependentPayload.Dispatcher.guard_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.guard_scoped

/-- info: 'DependentPayload.Dispatcher.validate_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.validate_scoped

/-- info: 'DependentPayload.Dispatcher.newModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.newModel

/-- info: 'DependentPayload.Dispatcher.new_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.new_exact

/-- info: 'DependentPayload.Dispatcher.new_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.new_success_iff

/-- info: 'DependentPayload.Dispatcher.Checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Checked

/-- info: 'DependentPayload.Dispatcher.formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.formed

import DependentPayload.Sequential.Funs
import DependentPayload.Dispatcher.Admission
import DependentPayload.RetainedSource

/-! Admission constructs a typed source representation before any effect executes. -/

namespace DependentPayload.Sequential

open Aeneas Aeneas.Std Result dependent_sequential
open Vav.Indexed

deriving instance DecidableEq for dependent_sequential.Stage

abbrev Admission (A : Type) := core.result.Result A AdmissionError × Usize

def andThen {A B : Type} (r : Admission A) (f : A → Usize → Admission B) : Admission B :=
  match r with
  | (.Ok a, remaining) => f a remaining
  | (.Err e, remaining) => (.Err e, remaining)

def liftAdmission {A : Type} (r : Dispatcher.Admission A) : Admission A :=
  match r with
  | (.Ok a, remaining) => (.Ok a, remaining)
  | (.Err e, remaining) => (.Err (.Validation e), remaining)

def enterModel (depth remaining : Usize) : Admission Usize := liftAdmission (Dispatcher.enterModel depth remaining)
def guardModel (g : vav_core.core.Term) (captures depth remaining : Usize) : Admission Unit :=
  liftAdmission (Dispatcher.guardModel g captures depth remaining)

theorem stage_eq (a b : Stage) : Stage.Insts.CoreCmpPartialEqStage.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [Stage.Insts.CoreCmpPartialEqStage.eq, Stage.read_discriminant]

def transitionModel (input expected output : Stage) : core.result.Result Stage AdmissionError :=
  if input = expected then .Ok output else .Err (.Transition expected input)

theorem transition_exact (input expected output : Stage) :
    transition input expected output = ok (transitionModel input expected output) := by
  simp only [transition, stage_eq, bind_tc_ok, decide_eq_true_eq, transitionModel]
  split <;> rfl

theorem enter_exact (depth remaining : Usize) : enter depth remaining = ok (enterModel depth remaining) := by
  rw [enter, dispatcher.enter, Dispatcher.enter_exact]
  unfold enterModel
  rcases Dispatcher.enterModel depth remaining with ⟨r, after⟩
  cases r <;> rfl

theorem guard_exact (g : vav_core.core.Term) (captures depth remaining : Usize) :
    guard g captures depth remaining = ok (guardModel g captures depth remaining) := by
  rw [dependent_sequential.guard, dispatcher.guard, Dispatcher.guard_exact]
  unfold guardModel
  rcases Dispatcher.guardModel g captures depth remaining with ⟨r, after⟩
  cases r <;> rfl

def validateModel (source : Source) (input : Stage) (captures depth remaining : Usize) : Admission Stage :=
  andThen (enterModel depth remaining) fun d after =>
    match source with
    | .Identity => (.Ok input, after)
    | .Collect _ _ => (transitionModel input .Start .Collected, after)
    | .Select _ => (transitionModel input .Collected .Selected, after)
    | .Advance => (transitionModel input .Selected .Advanced, after)
    | .Sequence p q => andThen (validateModel p input captures d after) fun middle after =>
        validateModel q middle captures d after
    | .Branch g p q => andThen (guardModel g captures d after) fun _ after =>
        andThen (validateModel p input captures d after) fun left after =>
        andThen (validateModel q input captures d after) fun right after =>
        if left = right then (.Ok left, after) else (.Err (.Branches left right), after)

theorem validate_exact (source : Source) (input : Stage) (captures depth remaining : Usize) :
    validate source input captures depth remaining = ok (validateModel source input captures depth remaining) := by
  induction source generalizing input depth remaining with
  | Identity | Collect | Select | Advance =>
      rw [validate, validateModel, enter_exact]
      rcases enterModel depth remaining with ⟨r, after⟩
      cases r <;> simp [andThen, transition_exact, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Sequence p q ihp ihq =>
      rw [validate, validateModel, enter_exact]
      rcases enterModel depth remaining with ⟨r, after⟩
      cases r with
      | Err e => rfl
      | Ok d =>
          rcases first : validateModel p input captures d after with ⟨r, middle⟩
          cases r <;> simp [andThen, ihp, ihq, first, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Branch g p q ihp ihq =>
      rw [validate, validateModel, enter_exact]
      rcases enterModel depth remaining with ⟨r, after⟩
      cases r with
      | Err e => rfl
      | Ok d =>
          rcases hg : guardModel g captures d after with ⟨rg, sg⟩
          rcases hp : validateModel p input captures d sg with ⟨rp, sp⟩
          rcases hq : validateModel q input captures d sp with ⟨rq, sq⟩
          cases rg <;> cases rp <;> cases rq <;>
            simp [andThen, guard_exact, ihp, ihq, hg, hp, hq, stage_eq,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          split <;> rfl

theorem andThen_ok {A B : Type} (r : Admission A) (f : A → Usize → Admission B) (b : B) (after : Usize) :
    andThen r f = (.Ok b, after) ↔ ∃ a middle, r = (.Ok a, middle) ∧ f a middle = (.Ok b, after) := by
  rcases r with ⟨r, s⟩
  cases r <;> simp [andThen]

def encodeStage : RetainedSource.Stage → Stage
  | .start => .Start
  | .collected => .Collected
  | .selected => .Selected
  | .advanced => .Advanced

def decodeStage : Stage → RetainedSource.Stage
  | .Start => .start
  | .Collected => .collected
  | .Selected => .selected
  | .Advanced => .advanced

theorem encode_decode (s : Stage) : encodeStage (decodeStage s) = s := by cases s <;> rfl

inductive Represents {arity : Nat} : Source → {i j : RetainedSource.Stage} → RetainedSource.Command arity i j → Prop where
  | identity {i} : Represents .Identity (.identity (i := i))
  | collect (input capacity) : Represents (.Collect input capacity) (.atom (.collect input capacity))
  | select (index) : Represents (.Select index) (.atom (.select index))
  | advance : Represents .Advance (.atom .advance)
  | sequence {i j k rawP rawQ} {p : RetainedSource.Command arity i j} {q : RetainedSource.Command arity j k} :
      Represents rawP p → Represents rawQ q → Represents (.Sequence rawP rawQ) (.seq p q)
  | branch {i j rawG rawP rawQ g} {p q : RetainedSource.Command arity i j} :
      Encodes rawG g → Represents rawP p → Represents rawQ q → Represents (.Branch rawG rawP rawQ) (.branch g p q)

theorem liftAdmission_ok {A : Type} (r : Dispatcher.Admission A) (a : A) (after : Usize) :
    liftAdmission r = (.Ok a, after) ↔ r = (.Ok a, after) := by
  rcases r with ⟨r, remaining⟩
  cases r <;> simp [liftAdmission]

theorem validate_represents (source : Source) (captures : Usize) {i j : RetainedSource.Stage}
    (depth remaining after : Usize)
    (accepted : validateModel source (encodeStage i) captures depth remaining = (.Ok (encodeStage j), after)) :
    ∃ p : RetainedSource.Command (captures.val + 1) i j, Represents source p := by
  induction source generalizing i j depth remaining after with
  | Identity =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      cases i <;> cases j <;> simp_all [encodeStage]
      all_goals exact ⟨_, .identity⟩
  | Collect input capacity =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      cases i <;> cases j <;> simp_all [encodeStage, transitionModel]
      exact ⟨_, .collect input capacity⟩
  | Select index =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      cases i <;> cases j <;> simp_all [encodeStage, transitionModel]
      exact ⟨_, .select index⟩
  | Advance =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      cases i <;> cases j <;> simp_all [encodeStage, transitionModel]
      exact ⟨_, .advance⟩
  | Sequence rawP rawQ ihp ihq =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨middle, work, hp, hq⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨p, rp⟩ := ihp (j := decodeStage middle) d s work (by simpa only [encode_decode] using hp)
      obtain ⟨q, rq⟩ := ihq (i := decodeStage middle) d work after (by simpa only [encode_decode] using hq)
      exact ⟨_, .sequence rp rq⟩
  | Branch g rawP rawQ ihp ihq =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨_, sg, hg, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨left, sp, hp, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨right, sq, hq, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      split at accepted
      · rename_i same
        simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at accepted
        have inScope := Dispatcher.guard_scoped g captures d s sg ((liftAdmission_ok _ _ _).mp hg)
        obtain ⟨p, rp⟩ := ihp d sg sp (by simpa only [accepted.1] using hp)
        obtain ⟨q, rq⟩ := ihq d sp sq (by simpa only [← same, accepted.1] using hq)
        exact ⟨_, .branch (ofScoped_encodes g inScope) rp rq⟩
      · cases accepted

def newModel (source : Source) (captures : Slice Bool) (remaining : Usize) : Admission Program :=
  andThen (validateModel source .Start captures.len 32#usize remaining) fun output after =>
    if output = .Advanced then (.Ok ⟨source, captures⟩, after) else (.Err (.Output output), after)

theorem new_exact (source : Source) (captures : Slice Bool) (remaining : Usize) :
    Program.new source captures remaining = ok (newModel source captures remaining) := by
  rw [Program.new, newModel, validate_exact]
  rcases validateModel source .Start captures.len 32#usize remaining with ⟨r, after⟩
  cases r <;> simp [andThen, stage_eq, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  split <;> rfl

def Checked (p : Program) : Prop :=
  ∃ term : RetainedSource.Command (p.captures.val.length + 1) .start .advanced, Represents p.source term

theorem formed {source : Source} {captures : Slice Bool} {remaining after : Usize} {program : Program}
    (accepted : Program.new source captures remaining = ok (.Ok program, after)) : Checked program := by
  rw [new_exact] at accepted
  have accepted := Result.ok.inj accepted
  obtain ⟨output, work, validated, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
  split at accepted
  · rename_i same
    cases same
    cases accepted
    exact validate_represents source captures.len 32#usize remaining after validated
  · cases accepted

end DependentPayload.Sequential

/-- info: 'DependentPayload.Sequential.Admission' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Admission

/-- info: 'DependentPayload.Sequential.andThen' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.andThen

/-- info: 'DependentPayload.Sequential.liftAdmission' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.liftAdmission

/-- info: 'DependentPayload.Sequential.enterModel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.enterModel

/-- info: 'DependentPayload.Sequential.guardModel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.guardModel

/-- info: 'DependentPayload.Sequential.stage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.stage_eq

/-- info: 'DependentPayload.Sequential.transitionModel' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.transitionModel

/-- info: 'DependentPayload.Sequential.transition_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.transition_exact

/-- info: 'DependentPayload.Sequential.enter_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.enter_exact

/-- info: 'DependentPayload.Sequential.guard_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.guard_exact

/-- info: 'DependentPayload.Sequential.validateModel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.validateModel

/-- info: 'DependentPayload.Sequential.validate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.validate_exact

/-- info: 'DependentPayload.Sequential.andThen_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.andThen_ok

/-- info: 'DependentPayload.Sequential.encodeStage' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.encodeStage

/-- info: 'DependentPayload.Sequential.decodeStage' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.decodeStage

/-- info: 'DependentPayload.Sequential.encode_decode' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.encode_decode

/-- info: 'DependentPayload.Sequential.Represents' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Represents

/-- info: 'DependentPayload.Sequential.liftAdmission_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.liftAdmission_ok

/-- info: 'DependentPayload.Sequential.validate_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.validate_represents

/-- info: 'DependentPayload.Sequential.newModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.newModel

/-- info: 'DependentPayload.Sequential.new_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.new_exact

/-- info: 'DependentPayload.Sequential.Checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Checked

/-- info: 'DependentPayload.Sequential.formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.formed

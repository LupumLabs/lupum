import Vav.SupportedAssignment
import MinervaOrder.FutureEvidenceAssignment

/-! Interpret finite checked conditions at every future supported witness. -/

namespace Vav.SupportedAssignment

open CategoryTheory MinervaOrder MinervaOrder.FutureEvidence
open FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u} {parameters : Nat}

/-- The readout is natural; neither it nor the code observes a behavior's current support. -/
def Code.interpret (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c) : Assignment R where
  app _ a _ := code.eval values (readout.app _ a).down
  coherent f g a member := by
    have same := congrArg ULift.down (readout.naturality_apply g a)
    exact congrArg (code.eval values) same

theorem Code.interpret_app (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c d : C} (R : Behavior A c)
    (f : c ⟶ d) (a : A.obj d) (member : a ∈ R.app f) :
    (code.interpret readout values R).app f a member = code.eval values (readout.app d a).down := rfl

theorem Code.interpret_world (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c d : C} (R : Behavior A c) (f : c ⟶ d) :
    Assignment.world f rfl (code.interpret readout values R) =
      code.interpret readout values (R.restrict f) := by
  apply Assignment.ext
  intro e g a member
  rfl

theorem Code.interpret_restrict (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} {R S : Behavior A c} (incl : S.Included R) :
    Assignment.restrict incl (code.interpret readout values R) =
      code.interpret readout values S := by
  apply Assignment.ext
  intro d f a member
  rfl

theorem Code.interpret_reindex {target : Nat} (code : Code parameters)
    (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env target) {c : C} (R : Behavior A c) :
    (code.reindex σ).interpret readout values R =
      code.interpret readout (σ.inputs values) R := by
  apply Assignment.ext
  intro d f a member
  exact code.eval_reindex σ values (readout.app d a).down

theorem Code.lookup_interpret (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c)
    (w : (Assignment.support A).obj ⟨c, R⟩) :
    Assignment.lookup (code.interpret readout values R) w =
      code.eval values (readout.app c w.val).down := rfl

def Code.context (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c) :
    (totalFunctor (Assignment.assign A)).Elements :=
  ⟨c, ⟨R, code.interpret readout values R⟩⟩

def Code.contextMap (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c d : C} (R : Behavior A c) (f : c ⟶ d) :
    code.context readout values R ⟶ code.context readout values (R.restrict f) :=
  CategoryOfElements.homMk _ _ f (by
    apply Sigma.ext rfl
    exact heq_of_eq (code.interpret_world readout values R f))

/-- The record retains the actual witness and its assigned finite index. -/
def Code.filled (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (V : C ⥤ Type u) (entry : Section V)
    {c : C} (R : Behavior A c) (w : (Assignment.support A).obj ⟨c, R⟩) :
    (Assignment.record V).obj (code.context readout values R) :=
  (Assignment.fill V entry).app _ w

theorem Code.filled_witness (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (V : C ⥤ Type u) (entry : Section V)
    {c : C} (R : Behavior A c) (w : (Assignment.support A).obj ⟨c, R⟩) :
    (code.filled readout values V entry R w).1 = w := rfl

theorem Code.filled_entry (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (V : C ⥤ Type u) (entry : Section V)
    {c : C} (R : Behavior A c) (w : (Assignment.support A).obj ⟨c, R⟩)
    (i : Fin (code.eval values (readout.app c w.val).down)) :
    (code.filled readout values V entry R w).2 i = entry.app c PUnit.unit := rfl

private theorem filled_cast (V : C ⥤ Type u) (entry : Section V)
    {c : C} {R : Behavior A c} {left right : Assignment R} (same : left = right)
    (w : (Assignment.support A).obj ⟨c, R⟩) :
    cast (congrArg (fun θ => (Assignment.record V).obj ⟨c, ⟨R, θ⟩⟩) same)
      ((Assignment.fill V entry).app ⟨c, ⟨R, left⟩⟩ w) =
        (Assignment.fill V entry).app ⟨c, ⟨R, right⟩⟩ w := by
  subst same
  rfl

theorem Code.filled_reindex {target : Nat} (code : Code parameters)
    (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env target) (V : C ⥤ Type u) (entry : Section V)
    {c : C} (R : Behavior A c) (w : (Assignment.support A).obj ⟨c, R⟩) :
    cast (congrArg (fun θ => (Assignment.record V).obj ⟨c, ⟨R, θ⟩⟩)
      (code.interpret_reindex σ readout values R))
      ((code.reindex σ).filled readout values V entry R w) =
        code.filled readout (σ.inputs values) V entry R w :=
  filled_cast V entry (code.interpret_reindex σ readout values R) w

theorem Code.filled_world (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (V : C ⥤ Type u) (entry : Section V)
    {c d : C} (R : Behavior A c) (f : c ⟶ d)
    (w : (Assignment.support A).obj ⟨c, R⟩) :
    (Assignment.record V).map (code.contextMap readout values R f)
      (code.filled readout values V entry R w) =
        code.filled readout values V entry (R.restrict f)
          ((MembershipTransport.generators (Assignment.assign A)).map
            (code.contextMap readout values R f) w) :=
  ((Assignment.fill V entry).naturality_apply (code.contextMap readout values R f) w).symm

theorem Code.mem_extension_iff (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (V : C ⥤ Type u) (entry : Section V)
    {c d : C} (R : Behavior A c) (f : c ⟶ d)
    (r : (Assignment.record V).obj (code.context readout values (R.restrict f))) :
    r ∈ ((Assignment.extend V (Assignment.fillBody V entry)).app
      (code.context readout values R) PUnit.unit).app (code.contextMap readout values R f) ↔
        ∃ w : (Assignment.support A).obj ⟨d, R.restrict f⟩,
          code.filled readout values V entry (R.restrict f) w = r :=
  Assignment.mem_fill_extend_iff V entry (code.contextMap readout values R f) r

theorem Checked.lookup_source {expression : vav_core.core.Expression} {scope : Fin 9}
    {term : vav_core.core.Term} {arity : Aeneas.Std.Usize} {bytes : Aeneas.Std.Slice Aeneas.Std.U8}
    (checked : Checked parameters expression scope term arity bytes)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c)
    (w : (Assignment.support A).obj ⟨c, R⟩) (numbered : Nat → Bool)
    (agree : Indexed.InputsAgree numbered (checked.inputs values (readout.app c w.val).down)) :
    Assignment.lookup (checked.code.interpret readout values R) w =
      if sourceMeaning expression numbered then checked.whenTrue else checked.whenFalse :=
  checked.eval_source values (readout.app c w.val).down numbered agree

theorem Checked.lookup_source_inputs {expression : vav_core.core.Expression} {scope : Fin 9}
    {term : vav_core.core.Term} {arity : Aeneas.Std.Usize} {bytes : Aeneas.Std.Slice Aeneas.Std.U8}
    (checked : Checked parameters expression scope term arity bytes)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c)
    (w : (Assignment.support A).obj ⟨c, R⟩) :
    Assignment.lookup (checked.code.interpret readout values R) w =
      if sourceMeaning expression (checked.inputs values (readout.app c w.val).down).numbered
      then checked.whenTrue else checked.whenFalse :=
  checked.eval_source_inputs values (readout.app c w.val).down

end Vav.SupportedAssignment

/-- info: 'Vav.SupportedAssignment.Code.interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.interpret

/-- info: 'Vav.SupportedAssignment.Code.interpret_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.interpret_app

/-- info: 'Vav.SupportedAssignment.Code.interpret_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.interpret_world

/-- info: 'Vav.SupportedAssignment.Code.interpret_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.interpret_restrict

/-- info: 'Vav.SupportedAssignment.Code.interpret_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.interpret_reindex

/-- info: 'Vav.SupportedAssignment.Code.lookup_interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.lookup_interpret

/-- info: 'Vav.SupportedAssignment.Code.context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.context

/-- info: 'Vav.SupportedAssignment.Code.contextMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.contextMap

/-- info: 'Vav.SupportedAssignment.Code.filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.filled

/-- info: 'Vav.SupportedAssignment.Code.filled_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.filled_witness

/-- info: 'Vav.SupportedAssignment.Code.filled_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.filled_entry

/-- info: 'Vav.SupportedAssignment.Code.filled_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.filled_reindex

/-- info: 'Vav.SupportedAssignment.Code.filled_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.filled_world

/-- info: 'Vav.SupportedAssignment.Code.mem_extension_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.mem_extension_iff

/-- info: 'Vav.SupportedAssignment.Checked.lookup_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Checked.lookup_source

/-- info: 'Vav.SupportedAssignment.Checked.lookup_source_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Checked.lookup_source_inputs

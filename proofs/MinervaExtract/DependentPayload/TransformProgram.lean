import DependentPayload.TransformClosure
import MinervaOrder.FutureEvidenceCallableExtension

/-!
# Actual transformed payloads in the correlated two-bind program

The outer argument and its observed payload remain in the result type. The
generated worker realizes the dependent consumer of that selected payload.
-/

namespace DependentPayload.Transform.Program

open Aeneas Aeneas.Std Result dependent_payload CategoryTheory
open MinervaOrder FunctorToTypesSlice FutureEvidence
open FutureEvidence.Refinement (NegativeTail)
open FutureEvidence.Polynomial.Coefficients
open NativeCallable.Payload

universe u

def payloads (Atom : Type u) :
    ((Functor.const (NativeCallable.diagram Atom).Elements).obj PUnit.{u + 1}).Elements ⥤ Type u :=
  CategoryOfElements.π _ ⋙ NativeCallable.Payload.family Atom

def outputs (Atom : Type u) : (payloads Atom).Elements ⥤ Type u :=
  elementsLift (CategoryOfElements.π _) (𝟙 (payloads Atom)) ⋙ Output.family Atom

noncomputable def body (Atom : Type u) : Section (outputs Atom) :=
  (Output.resultSection Atom).precompose
    (elementsLift (CategoryOfElements.π _) (𝟙 (payloads Atom)))

variable {Atom : Type u} [DecidableEq Atom] {root target : Finset Atom}
  {world : Slice Bool} {index : Index} {payload : dependent_payload.Payload}
  {packBudget packRest : Std.Usize} {source : Record}
  (packed : dependent_payload.pack world index payload packBudget = ok (.Ok source, packRest))
  {ends atoms : Slice Std.Usize} {bits : Slice Bool} {remaining rest : Std.Usize}
  {value : transform.Transformed} {buffers : Slice Std.Usize × Slice Std.Usize × Slice Bool}
  (returned : transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest))
  (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
  (agrees : WorldAgrees world layout target)

noncomputable def inputContext : (NativeCallable.diagram Atom).Elements :=
  (CategoryOfElements.map (Closure.projection Atom)).obj
    (applicationContext packed layout scope agrees)

variable {A : (NativeCallable.diagram Atom).Elements ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  (environment : (CallableResult.context (MembershipTransport.generators Θ) (payloads Atom)).obj
    (inputContext packed layout scope agrees))
  (argument : (CallableResult.arguments (MembershipTransport.generators Θ) (payloads Atom)).obj
    ⟨inputContext packed layout scope agrees, environment⟩)
  (selected : (returnedRecord packed layout scope agrees).decode ∈
    (CallableResult.evaluate (MembershipTransport.generators Θ) (payloads Atom)
      ⟨inputContext packed layout scope agrees, ⟨environment, argument⟩⟩).app (𝟙 _))

noncomputable def returnedResult :
    (CallableResult.family (MembershipTransport.generators Θ) (payloads Atom) (outputs Atom)).obj
      ⟨inputContext packed layout scope agrees, environment⟩ :=
  CallableResult.pack (MembershipTransport.generators Θ) (payloads Atom) (outputs Atom)
    argument (returnedRecord packed layout scope agrees).decode selected
    (decodedOutput packed returned layout scope agrees)

theorem returnedResult_argument :
    (returnedResult packed returned layout scope agrees environment argument selected).1 = argument := rfl

theorem returnedResult_payload :
    (returnedResult packed returned layout scope agrees environment argument selected).2.1.val =
      (returnedRecord packed layout scope agrees).decode := rfl

theorem returnedResult_output :
    (returnedResult packed returned layout scope agrees environment argument selected).2.2 =
      decodedOutput packed returned layout scope agrees := rfl

variable (N : NegativeTail Θ) (c : (totalFunctor Θ).Elements)
  {x : (CallableResult.context (MembershipTransport.generators Θ) (payloads Atom)).Elements}
  (k : c ⟶ (CategoryOfElements.map
    (CallableResult.projection (MembershipTransport.generators Θ) (payloads Atom))).obj x)
  (f : x ⟶ ⟨inputContext packed layout scope agrees, environment⟩)

theorem mem_program_iff (output : Output (returnedRecord packed layout scope agrees).decode) :
    CallableResult.pack (MembershipTransport.generators Θ) (payloads Atom) (outputs Atom)
        argument (returnedRecord packed layout scope agrees).decode selected output ∈
      ((Algebra.dependentFamilyEquiv
        (CallableResult.projection (MembershipTransport.generators Θ) (payloads Atom))
        (FutureEvidence.diagram (CallableResult.family (MembershipTransport.generators Θ) (payloads Atom)
          (outputs Atom))) c ((CallableResult.program Θ (payloads Atom) (body Atom) N).app
            c PUnit.unit)).app k).app f ↔
      output = decodedOutput packed returned layout scope agrees := by
  rw [CallableResult.mem_program_future_iff]
  rw [decodedOutput_transform]
  rfl

theorem returned_mem_program :
    returnedResult packed returned layout scope agrees environment argument selected ∈
      ((Algebra.dependentFamilyEquiv
        (CallableResult.projection (MembershipTransport.generators Θ) (payloads Atom))
        (FutureEvidence.diagram (CallableResult.family (MembershipTransport.generators Θ) (payloads Atom)
          (outputs Atom))) c ((CallableResult.program Θ (payloads Atom) (body Atom) N).app
            c PUnit.unit)).app k).app f := by
  exact (mem_program_iff packed returned layout scope agrees environment argument selected N c k f _).mpr rfl

theorem selected_completes (ends atoms : Slice Std.Usize) (bits : Slice Bool) (remaining : Std.Usize)
    (endsSpace : (Materialization.output source.index source.payload).length ≤ ends.val.length)
    (atomSpace : (Materialization.output source.index source.payload).flatten.length ≤ atoms.val.length)
    (bitSpace : source.payload.bits.val.length ≤ bits.val.length)
    (work : transformCost source ≤ remaining.val) :
    ∃ value buffers rest,
      ∃ returned : transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest),
        returnedResult packed returned layout scope agrees environment argument selected ∈
          ((Algebra.dependentFamilyEquiv
            (CallableResult.projection (MembershipTransport.generators Θ) (payloads Atom))
            (FutureEvidence.diagram (CallableResult.family (MembershipTransport.generators Θ) (payloads Atom)
              (outputs Atom))) c ((CallableResult.program Θ (payloads Atom) (body Atom) N).app
                c PUnit.unit)).app k).app f ∧
        Frame (state ends atoms bits ⟨0#usize, 0#usize, 0#usize⟩ remaining)
          (observe (.Ok value, buffers, rest)).2 ∧
        rest.val + transformCost source = remaining.val := by
  obtain ⟨value, buffers, rest, returned⟩ := completes source ends atoms bits remaining
    endsSpace atomSpace bitSpace work
  exact ⟨value, buffers, rest, returned,
    returned_mem_program packed returned layout scope agrees environment argument selected N c k f,
    returned_frame returned, (returned_success returned).2.2.2.2.2.2.2.work_eq⟩

end DependentPayload.Transform.Program

/-- info: 'DependentPayload.Transform.Program.payloads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Program.payloads

/-- info: 'DependentPayload.Transform.Program.outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Program.outputs

/-- info: 'DependentPayload.Transform.Program.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Program.body

/-- info: 'DependentPayload.Transform.Program.inputContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Program.inputContext

/-- info: 'DependentPayload.Transform.Program.returnedResult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Program.returnedResult

/-- info: 'DependentPayload.Transform.Program.returnedResult_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Program.returnedResult_argument

/-- info: 'DependentPayload.Transform.Program.returnedResult_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Program.returnedResult_payload

/-- info: 'DependentPayload.Transform.Program.returnedResult_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Program.returnedResult_output

/-- info: 'DependentPayload.Transform.Program.mem_program_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Program.mem_program_iff

/-- info: 'DependentPayload.Transform.Program.returned_mem_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Program.returned_mem_program

/-- info: 'DependentPayload.Transform.Program.selected_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Program.selected_completes

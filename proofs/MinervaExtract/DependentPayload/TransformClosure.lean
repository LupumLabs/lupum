import DependentPayload.TransformNative
import DependentPayload.TransformFrame
import MinervaOrder.FutureEvidenceCallableClosure

/-!
# Actual generated returns inhabit the dependent closure result

The result is decoded from the returned buffers. Its fiber retains the actual
packed argument; the fixed native closure specifies the generated worker.
-/

namespace DependentPayload.Transform

open Aeneas Aeneas.Std Result dependent_payload CategoryTheory
open MinervaOrder.FutureEvidence
open MinervaOrder.FutureEvidence.Polynomial
open MinervaOrder.FutureEvidence.Polynomial.Coefficients
open NativeCallable.Payload

universe u

variable {Atom : Type u} [DecidableEq Atom] {root target : Finset Atom}
  {world : Slice Bool} {index : Index} {payload : dependent_payload.Payload}
  {packBudget packRest : Std.Usize} {source : Record}
  (packed : dependent_payload.pack world index payload packBudget = ok (.Ok source, packRest))
  {ends atoms : Slice Std.Usize} {bits : Slice Bool} {remaining rest : Std.Usize}
  {value : transform.Transformed} {buffers : Slice Std.Usize × Slice Std.Usize × Slice Bool}
  (returned : transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest))
  (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
  (agrees : WorldAgrees world layout target)

noncomputable def decodedOutput : Output (returnedRecord packed layout scope agrees).decode where
  value := {
    input := ((regionFormula world.val.length (decodedRegion value).clauses.val
      (returnedValid (returnedNames packed) returned)).native layout).restrict scope
    bits := value.bits.val.take value.written.bits.val
    admitted := by
      have same := packed_transform packed returned layout scope agrees
      rw [same.1, same.2]
      exact (returnedRecord packed layout scope agrees).decode.transform.admitted
  }
  length_eq := by
    change (value.bits.val.take value.written.bits.val).length = _
    rw [(packed_transform packed returned layout scope agrees).2]
    exact NativeCallable.Payload.transform_length _
  input_eq := (packed_transform packed returned layout scope agrees).1

theorem decodedOutput_input :
    (decodedOutput packed returned layout scope agrees).value.input =
      ((regionFormula world.val.length (decodedRegion value).clauses.val
        (returnedValid (returnedNames packed) returned)).native layout).restrict scope := rfl

theorem decodedOutput_bits :
    (decodedOutput packed returned layout scope agrees).value.bits =
      value.bits.val.take value.written.bits.val := rfl

theorem decodedOutput_transform :
    decodedOutput packed returned layout scope agrees =
      Output.transform (returnedRecord packed layout scope agrees).decode := by
  apply Output.ext
  apply NativeCallable.Payload.ext
  · exact (packed_transform packed returned layout scope agrees).1
  · exact (packed_transform packed returned layout scope agrees).2

noncomputable def applicationContext : (Closure.context Atom).Elements :=
  ⟨target, ⟨_, (returnedRecord packed layout scope agrees).decode⟩⟩

theorem returned_application (c : (NativeCallable.diagram Atom).Elements)
    (f : c ⟶ (CategoryOfElements.map (Closure.projection Atom)).obj
      (applicationContext packed layout scope agrees)) :
    (Algebra.dependentFamilyEquiv (Closure.projection Atom) (Closure.resultAlgebra Atom).A c
      ((Closure.value Atom).app c PUnit.unit)).app f =
      Behavior.pure (B := Closure.resultFamily Atom)
        (c := applicationContext packed layout scope agrees)
        (decodedOutput packed returned layout scope agrees) := by
  rw [Closure.at_future, decodedOutput_transform]
  rfl

theorem returned_observation (c : (NativeCallable.diagram Atom).Elements)
    (f : c ⟶ (CategoryOfElements.map (Closure.projection Atom)).obj
      (applicationContext packed layout scope agrees))
    {y : (Closure.context Atom).Elements}
    (k : applicationContext packed layout scope agrees ⟶ y)
    (output : (Closure.resultFamily Atom).obj y) :
    output ∈ ((Algebra.dependentFamilyEquiv (Closure.projection Atom) (Closure.resultAlgebra Atom).A c
      ((Closure.value Atom).app c PUnit.unit)).app f).app k ↔
        output = (Closure.resultFamily Atom).map k
          (decodedOutput packed returned layout scope agrees) := by
  rw [returned_application packed returned layout scope agrees]
  exact Finset.mem_singleton

theorem application_completes (ends atoms : Slice Std.Usize) (bits : Slice Bool) (remaining : Std.Usize)
    (endsSpace : (Materialization.output source.index source.payload).length ≤ ends.val.length)
    (atomSpace : (Materialization.output source.index source.payload).flatten.length ≤ atoms.val.length)
    (bitSpace : source.payload.bits.val.length ≤ bits.val.length)
    (work : transformCost source ≤ remaining.val)
    (c : (NativeCallable.diagram Atom).Elements)
    (f : c ⟶ (CategoryOfElements.map (Closure.projection Atom)).obj
      (applicationContext packed layout scope agrees)) :
    ∃ value buffers rest,
      ∃ returned : transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest),
        (Algebra.dependentFamilyEquiv (Closure.projection Atom) (Closure.resultAlgebra Atom).A c
          ((Closure.value Atom).app c PUnit.unit)).app f =
            Behavior.pure (B := Closure.resultFamily Atom)
              (c := applicationContext packed layout scope agrees)
              (decodedOutput packed returned layout scope agrees) ∧
        Frame (state ends atoms bits ⟨0#usize, 0#usize, 0#usize⟩ remaining)
          (observe (.Ok value, buffers, rest)).2 ∧
        rest.val + transformCost source = remaining.val := by
  obtain ⟨value, buffers, rest, returned⟩ := completes source ends atoms bits remaining
    endsSpace atomSpace bitSpace work
  refine ⟨value, buffers, rest, returned, returned_application packed returned layout scope agrees c f,
    returned_frame returned, ?_⟩
  exact (returned_success returned).2.2.2.2.2.2.2.work_eq

end DependentPayload.Transform

/-- info: 'DependentPayload.Transform.decodedOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.decodedOutput

/-- info: 'DependentPayload.Transform.decodedOutput_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.decodedOutput_input

/-- info: 'DependentPayload.Transform.decodedOutput_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.decodedOutput_bits

/-- info: 'DependentPayload.Transform.decodedOutput_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.decodedOutput_transform

/-- info: 'DependentPayload.Transform.applicationContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.applicationContext

/-- info: 'DependentPayload.Transform.returned_application' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.returned_application

/-- info: 'DependentPayload.Transform.returned_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.returned_observation

/-- info: 'DependentPayload.Transform.application_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.application_completes

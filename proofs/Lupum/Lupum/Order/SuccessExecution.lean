import Lupum.Order.PathCoefficients

/-! Configuration-indexed successful edges. The relation supplies mathematical
legality; it does not certify an interpreter, source call or native world. -/

namespace Lupum.Order.SuccessExecution

open Quiver
open Lupum.Order.PathCoefficients

universe u v w u' v' w'

variable {V : Type u} [Quiver.{v} V]

abbrev Success (Z : V → Type w) :=
  ∀ {x y : V}, (x ⟶ y) → Z x → Z y → Prop

/-- The relation is a type index, so different domains retain distinct quivers. -/
structure Vertex (Z : V → Type w) (success : Success Z) where
  obj : V
  value : Z obj

instance vertexQuiver {Z : V → Type w} {success : Success Z} :
    Quiver.{v} (Vertex Z success) where
  Hom first last := {event : first.obj ⟶ last.obj // success event first.value last.value}

abbrev Occurrence (X : Type u) [Quiver.{v} X] :=
  Σ first : X, Σ last : X, first ⟶ last

/-- This list retains endpoints and arrow data, including parallel occurrences. -/
def occurrences {first : V} : ∀ {last : V}, Path first last → List (Occurrence V)
  | _, .nil => []
  | _, .cons path event => occurrences path ++ [⟨_, _, event⟩]

@[simp] theorem occurrences_nil (first : V) :
    occurrences (.nil : Path first first) = [] := rfl

@[simp] theorem occurrences_generator {first last : V} (event : first ⟶ last) :
    occurrences event.toPath = [⟨first, last, event⟩] := rfl

theorem occurrences_comp {first middle last : V} (one : Path first middle)
    (two : Path middle last) : occurrences (one.comp two) = occurrences one ++ occurrences two := by
  induction two with
  | nil => simp only [Path.comp_nil, occurrences_nil, List.append_nil]
  | cons two event ih =>
      simp only [Path.comp_cons, occurrences, ih, List.append_assoc]

def erasure {Z : V → Type w} {success : Success Z} : Prefunctor (Vertex Z success) V where
  obj := Vertex.obj
  map event := event.val

def erasePath {Z : V → Type w} {success : Success Z} {first last : Vertex Z success}
    (path : Path first last) : Path first.obj last.obj := erasure.mapPath path

@[simp] theorem erasePath_nil {Z : V → Type w} {success : Success Z}
    (first : Vertex Z success) : erasePath (.nil : Path first first) = .nil := rfl

@[simp] theorem erasePath_generator {Z : V → Type w} {success : Success Z}
    {first last : Vertex Z success} (event : first ⟶ last) :
    erasePath event.toPath = event.val.toPath := rfl

theorem erasePath_comp {Z : V → Type w} {success : Success Z}
    {first middle last : Vertex Z success} (one : Path first middle) (two : Path middle last) :
    erasePath (one.comp two) = (erasePath one).comp (erasePath two) :=
  Prefunctor.mapPath_comp erasure one two

theorem erasePath_length {Z : V → Type w} {success : Success Z}
    {first last : Vertex Z success} (path : Path first last) :
    (erasePath path).length = path.length := by
  induction path with
  | nil => rfl
  | cons path event ih =>
      change (erasePath path).length + 1 = path.length + 1
      exact congrArg (· + 1) ih

section Scalars

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
variable {Z : V → Type w} {success : Success Z}

def scalarTransport {first last : Vertex Z success} (_event : first ⟶ last) : M →ₗ[R] M :=
  LinearMap.id

theorem scalar_transport {first last : Vertex Z success} (path : Path first last) :
    transport (scalarTransport (R := R) (M := M)) path = LinearMap.id := by
  induction path with
  | nil => rfl
  | cons path event ih =>
      rw [transport_cons, ih]
      exact LinearMap.id_comp LinearMap.id

@[simp] theorem scalar_differential_apply (sectionValue : ZeroCochain (fun _ : Vertex Z success => M))
    {first last : Vertex Z success} (event : first ⟶ last) :
    differential (scalarTransport (R := R) (M := M)) sectionValue first last event =
      sectionValue last - sectionValue first := rfl

theorem scalar_wordSum_telescope (sectionValue : ZeroCochain (fun _ : Vertex Z success => M))
    {first last : Vertex Z success} (path : Path first last) :
    wordSum (scalarTransport (R := R) (M := M))
      (differential (scalarTransport (R := R) (M := M)) sectionValue) path =
        sectionValue last - sectionValue first := by
  rw [wordSum_telescope, scalar_transport]
  rfl

variable {W : Type u'} [Quiver.{v'} W] {Y : W → Type w'} {targetSuccess : Success Y}

/-- The assignment is supplied data, not a source-execution certificate. -/
theorem scalar_pull_cochain
    (assignment : WordAssignment (Vertex Z success) (Vertex Y targetSuccess)) :
    (differential (scalarTransport (R := R) (M := M))).comp
        (pullZero assignment (fun _ => (LinearMap.id : M →ₗ[R] M))) =
      (pullOne assignment (scalarTransport (R := R) (M := M))
        (fun _ => (LinearMap.id : M →ₗ[R] M))).comp
          (differential (scalarTransport (R := R) (M := M))) := by
  apply pull_cochain
  intro first last event
  rw [scalar_transport]
  rfl

end Scalars
end Lupum.Order.SuccessExecution

/-- info: 'Lupum.Order.SuccessExecution.Success' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.Success

/-- info: 'Lupum.Order.SuccessExecution.Vertex' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.Vertex

/-- info: 'Lupum.Order.SuccessExecution.vertexQuiver' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.vertexQuiver

/-- info: 'Lupum.Order.SuccessExecution.Occurrence' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.Occurrence

/-- info: 'Lupum.Order.SuccessExecution.occurrences' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.occurrences

/-- info: 'Lupum.Order.SuccessExecution.occurrences_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.occurrences_nil

/-- info: 'Lupum.Order.SuccessExecution.occurrences_generator' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.occurrences_generator

/-- info: 'Lupum.Order.SuccessExecution.occurrences_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.occurrences_comp

/-- info: 'Lupum.Order.SuccessExecution.erasure' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.erasure

/-- info: 'Lupum.Order.SuccessExecution.erasePath' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.erasePath

/-- info: 'Lupum.Order.SuccessExecution.erasePath_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.erasePath_nil

/-- info: 'Lupum.Order.SuccessExecution.erasePath_generator' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.erasePath_generator

/-- info: 'Lupum.Order.SuccessExecution.erasePath_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.erasePath_comp

/-- info: 'Lupum.Order.SuccessExecution.erasePath_length' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.erasePath_length

/-- info: 'Lupum.Order.SuccessExecution.scalarTransport' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.scalarTransport

/-- info: 'Lupum.Order.SuccessExecution.scalar_transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.scalar_transport

/-- info: 'Lupum.Order.SuccessExecution.scalar_differential_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.scalar_differential_apply

/-- info: 'Lupum.Order.SuccessExecution.scalar_wordSum_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.scalar_wordSum_telescope

/-- info: 'Lupum.Order.SuccessExecution.scalar_pull_cochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.SuccessExecution.scalar_pull_cochain

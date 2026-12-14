import MinervaOrder.SpineOccurrences
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum

/-!
# Open interaction before selection

Responses remain available after composition. A cross-component occurrence
completes both endpoints at the output's stored value in one physical step.
Labels may coincide; the occurrence type retains each partner choice.
-/

namespace MinervaOrder.OpenInteraction

universe u v w

structure System (S : Type u) (Name O I A : Type v) where
  physical : Spine.OccurrenceSystem.{u, v, w} S A
  Output : S → Type w
  Input : S → Type w
  outputName : {s : S} → Output s → Name
  inputName : {s : S} → Input s → Name
  outputLabel : {s : S} → Output s → O
  inputLabel : {s : S} → Input s → I
  payload : {s : S} → Output s → Name
  accepts : {s : S} → Input s → Name → Prop
  emit : {s : S} → Output s → S
  receive : {s : S} → (i : Input s) → (value : Name) → accepts i value → S

variable {S T U : Type u} {Name O I A : Type v}

structure Match (left : System.{u, v, w} S Name O I A)
    (right : System.{u, v, w} T Name O I A) (s : S) (t : T) where
  output : left.Output s
  input : right.Input t
  complementary : left.outputName output = right.inputName input
  admitted : right.accepts input (left.payload output)

namespace Match

variable {left : System.{u, v, w} S Name O I A} {right : System.{u, v, w} T Name O I A}
variable {s : S} {t : T}

def partners (pair : Match left right s t) : left.Output s × right.Input t :=
  (pair.output, pair.input)

theorem partners_injective : Function.Injective (@partners _ _ _ _ _ _ left right s t) := by
  rintro ⟨o, i, h, a⟩ ⟨p, j, k, b⟩ same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  rfl

instance [Finite (left.Output s)] [Finite (right.Input t)] : Finite (Match left right s t) :=
  Finite.of_injective partners partners_injective

end Match

inductive Step (left : System.{u, v, w} S Name O I A)
    (right : System.{u, v, w} T Name O I A) (s : S × T)
  | left (step : left.physical.Step s.1)
  | right (step : right.physical.Step s.2)
  | leftRight (pair : Match left right s.1 s.2)
  | rightLeft (pair : Match right left s.2 s.1)

namespace Step

variable (left : System.{u, v, w} S Name O I A) (right : System.{u, v, w} T Name O I A)

def alternatives (s : S × T) : Step left right s ≃
    left.physical.Step s.1 ⊕ right.physical.Step s.2 ⊕
      Match left right s.1 s.2 ⊕ Match right left s.2 s.1 where
  toFun b := match b with
    | .left b => .inl b
    | .right b => .inr (.inl b)
    | .leftRight pair => .inr (.inr (.inl pair))
    | .rightLeft pair => .inr (.inr (.inr pair))
  invFun b := match b with
    | .inl b => .left b
    | .inr (.inl b) => .right b
    | .inr (.inr (.inl pair)) => .leftRight pair
    | .inr (.inr (.inr pair)) => .rightLeft pair
  left_inv b := by cases b <;> rfl
  right_inv b := by rcases b with b | b | pair | pair <;> rfl

instance (s : S × T) [Finite (left.physical.Step s.1)] [Finite (right.physical.Step s.2)]
    [Finite (left.Output s.1)] [Finite (right.Input s.2)]
    [Finite (right.Output s.2)] [Finite (left.Input s.1)] : Finite (Step left right s) :=
  Finite.of_injective (alternatives left right s) (alternatives left right s).injective

end Step

namespace System

variable (left : System.{u, v, w} S Name O I A) (right : System.{u, v, w} T Name O I A)
variable (boundary : O → I → A)

def parallel : System (S × T) Name O I A where
  physical := {
    Step := Step left right
    target := fun {s} step => match step with
      | .left b => (left.physical.target b, s.2)
      | .right b => (s.1, right.physical.target b)
      | .leftRight pair => (left.emit pair.output,
          right.receive pair.input (left.payload pair.output) pair.admitted)
      | .rightLeft pair => (left.receive pair.input (right.payload pair.output) pair.admitted,
          right.emit pair.output)
    label := fun step => match step with
      | .left b => left.physical.label b
      | .right b => right.physical.label b
      | .leftRight pair => boundary (left.outputLabel pair.output) (right.inputLabel pair.input)
      | .rightLeft pair => boundary (right.outputLabel pair.output) (left.inputLabel pair.input) }
  Output s := left.Output s.1 ⊕ right.Output s.2
  Input s := left.Input s.1 ⊕ right.Input s.2
  outputName o := match o with
    | .inl o => left.outputName o
    | .inr o => right.outputName o
  inputName i := match i with
    | .inl i => left.inputName i
    | .inr i => right.inputName i
  outputLabel o := match o with
    | .inl o => left.outputLabel o
    | .inr o => right.outputLabel o
  inputLabel i := match i with
    | .inl i => left.inputLabel i
    | .inr i => right.inputLabel i
  payload o := match o with
    | .inl o => left.payload o
    | .inr o => right.payload o
  accepts i value := match i with
    | .inl i => left.accepts i value
    | .inr i => right.accepts i value
  emit := fun {s} o => match o with
    | .inl o => (left.emit o, s.2)
    | .inr o => (s.1, right.emit o)
  receive := fun {s} i value admitted => match i with
    | .inl i => (left.receive i value admitted, s.2)
    | .inr i => (s.1, right.receive i value admitted)

theorem cross_target {s : S} {t : T} (pair : Match left right s t) :
    (left.parallel right boundary).physical.target (.leftRight pair : Step left right (s, t)) =
      (left.emit pair.output, right.receive pair.input (left.payload pair.output) pair.admitted) := rfl

theorem cross_injective (s : S) (t : T) :
    Function.Injective (@Step.leftRight _ _ _ _ _ _ left right (s, t)) := by
  intro p q same
  cases same
  rfl

theorem local_left_target {s : S} (t : T) (step : left.physical.Step s) :
    (left.parallel right boundary).physical.target (.left step : Step left right (s, t)) =
      (left.physical.target step, t) := rfl

theorem local_right_target (s : S) {t : T} (step : right.physical.Step t) :
    (left.parallel right boundary).physical.target (.right step : Step left right (s, t)) =
      (s, right.physical.target step) := rfl

theorem framed_square {s : S} {t : T} (b : left.physical.Step s) (c : right.physical.Step t) :
    (left.parallel right boundary).physical.target
        (.right c : Step left right (left.physical.target b, t)) =
      (left.parallel right boundary).physical.target
        (.left b : Step left right (s, right.physical.target c)) := rfl

end System

/-- Every response schema and completion travels with the physical occurrences. -/
structure Isomorphism (left : System.{u, v, w} S Name O I A)
    (right : System.{u, v, w} T Name O I A) where
  states : S ≃ T
  outputs : ∀ s, left.Output s ≃ right.Output (states s)
  inputs : ∀ s, left.Input s ≃ right.Input (states s)
  steps : ∀ s, left.physical.Step s ≃ right.physical.Step (states s)
  outputName : ∀ {s} o, right.outputName (outputs s o) = left.outputName o
  inputName : ∀ {s} i, right.inputName (inputs s i) = left.inputName i
  outputLabel : ∀ {s} o, right.outputLabel (outputs s o) = left.outputLabel o
  inputLabel : ∀ {s} i, right.inputLabel (inputs s i) = left.inputLabel i
  payload : ∀ {s} o, right.payload (outputs s o) = left.payload o
  accepts : ∀ {s} i value, left.accepts i value ↔ right.accepts (inputs s i) value
  emit : ∀ {s} o, right.emit (outputs s o) = states (left.emit o)
  receive : ∀ {s} i value admitted,
    right.receive (inputs s i) value ((accepts i value).mp admitted) =
      states (left.receive i value admitted)
  target : ∀ {s} b, right.physical.target (steps s b) = states (left.physical.target b)
  label : ∀ {s} b, right.physical.label (steps s b) = left.physical.label b

namespace Isomorphism

variable {left : System.{u, v, w} S Name O I A} {right : System.{u, v, w} T Name O I A}
variable (iso : Isomorphism left right)

theorem physical_step_iff (s t : S) (a : A) :
    right.physical.system.step (iso.states s) a (iso.states t) ↔ left.physical.system.step s a t := by
  constructor
  · rintro ⟨b, label, target⟩
    let original := (iso.steps s).symm b
    have same : iso.steps s original = b := (iso.steps s).apply_symm_apply b
    refine ⟨original, ?_, ?_⟩
    · rw [← iso.label, same]
      exact label
    · apply iso.states.injective
      rw [← iso.target, same]
      exact target
  · rintro ⟨b, label, target⟩
    exact ⟨iso.steps s b, (iso.label b).trans label,
      (iso.target b).trans (congrArg iso.states target)⟩

end Isomorphism
end MinervaOrder.OpenInteraction

/-- info: 'MinervaOrder.OpenInteraction.Match.partners_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Match.partners_injective

/-- info: 'MinervaOrder.OpenInteraction.Step.alternatives' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Step.alternatives

/-- info: 'MinervaOrder.OpenInteraction.System.parallel' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.System.parallel

/-- info: 'MinervaOrder.OpenInteraction.System.cross_target' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.System.cross_target

/-- info: 'MinervaOrder.OpenInteraction.System.cross_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.System.cross_injective

/-- info: 'MinervaOrder.OpenInteraction.System.local_left_target' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.System.local_left_target

/-- info: 'MinervaOrder.OpenInteraction.System.local_right_target' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.System.local_right_target

/-- info: 'MinervaOrder.OpenInteraction.System.framed_square' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.System.framed_square

/-- info: 'MinervaOrder.OpenInteraction.Isomorphism.physical_step_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Isomorphism.physical_step_iff

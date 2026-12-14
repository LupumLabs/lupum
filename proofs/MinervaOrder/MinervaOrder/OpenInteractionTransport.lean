import MinervaOrder.OpenInteraction

/-! Exact open-system maps compose and frame without dropping response data. -/

namespace MinervaOrder.OpenInteraction.Isomorphism

universe u v w

variable {S T U V W : Type u} {Name O I A : Type v}
variable {P : System.{u, v, w} S Name O I A} {Q : System.{u, v, w} T Name O I A}
variable {R : System.{u, v, w} U Name O I A} {X : System.{u, v, w} V Name O I A}
variable {Y : System.{u, v, w} W Name O I A}

def refl (P : System.{u, v, w} S Name O I A) : Isomorphism P P where
  states := Equiv.refl S
  outputs _ := Equiv.refl _
  inputs _ := Equiv.refl _
  steps _ := Equiv.refl _
  outputName _ := rfl
  inputName _ := rfl
  outputLabel _ := rfl
  inputLabel _ := rfl
  payload _ := rfl
  accepts _ _ := Iff.rfl
  emit _ := rfl
  receive _ _ _ := rfl
  target _ := rfl
  label _ := rfl

def trans (first : Isomorphism P Q) (next : Isomorphism Q R) : Isomorphism P R where
  states := first.states.trans next.states
  outputs s := (first.outputs s).trans (next.outputs (first.states s))
  inputs s := (first.inputs s).trans (next.inputs (first.states s))
  steps s := (first.steps s).trans (next.steps (first.states s))
  outputName o := (next.outputName _).trans (first.outputName o)
  inputName i := (next.inputName _).trans (first.inputName i)
  outputLabel o := (next.outputLabel _).trans (first.outputLabel o)
  inputLabel i := (next.inputLabel _).trans (first.inputLabel i)
  payload o := (next.payload _).trans (first.payload o)
  accepts i value := (first.accepts i value).trans (next.accepts _ value)
  emit o := (next.emit _).trans (congrArg next.states (first.emit o))
  receive i value admitted := (next.receive _ value ((first.accepts i value).mp admitted)).trans
    (congrArg next.states (first.receive i value admitted))
  target b := (next.target _).trans (congrArg next.states (first.target b))
  label b := (next.label _).trans (first.label b)

def pairs (first : Isomorphism P Q) (second : Isomorphism X Y) (s : S) (v : V) :
    Match P X s v ≃ Match Q Y (first.states s) (second.states v) where
  toFun pair := {
    output := first.outputs s pair.output
    input := second.inputs v pair.input
    complementary := (first.outputName _).trans (pair.complementary.trans (second.inputName _).symm)
    admitted := by rw [first.payload]; exact (second.accepts _ _).mp pair.admitted }
  invFun pair := {
    output := (first.outputs s).symm pair.output
    input := (second.inputs v).symm pair.input
    complementary := by
      rw [← first.outputName, ← second.inputName]
      simpa using pair.complementary
    admitted := by
      apply (second.accepts _ _).mpr
      rw [← first.payload]
      simpa using pair.admitted }
  left_inv pair := by
    apply Match.partners_injective
    exact Prod.ext ((first.outputs s).symm_apply_apply _) ((second.inputs v).symm_apply_apply _)
  right_inv pair := by
    apply Match.partners_injective
    exact Prod.ext ((first.outputs s).apply_symm_apply _) ((second.inputs v).apply_symm_apply _)

def parallelSteps (first : Isomorphism P Q) (second : Isomorphism X Y) (s : S × V) :
    Step P X s ≃ Step Q Y (first.states s.1, second.states s.2) :=
  (Step.alternatives P X s).trans
    ((Equiv.sumCongr (first.steps s.1)
      (Equiv.sumCongr (second.steps s.2)
        (Equiv.sumCongr (first.pairs second s.1 s.2) (second.pairs first s.2 s.1)))).trans
      (Step.alternatives Q Y (first.states s.1, second.states s.2)).symm)

def parallel (first : Isomorphism P Q) (second : Isomorphism X Y) (boundary : O → I → A) :
    Isomorphism (P.parallel X boundary) (Q.parallel Y boundary) where
  states := Equiv.prodCongr first.states second.states
  outputs s := Equiv.sumCongr (first.outputs s.1) (second.outputs s.2)
  inputs s := Equiv.sumCongr (first.inputs s.1) (second.inputs s.2)
  steps := first.parallelSteps second
  outputName o := by cases o with | inl o => exact first.outputName o | inr o => exact second.outputName o
  inputName i := by cases i with | inl i => exact first.inputName i | inr i => exact second.inputName i
  outputLabel o := by cases o with | inl o => exact first.outputLabel o | inr o => exact second.outputLabel o
  inputLabel i := by cases i with | inl i => exact first.inputLabel i | inr i => exact second.inputLabel i
  payload o := by cases o with | inl o => exact first.payload o | inr o => exact second.payload o
  accepts i value := by cases i with | inl i => exact first.accepts i value | inr i => exact second.accepts i value
  emit o := by
    cases o with
    | inl o => exact Prod.ext (first.emit o) rfl
    | inr o => exact Prod.ext rfl (second.emit o)
  receive i value admitted := by
    cases i with
    | inl i => exact Prod.ext (first.receive i value admitted) rfl
    | inr i => exact Prod.ext rfl (second.receive i value admitted)
  target := by
    intro s b
    cases b with
    | left b => exact Prod.ext (first.target b) rfl
    | right b => exact Prod.ext rfl (second.target b)
    | leftRight pair =>
        change (Q.emit (first.outputs s.1 pair.output),
          Y.receive (second.inputs s.2 pair.input) (Q.payload (first.outputs s.1 pair.output))
            (first.pairs second s.1 s.2 pair).admitted) =
          (first.states (P.emit pair.output),
            second.states (X.receive pair.input (P.payload pair.output) pair.admitted))
        simp only [first.payload]
        exact congrArg₂ Prod.mk (first.emit pair.output)
          (second.receive pair.input (P.payload pair.output) pair.admitted)
    | rightLeft pair =>
        change (Q.receive (first.inputs s.1 pair.input) (Y.payload (second.outputs s.2 pair.output))
            (second.pairs first s.2 s.1 pair).admitted, Y.emit (second.outputs s.2 pair.output)) =
          (first.states (P.receive pair.input (X.payload pair.output) pair.admitted),
            second.states (X.emit pair.output))
        simp only [second.payload]
        exact congrArg₂ Prod.mk (first.receive pair.input (X.payload pair.output) pair.admitted)
          (second.emit pair.output)
  label b := by
    cases b with
    | left b => exact first.label b
    | right b => exact second.label b
    | leftRight pair =>
        exact congrArg₂ boundary (first.outputLabel pair.output) (second.inputLabel pair.input)
    | rightLeft pair =>
        exact congrArg₂ boundary (second.outputLabel pair.output) (first.inputLabel pair.input)

theorem ext {first second : Isomorphism P Q} (states : first.states = second.states)
    (outputs : HEq first.outputs second.outputs) (inputs : HEq first.inputs second.inputs)
    (steps : HEq first.steps second.steps) : first = second := by
  cases first
  cases second
  cases states
  cases outputs
  cases inputs
  cases steps
  rfl

end MinervaOrder.OpenInteraction.Isomorphism

/-- info: 'MinervaOrder.OpenInteraction.Isomorphism.refl' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Isomorphism.refl

/-- info: 'MinervaOrder.OpenInteraction.Isomorphism.trans' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Isomorphism.trans

/-- info: 'MinervaOrder.OpenInteraction.Isomorphism.pairs' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Isomorphism.pairs

/-- info: 'MinervaOrder.OpenInteraction.Isomorphism.parallelSteps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Isomorphism.parallelSteps

/-- info: 'MinervaOrder.OpenInteraction.Isomorphism.parallel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Isomorphism.parallel

/-- info: 'MinervaOrder.OpenInteraction.Isomorphism.ext' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Isomorphism.ext

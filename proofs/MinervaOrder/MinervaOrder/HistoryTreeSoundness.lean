/-
Constructive collision extraction for equal history-tree folds.

The soundness kernel is independent of RFC index arithmetic. A `FoldPlan`
fixes every left/right node application, and `NormalizedInputs` carries exactly
one seed and one sibling per plan step. Comparing equal fold outputs from the
root backwards returns either equality of all normalized inputs or an explicit
collision at an intrinsic plan step.

The verifier adapter, tagged-tree binding, and byte-level collision lift live in
separate modules. No hash injectivity or global digest equality instance enters
this kernel.
-/
import Mathlib.Algebra.Group.Nat.Defs

namespace MinervaOrder.HistoryTree

universe u v

variable {SeedTag : Type u} {α : Type v}

/-- A data-bearing success or counterexample result. -/
inductive Outcome (Good : Prop) (Bad : Type*) : Type _ where
  | ok : Good → Outcome Good Bad
  | bad : Bad → Outcome Good Bad

/-- The ordered child digests supplied to one node invocation. -/
structure NodeInput (α : Type*) where
  left : α
  right : α
deriving DecidableEq

/-- Apply a curried node function to its ordered input. -/
def applyNode (node : α → α → α) (input : NodeInput α) : α :=
  node input.left input.right

/-- Two distinct node inputs with the same output. -/
structure NodeCollision (node : α → α → α) where
  first : NodeInput α
  second : NodeInput α
  inputs_ne : first ≠ second
  outputs_eq : applyNode node first = applyNode node second

/-- Evidence that the two currently compared node inputs differ. -/
structure NodeInputsDiffer (first second : NodeInput α) : Type where
  proof : first ≠ second

/-- Explicitly explains equal node outputs without assuming injectivity. -/
structure ExplainNodeEq (node : α → α → α) where
  explain : ∀ first second,
    applyNode node first = applyNode node second →
      Outcome (first = second) (NodeInputsDiffer first second)

/-- Decidable node inputs provide the canonical equality explanation. -/
def explainNodeEqOfDecidable [DecidableEq α] (node : α → α → α) :
    ExplainNodeEq node where
  explain first second _outputs_eq :=
    if inputs_eq : first = second then
      .ok inputs_eq
    else
      .bad { proof := inputs_eq }

/-- The orientation of one sibling relative to the running accumulator. -/
inductive NewOrientation where
  | siblingLeft
  | siblingRight
deriving DecidableEq

/-- A snoc-shaped plan supports structural comparison from root to seed. -/
inductive FoldPlan (SeedTag : Type u) : Type u where
  | seed (tag : SeedTag)
  | snoc (prior : FoldPlan SeedTag) (orientation : NewOrientation)
deriving DecidableEq

/-- The seed provenance retained by a plan. -/
def FoldPlan.seedTag : FoldPlan SeedTag → SeedTag
  | .seed tag => tag
  | .snoc prior _ => prior.seedTag

/-- The number of sibling applications recorded by a plan. -/
def FoldPlan.stepCount : FoldPlan SeedTag → ℕ
  | .seed _ => 0
  | .snoc prior _ => prior.stepCount + 1

/-- One node-application step belonging to an exact fold plan. -/
inductive FoldStep : FoldPlan SeedTag → Type u where
  | latest {prior : FoldPlan SeedTag} {orientation : NewOrientation} :
      FoldStep (.snoc prior orientation)
  | earlier {prior : FoldPlan SeedTag} {orientation : NewOrientation} :
      FoldStep prior → FoldStep (.snoc prior orientation)

/-- The orientation at the selected plan step. -/
def FoldStep.orientation {plan : FoldPlan SeedTag} : FoldStep plan → NewOrientation
  | .latest (orientation := orientation) => orientation
  | .earlier step => step.orientation

/-- The selected step's zero-based index from the seed. -/
def FoldStep.stepFromSeed {plan : FoldPlan SeedTag} : FoldStep plan → ℕ
  | .latest (prior := prior) => prior.stepCount
  | .earlier step => step.stepFromSeed

/-- The number of outer steps inspected before reaching the selected step. -/
def FoldStep.rootwardDepth {plan : FoldPlan SeedTag} : FoldStep plan → ℕ
  | .latest => 0
  | .earlier step => step.rootwardDepth + 1

/-- Step index and rootward depth partition the complete plan. -/
theorem FoldStep.position_exact {plan : FoldPlan SeedTag} (step : FoldStep plan) :
    step.stepFromSeed + step.rootwardDepth + 1 = plan.stepCount := by
  induction step with
  | latest => simp [FoldStep.stepFromSeed, FoldStep.rootwardDepth, FoldPlan.stepCount]
  | earlier step ih =>
      simp only [FoldStep.stepFromSeed, FoldStep.rootwardDepth, FoldPlan.stepCount]
      omega

/-- Exactly one seed and one sibling per fold-plan step. -/
inductive NormalizedInputs (α : Type v) {SeedTag : Type u} :
    FoldPlan SeedTag → Type (max u v) where
  | seed {tag : SeedTag} (value : α) : NormalizedInputs α (.seed tag)
  | snoc {prior orientation}
      (inputs : NormalizedInputs α prior) (sibling : α) :
      NormalizedInputs α (.snoc prior orientation)

/-- Erase a normalized fold to its seed-first consumption order. -/
def NormalizedInputs.toList {SeedTag : Type u} {α : Type v} :
    {plan : FoldPlan SeedTag} → NormalizedInputs α plan → List α
  | .seed _, .seed value => [value]
  | .snoc _ _, .snoc inputs sibling => inputs.toList ++ [sibling]

/-- The ordered node input determined by one plan orientation. -/
def orientedInput (orientation : NewOrientation) (acc sibling : α) : NodeInput α :=
  match orientation with
  | .siblingLeft => { left := sibling, right := acc }
  | .siblingRight => { left := acc, right := sibling }

/-- Orientation preserves both accumulator and sibling identity. -/
theorem orientedInput_injective (orientation : NewOrientation) :
    Function.Injective (fun input : α × α => orientedInput orientation input.1 input.2) := by
  intro first second h
  rcases first with ⟨firstAcc, firstSibling⟩
  rcases second with ⟨secondAcc, secondSibling⟩
  cases orientation <;> cases h <;> rfl

/-- Evaluate normalized inputs according to their intrinsic plan. -/
def evalNew {SeedTag : Type u} (node : α → α → α) :
    {plan : FoldPlan SeedTag} → NormalizedInputs α plan → α
  | .seed _, .seed value => value
  | .snoc _ orientation, .snoc inputs sibling =>
      applyNode node (orientedInput orientation (evalNew node inputs) sibling)

/-- A node collision tied to the exact normalized folds and plan step. -/
inductive FoldCollisionTrace (node : α → α → α) :
    {plan : FoldPlan SeedTag} →
      NormalizedInputs α plan → NormalizedInputs α plan → Type (max u v) where
  | here {prior : FoldPlan SeedTag} {orientation : NewOrientation}
      {first second : NormalizedInputs α prior} {firstSibling secondSibling : α}
      (inputsDiffer :
        orientedInput orientation (evalNew node first) firstSibling ≠
          orientedInput orientation (evalNew node second) secondSibling)
      (outputsEq :
        applyNode node (orientedInput orientation (evalNew node first) firstSibling) =
          applyNode node (orientedInput orientation (evalNew node second) secondSibling)) :
      FoldCollisionTrace (plan := .snoc prior orientation) node
        (.snoc (orientation := orientation) first firstSibling)
        (.snoc (orientation := orientation) second secondSibling)
  | inward {prior : FoldPlan SeedTag} {orientation : NewOrientation}
      {first second : NormalizedInputs α prior} {sibling : α}
      (deeper : FoldCollisionTrace node first second) :
      FoldCollisionTrace (plan := .snoc prior orientation) node
        (.snoc (orientation := orientation) first sibling)
        (.snoc (orientation := orientation) second sibling)

/-- The abstract node collision carried by the selected step. -/
def FoldCollisionTrace.collision {node : α → α → α} {plan : FoldPlan SeedTag}
    {first second : NormalizedInputs α plan} :
    FoldCollisionTrace node first second → NodeCollision node
  | .here inputsDiffer outputsEq =>
      { first := _, second := _, inputs_ne := inputsDiffer, outputs_eq := outputsEq }
  | .inward deeper => deeper.collision

/-- The intrinsic step at which the collision is exposed. -/
def FoldCollisionTrace.step {node : α → α → α} {plan : FoldPlan SeedTag}
    {first second : NormalizedInputs α plan} :
    FoldCollisionTrace node first second → FoldStep plan
  | .here _ _ => .latest
  | .inward deeper => .earlier deeper.step

/-- Rendered collision provenance for a normalized fold. -/
structure FoldCollisionOrigin (SeedTag : Type u) where
  seedTag : SeedTag
  orientation : NewOrientation
  stepFromSeed : ℕ
  rootwardDepth : ℕ
deriving DecidableEq

/-- Render provenance from the trace's intrinsic plan step. -/
def FoldCollisionTrace.origin {node : α → α → α} {plan : FoldPlan SeedTag}
    {first second : NormalizedInputs α plan}
    (trace : FoldCollisionTrace node first second) : FoldCollisionOrigin SeedTag :=
  {
    seedTag := plan.seedTag
    orientation := trace.step.orientation
    stepFromSeed := trace.step.stepFromSeed
    rootwardDepth := trace.step.rootwardDepth
  }

/-- A rendered origin names one exact step of its source plan. -/
structure FoldCollisionOriginValidity (plan : FoldPlan SeedTag)
    (origin : FoldCollisionOrigin SeedTag) : Prop where
  seedTag_eq : origin.seedTag = plan.seedTag
  step_matches : ∃ step : FoldStep plan,
    origin.orientation = step.orientation ∧
      origin.stepFromSeed = step.stepFromSeed ∧
      origin.rootwardDepth = step.rootwardDepth
  position_exact : origin.stepFromSeed + origin.rootwardDepth + 1 = plan.stepCount

/-- Trace-derived provenance remains exact after rendering. -/
theorem FoldCollisionTrace.origin_valid {node : α → α → α} {plan : FoldPlan SeedTag}
    {first second : NormalizedInputs α plan}
    (trace : FoldCollisionTrace node first second) :
    FoldCollisionOriginValidity plan trace.origin :=
  {
    seedTag_eq := rfl
    step_matches := ⟨trace.step, rfl, rfl, rfl⟩
    position_exact := trace.step.position_exact
  }

/-- A trace certifies equality of the complete compared fold outputs. -/
def FoldCollisionTrace.outputs_eq {node : α → α → α} {plan : FoldPlan SeedTag}
    {first second : NormalizedInputs α plan} :
    (trace : FoldCollisionTrace node first second) → evalNew node first = evalNew node second
  | .here _ outputsEq => outputsEq
  | .inward (orientation := .siblingLeft) (sibling := sibling) deeper => by
      simpa [evalNew, orientedInput, applyNode] using
        congrArg (fun value => node sibling value) deeper.outputs_eq
  | .inward (orientation := .siblingRight) (sibling := sibling) deeper => by
      simpa [evalNew, orientedInput, applyNode] using
        congrArg (fun value => node value sibling) deeper.outputs_eq

/--
Equal fold outputs determine all normalized inputs or expose a node collision.

The recursion is rootward: each step explains the equal outer node outputs,
then continues with the predecessor accumulators only when both ordered inputs
agree.
-/
def compareNewFold {SeedTag : Type u} (node : α → α → α)
    (explain : ExplainNodeEq node) :
    {plan : FoldPlan SeedTag} → (first second : NormalizedInputs α plan) →
      evalNew node first = evalNew node second →
      Outcome (first = second) (FoldCollisionTrace node first second)
  | .seed _, .seed first, .seed second, outputs_eq => by
      cases outputs_eq
      exact .ok rfl
  | .snoc prior orientation, .snoc first firstSibling, .snoc second secondSibling,
      outputs_eq =>
    let firstInput := orientedInput orientation (evalNew node first) firstSibling
    let secondInput := orientedInput orientation (evalNew node second) secondSibling
    match explain.explain firstInput secondInput outputs_eq with
    | .bad inputs_differ =>
        .bad (.here inputs_differ.proof outputs_eq)
    | .ok inputs_eq => by
        have values_eq :
            (evalNew node first, firstSibling) = (evalNew node second, secondSibling) :=
          orientedInput_injective orientation inputs_eq
        have acc_eq : evalNew node first = evalNew node second :=
          congrArg Prod.fst values_eq
        have sibling_eq : firstSibling = secondSibling :=
          congrArg Prod.snd values_eq
        cases sibling_eq
        exact match compareNewFold node explain first second acc_eq with
          | .bad collision => .bad (.inward (orientation := orientation) collision)
          | .ok prefix_eq => by
              cases prefix_eq
              exact .ok rfl

/-- Distinct equal-output folds expose a collision at an intrinsic plan step. -/
def compareNewFoldCollision {SeedTag : Type u} (node : α → α → α)
    (explain : ExplainNodeEq node) {plan : FoldPlan SeedTag}
    {first second : NormalizedInputs α plan}
    (outputsEq : evalNew node first = evalNew node second)
    (inputsDiffer : first ≠ second) : FoldCollisionTrace node first second :=
  match compareNewFold node explain first second outputsEq with
  | .ok inputsEq => False.elim (inputsDiffer inputsEq)
  | .bad collision => collision

private def constantNode (_ _ : Bool) : Bool := false

private def oneLeftPlan : FoldPlan Unit := .snoc (.seed ()) .siblingLeft

private def oneLeftFirst : NormalizedInputs Bool oneLeftPlan :=
  .snoc (.seed false) false

private def oneLeftSecond : NormalizedInputs Bool oneLeftPlan :=
  .snoc (.seed true) false

private def twoLeftPlan : FoldPlan Unit :=
  .snoc (.snoc (.seed ()) .siblingLeft) .siblingLeft

private def twoLeftFirst : NormalizedInputs Bool twoLeftPlan :=
  .snoc (.snoc (.seed false) false) true

private def twoLeftSecond : NormalizedInputs Bool twoLeftPlan :=
  .snoc (.snoc (.seed true) false) true

/-- The empty plan recovers seed equality. -/
example :
    compareNewFold constantNode (explainNodeEqOfDecidable constantNode)
      ((.seed false) : NormalizedInputs Bool (.seed ())) (.seed false) rfl = .ok rfl := by
  simp [compareNewFold]

/-- A collision-rich node exposes unequal inputs at the outermost step. -/
example : ∃ collision,
    compareNewFold constantNode (explainNodeEqOfDecidable constantNode)
      oneLeftFirst oneLeftSecond rfl = .bad collision := by
  simp [compareNewFold, explainNodeEqOfDecidable, oneLeftFirst, oneLeftSecond,
    oneLeftPlan, orientedInput, evalNew]

/-- Equal outer inputs continue rootward comparison toward the seed. -/
example : ∃ collision,
    compareNewFold constantNode (explainNodeEqOfDecidable constantNode)
      twoLeftFirst twoLeftSecond rfl = .bad collision := by
  simp [compareNewFold, explainNodeEqOfDecidable, twoLeftFirst, twoLeftSecond,
    twoLeftPlan, applyNode, constantNode, orientedInput, evalNew]

/-- The outermost collision is the latest and first plan step. -/
example : (compareNewFoldCollision constantNode (explainNodeEqOfDecidable constantNode)
    (first := oneLeftFirst) (second := oneLeftSecond) rfl (by
      intro inputsEq
      have valuesEq := congrArg (fun inputs => inputs.toList) inputsEq
      change [false, false] = [true, false] at valuesEq
      contradiction)).origin =
    { seedTag := (), orientation := .siblingLeft, stepFromSeed := 0,
      rootwardDepth := 0 } := by native_decide

/-- Equal outer inputs preserve the inner step and increment rootward depth. -/
example : (compareNewFoldCollision constantNode (explainNodeEqOfDecidable constantNode)
    (first := twoLeftFirst) (second := twoLeftSecond) rfl (by
      intro inputsEq
      have valuesEq := congrArg (fun inputs => inputs.toList) inputsEq
      change [false, false, true] = [true, false, true] at valuesEq
      contradiction)).origin =
    { seedTag := (), orientation := .siblingLeft, stepFromSeed := 0,
      rootwardDepth := 1 } := by native_decide

end MinervaOrder.HistoryTree

/-! The fold-comparison decisions are axiom-free. Support laws pin their own footprints. -/

/-- info: 'MinervaOrder.HistoryTree.FoldStep.position_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.FoldStep.position_exact

/-- info: 'MinervaOrder.HistoryTree.orientedInput_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.orientedInput_injective

/-- info: 'MinervaOrder.HistoryTree.compareNewFold' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.compareNewFold

/-- info: 'MinervaOrder.HistoryTree.compareNewFoldCollision' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.compareNewFoldCollision

/-- info: 'MinervaOrder.HistoryTree.FoldCollisionTrace.origin_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.FoldCollisionTrace.origin_valid

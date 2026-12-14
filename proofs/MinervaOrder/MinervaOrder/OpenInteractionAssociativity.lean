import MinervaOrder.OpenInteractionTransport

/-! Rebracketing preserves actual occurrences, open responses, and atomic targets. -/

namespace MinervaOrder.OpenInteraction.Associativity

universe u v w

variable {S T U : Type u} {Name O I A : Type v}
variable (left : System.{u, v, w} S Name O I A)
variable (middle : System.{u, v, w} T Name O I A)
variable (right : System.{u, v, w} U Name O I A) (boundary : O → I → A)

def forward {s : (S × T) × U} :
    Step (left.parallel middle boundary) right s →
      Step left (middle.parallel right boundary) (s.1.1, (s.1.2, s.2))
  | .left (.left b) => .left b
  | .left (.right b) => .right (.left b)
  | .left (.leftRight ⟨o, i, h, a⟩) => .leftRight ⟨o, .inl i, h, a⟩
  | .left (.rightLeft ⟨o, i, h, a⟩) => .rightLeft ⟨.inl o, i, h, a⟩
  | .right b => .right (.right b)
  | .leftRight ⟨.inl o, i, h, a⟩ => .leftRight ⟨o, .inr i, h, a⟩
  | .leftRight ⟨.inr o, i, h, a⟩ => .right (.leftRight ⟨o, i, h, a⟩)
  | .rightLeft ⟨o, .inl i, h, a⟩ => .rightLeft ⟨.inr o, i, h, a⟩
  | .rightLeft ⟨o, .inr i, h, a⟩ => .right (.rightLeft ⟨o, i, h, a⟩)

def backward {s : (S × T) × U} :
    Step left (middle.parallel right boundary) (s.1.1, (s.1.2, s.2)) →
      Step (left.parallel middle boundary) right s
  | .left b => .left (.left b)
  | .right (.left b) => .left (.right b)
  | .right (.right b) => .right b
  | .right (.leftRight ⟨o, i, h, a⟩) => .leftRight ⟨.inr o, i, h, a⟩
  | .right (.rightLeft ⟨o, i, h, a⟩) => .rightLeft ⟨o, .inr i, h, a⟩
  | .leftRight ⟨o, .inl i, h, a⟩ => .left (.leftRight ⟨o, i, h, a⟩)
  | .leftRight ⟨o, .inr i, h, a⟩ => .leftRight ⟨.inl o, i, h, a⟩
  | .rightLeft ⟨.inl o, i, h, a⟩ => .left (.rightLeft ⟨o, i, h, a⟩)
  | .rightLeft ⟨.inr o, i, h, a⟩ => .rightLeft ⟨o, .inl i, h, a⟩

def steps (s : (S × T) × U) :
    Step (left.parallel middle boundary) right s ≃
      Step left (middle.parallel right boundary) (s.1.1, (s.1.2, s.2)) where
  toFun := forward left middle right boundary
  invFun := backward left middle right boundary
  left_inv b := by
    cases b with
    | left b => cases b <;> rfl
    | right b => rfl
    | leftRight pair => rcases pair with ⟨o, i, h, a⟩; cases o <;> rfl
    | rightLeft pair => rcases pair with ⟨o, i, h, a⟩; cases i <;> rfl
  right_inv b := by
    cases b with
    | left b => rfl
    | right b => cases b <;> rfl
    | leftRight pair => rcases pair with ⟨o, i, h, a⟩; cases i <;> rfl
    | rightLeft pair => rcases pair with ⟨o, i, h, a⟩; cases o <;> rfl

def associator : Isomorphism
    ((left.parallel middle boundary).parallel right boundary)
    (left.parallel (middle.parallel right boundary) boundary) where
  states := Equiv.prodAssoc S T U
  outputs _ := Equiv.sumAssoc _ _ _
  inputs _ := Equiv.sumAssoc _ _ _
  steps := steps left middle right boundary
  outputName := by intro s o; rcases o with (o | o) | o <;> rfl
  inputName := by intro s i; rcases i with (i | i) | i <;> rfl
  outputLabel := by intro s o; rcases o with (o | o) | o <;> rfl
  inputLabel := by intro s i; rcases i with (i | i) | i <;> rfl
  payload := by intro s o; rcases o with (o | o) | o <;> rfl
  accepts := by intro s i value; rcases i with (i | i) | i <;> rfl
  emit := by intro s o; rcases o with (o | o) | o <;> rfl
  receive := by intro s i value admitted; rcases i with (i | i) | i <;> rfl
  target := by
    intro s b
    cases b with
    | left b => cases b <;> rfl
    | right b => rfl
    | leftRight pair => rcases pair with ⟨o, i, h, a⟩; cases o <;> rfl
    | rightLeft pair => rcases pair with ⟨o, i, h, a⟩; cases i <;> rfl
  label := by
    intro s b
    cases b with
    | left b => cases b <;> rfl
    | right b => rfl
    | leftRight pair => rcases pair with ⟨o, i, h, a⟩; cases o <;> rfl
    | rightLeft pair => rcases pair with ⟨o, i, h, a⟩; cases i <;> rfl

theorem target {s : (S × T) × U}
    (b : Step (left.parallel middle boundary) right s) :
    (left.parallel (middle.parallel right boundary) boundary).physical.target
        (forward left middle right boundary b) =
      (Equiv.prodAssoc S T U)
        (((left.parallel middle boundary).parallel right boundary).physical.target b) :=
  (associator left middle right boundary).target b

theorem label {s : (S × T) × U}
    (b : Step (left.parallel middle boundary) right s) :
    (left.parallel (middle.parallel right boundary) boundary).physical.label
        (forward left middle right boundary b) =
      ((left.parallel middle boundary).parallel right boundary).physical.label b :=
  (associator left middle right boundary).label b

variable {V : Type u} (last : System.{u, v, w} V Name O I A)

def shortPentagon : Isomorphism
    (((left.parallel middle boundary).parallel right boundary).parallel last boundary)
    (left.parallel (middle.parallel (right.parallel last boundary) boundary) boundary) :=
  (associator (left.parallel middle boundary) right last boundary).trans
    (associator left middle (right.parallel last boundary) boundary)

def longPentagon : Isomorphism
    (((left.parallel middle boundary).parallel right boundary).parallel last boundary)
    (left.parallel (middle.parallel (right.parallel last boundary) boundary) boundary) :=
  (((associator left middle right boundary).parallel (Isomorphism.refl last) boundary).trans
    (associator left (middle.parallel right boundary) last boundary)).trans
    ((Isomorphism.refl left).parallel (associator middle right last boundary) boundary)

/-- Both routes agree on every state, response, and occurrence map. -/
theorem pentagon : shortPentagon left middle right boundary last =
    longPentagon left middle right boundary last := by
  apply Isomorphism.ext
  · apply Equiv.ext
    intro s
    rfl
  · apply heq_of_eq
    funext s
    apply Equiv.ext
    intro o
    rcases o with ((o | o) | o) | o <;> rfl
  · apply heq_of_eq
    funext s
    apply Equiv.ext
    intro i
    rcases i with ((i | i) | i) | i <;> rfl
  · apply heq_of_eq
    funext s
    apply Equiv.ext
    intro b
    cases b with
    | left b =>
        cases b with
        | left b => cases b <;> rfl
        | right b => rfl
        | leftRight pair => rcases pair with ⟨o, i, h, a⟩; cases o <;> rfl
        | rightLeft pair => rcases pair with ⟨o, i, h, a⟩; cases i <;> rfl
    | right b => rfl
    | leftRight pair => rcases pair with ⟨o, i, h, a⟩; rcases o with (o | o) | o <;> rfl
    | rightLeft pair => rcases pair with ⟨o, i, h, a⟩; rcases i with (i | i) | i <;> rfl

end MinervaOrder.OpenInteraction.Associativity

/-- info: 'MinervaOrder.OpenInteraction.Associativity.steps' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Associativity.steps

/-- info: 'MinervaOrder.OpenInteraction.Associativity.associator' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Associativity.associator

/-- info: 'MinervaOrder.OpenInteraction.Associativity.target' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Associativity.target

/-- info: 'MinervaOrder.OpenInteraction.Associativity.label' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Associativity.label

/-- info: 'MinervaOrder.OpenInteraction.Associativity.shortPentagon' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Associativity.shortPentagon

/-- info: 'MinervaOrder.OpenInteraction.Associativity.longPentagon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Associativity.longPentagon

/-- info: 'MinervaOrder.OpenInteraction.Associativity.pentagon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Associativity.pentagon

import MinervaOrder.OpenInteractionAssociativity

/-! Concrete open intermediates retain payloads and competing partner occurrences. -/

namespace MinervaOrder.OpenInteraction.Examples

abbrev Live (p : Prop) := { _token : Unit // p }

def sender (label channel value : Nat) : System Bool Nat Nat Nat (Nat × Nat) where
  physical := {
    Step _ := Empty
    target b := nomatch b
    label b := nomatch b }
  Output sent := Live (sent = false)
  Input _ := Empty
  outputName _ := channel
  inputName i := nomatch i
  outputLabel _ := label
  inputLabel i := nomatch i
  payload _ := value
  accepts i := nomatch i
  emit _ := true
  receive i := nomatch i

def receiver (label channel : Nat) (allowed : Nat → Prop) :
    System (Option Nat) Nat Nat Nat (Nat × Nat) where
  physical := {
    Step _ := Empty
    target b := nomatch b
    label b := nomatch b }
  Output _ := Empty
  Input received := Live (received = none)
  outputName o := nomatch o
  inputName _ := channel
  outputLabel o := nomatch o
  inputLabel _ := label
  payload o := nomatch o
  accepts _ := allowed
  emit o := nomatch o
  receive _ value _ := some value

inductive Phase
  | waiting
  | ready (value : Nat)
  | done
  deriving DecidableEq

def relay : System Phase Nat Nat Nat (Nat × Nat) where
  physical := {
    Step _ := Empty
    target b := nomatch b
    label b := nomatch b }
  Output phase := { value : Nat // phase = .ready value }
  Input phase := Live (phase = .waiting)
  outputName o := o.val
  inputName _ := 0
  outputLabel _ := 1
  inputLabel _ := 0
  payload o := o.val
  accepts _ _ := True
  emit _ := .done
  receive _ value _ := .ready value

namespace Pipeline

def intermediate (value : Nat) := (sender 0 0 value).parallel relay Prod.mk
def destination := receiver 1 7 (fun _ => True)
def left (value : Nat) := (intermediate value).parallel destination Prod.mk
def right (value : Nat) := (sender 0 0 value).parallel (relay.parallel destination Prod.mk) Prod.mk

def first (value : Nat) : (intermediate value).physical.Step (false, .waiting) :=
  .leftRight ⟨⟨(), rfl⟩, ⟨(), rfl⟩, rfl, trivial⟩

theorem intermediate_target (value : Nat) :
    (intermediate value).physical.target (first value) = (true, .ready value) := rfl

def retained (value : Nat) : (intermediate value).Output (true, .ready value) :=
  .inr ⟨value, rfl⟩

theorem intermediate_quiescent (value : Nat)
    (b : (intermediate value).physical.Step (true, .ready value)) : False := by
  cases b with
  | left b => exact nomatch b
  | right b => exact nomatch b
  | leftRight pair => cases pair.output.property
  | rightLeft pair => exact nomatch pair.input

theorem retained_payload (value : Nat) :
    (intermediate value).payload (retained value) = value ∧
      (intermediate value).outputName (retained value) = value := ⟨rfl, rfl⟩

theorem new_partner_iff (value : Nat) :
    Nonempty (Match (intermediate value) destination (true, .ready value) none) ↔ value = 7 := by
  constructor
  · rintro ⟨⟨o, i, h, a⟩⟩
    cases o with
    | inl o => cases o.property
    | inr o =>
        have same : value = o.val := Phase.ready.inj o.property
        exact same.trans h
  · rintro rfl
    exact ⟨⟨retained 7, ⟨(), rfl⟩, rfl, trivial⟩⟩

def second : (left 7).physical.Step ((true, .ready 7), none) :=
  .leftRight ⟨retained 7, ⟨(), rfl⟩, rfl, trivial⟩

theorem atomic_delivery : (left 7).physical.target second = ((true, .done), some 7) := rfl

theorem first_rebracketed :
    (Associativity.associator (sender 0 0 7) relay destination Prod.mk).steps
        ((false, .waiting), none) (.left (first 7)) =
      (.leftRight ⟨⟨(), rfl⟩, .inl ⟨(), rfl⟩, rfl, trivial⟩ :
        (right 7).physical.Step (false, (.waiting, none))) := rfl

theorem second_rebracketed :
    (Associativity.associator (sender 0 0 7) relay destination Prod.mk).steps
        ((true, .ready 7), none) second =
      (.right (.leftRight ⟨⟨7, rfl⟩, ⟨(), rfl⟩, rfl, trivial⟩) :
        (right 7).physical.Step (true, (.ready 7, none))) := rfl

theorem refusal : ¬Nonempty (Match (sender 0 0 9) (receiver 0 0 (· = 7)) false none) := by
  rintro ⟨pair⟩
  exact (by decide : (9 : Nat) ≠ 7) pair.admitted

end Pipeline

namespace Race

def outputs := (sender 0 0 7).parallel (sender 1 0 9) Prod.mk
def inputs := (receiver 0 0 (fun _ => True)).parallel (receiver 1 0 (fun _ => True)) Prod.mk
def system := outputs.parallel inputs Prod.mk
def initial : (Bool × Bool) × (Option Nat × Option Nat) := ((false, false), (none, none))

def output (second : Bool) : outputs.Output initial.1 :=
  if second then .inr ⟨(), rfl⟩ else .inl ⟨(), rfl⟩

def input (second : Bool) : inputs.Input initial.2 :=
  if second then .inr ⟨(), rfl⟩ else .inl ⟨(), rfl⟩

def occurrence (partners : Bool × Bool) : system.physical.Step initial :=
  .leftRight ⟨output partners.1, input partners.2,
    by cases partners.1 <;> cases partners.2 <;> rfl,
    by cases partners.1 <;> cases partners.2 <;> trivial⟩

theorem occurrence_injective : Function.Injective occurrence := by
  rintro ⟨o, i⟩ ⟨p, j⟩ same
  have labels := congrArg system.physical.label same
  cases o <;> cases i <;> cases p <;> cases j <;>
    first | rfl | cases labels

theorem occurrence_coverage (b : system.physical.Step initial) :
    ∃ partners, occurrence partners = b := by
  cases b with
  | left b =>
      cases b with
      | left b => exact nomatch b
      | right b => exact nomatch b
      | leftRight pair => exact nomatch pair.input
      | rightLeft pair => exact nomatch pair.input
  | right b =>
      cases b with
      | left b => exact nomatch b
      | right b => exact nomatch b
      | leftRight pair => exact nomatch pair.output
      | rightLeft pair => exact nomatch pair.output
  | leftRight pair =>
      rcases pair with ⟨o, i, h, a⟩
      rcases o with ⟨⟨⟩, ho⟩ | ⟨⟨⟩, ho⟩ <;>
        rcases i with ⟨⟨⟩, hi⟩ | ⟨⟨⟩, hi⟩
      · exact ⟨(false, false), rfl⟩
      · exact ⟨(false, true), rfl⟩
      · exact ⟨(true, false), rfl⟩
      · exact ⟨(true, true), rfl⟩
  | rightLeft pair => rcases pair.output with o | o <;> exact nomatch o

def residual11 : system.physical.Step (system.physical.target (occurrence (false, false))) :=
  .leftRight ⟨.inr ⟨(), rfl⟩, .inr ⟨(), rfl⟩, rfl, trivial⟩

def residual00 : system.physical.Step (system.physical.target (occurrence (true, true))) :=
  .leftRight ⟨.inl ⟨(), rfl⟩, .inl ⟨(), rfl⟩, rfl, trivial⟩

theorem physical_diamond : system.physical.target residual11 = system.physical.target residual00 := rfl

theorem diagonal_target : system.physical.target residual11 = ((true, true), (some 7, some 9)) := rfl

def crossedResidual : system.physical.Step (system.physical.target (occurrence (false, true))) :=
  .leftRight ⟨.inr ⟨(), rfl⟩, .inl ⟨(), rfl⟩, rfl, trivial⟩

theorem competing_targets :
    system.physical.target crossedResidual = ((true, true), (some 9, some 7)) ∧
      system.physical.target crossedResidual ≠ system.physical.target residual11 := by
  exact ⟨rfl, by decide⟩

theorem coincident_labels :
    let erased := outputs.parallel inputs (fun _ _ => (0, 0))
    erased.physical.label (occurrence (false, false)) =
      erased.physical.label (occurrence (false, true)) ∧
      occurrence (false, false) ≠ occurrence (false, true) :=
  ⟨rfl, fun same => Bool.noConfusion (congrArg Prod.snd (occurrence_injective same))⟩

theorem remaining_partner (b : system.physical.Step
    (system.physical.target (occurrence (false, false)))) : b = residual11 := by
  cases b with
  | left b =>
      cases b with
      | left b => exact nomatch b
      | right b => exact nomatch b
      | leftRight pair => exact nomatch pair.input
      | rightLeft pair => exact nomatch pair.input
  | right b =>
      cases b with
      | left b => exact nomatch b
      | right b => exact nomatch b
      | leftRight pair => exact nomatch pair.output
      | rightLeft pair => exact nomatch pair.output
  | leftRight pair =>
      rcases pair with ⟨o, i, h, a⟩
      cases o with
      | inl o => cases o.property
      | inr o =>
          cases i with
          | inl i => cases i.property
          | inr i => rcases o with ⟨⟨⟩, ho⟩; rcases i with ⟨⟨⟩, hi⟩; rfl
  | rightLeft pair => rcases pair.output with o | o <;> exact nomatch o

end Race
end MinervaOrder.OpenInteraction.Examples

/-- info: 'MinervaOrder.OpenInteraction.Examples.Pipeline.intermediate_target' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Pipeline.intermediate_target

/-- info: 'MinervaOrder.OpenInteraction.Examples.Pipeline.intermediate_quiescent' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Pipeline.intermediate_quiescent

/-- info: 'MinervaOrder.OpenInteraction.Examples.Pipeline.retained_payload' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Pipeline.retained_payload

/-- info: 'MinervaOrder.OpenInteraction.Examples.Pipeline.new_partner_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Pipeline.new_partner_iff

/-- info: 'MinervaOrder.OpenInteraction.Examples.Pipeline.atomic_delivery' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Pipeline.atomic_delivery

/-- info: 'MinervaOrder.OpenInteraction.Examples.Pipeline.first_rebracketed' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Pipeline.first_rebracketed

/-- info: 'MinervaOrder.OpenInteraction.Examples.Pipeline.second_rebracketed' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Pipeline.second_rebracketed

/-- info: 'MinervaOrder.OpenInteraction.Examples.Pipeline.refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Pipeline.refusal

/-- info: 'MinervaOrder.OpenInteraction.Examples.Race.occurrence_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Race.occurrence_injective

/-- info: 'MinervaOrder.OpenInteraction.Examples.Race.occurrence_coverage' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Race.occurrence_coverage

/-- info: 'MinervaOrder.OpenInteraction.Examples.Race.physical_diamond' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Race.physical_diamond

/-- info: 'MinervaOrder.OpenInteraction.Examples.Race.diagonal_target' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Race.diagonal_target

/-- info: 'MinervaOrder.OpenInteraction.Examples.Race.competing_targets' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Race.competing_targets

/-- info: 'MinervaOrder.OpenInteraction.Examples.Race.coincident_labels' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Race.coincident_labels

/-- info: 'MinervaOrder.OpenInteraction.Examples.Race.remaining_partner' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OpenInteraction.Examples.Race.remaining_partner

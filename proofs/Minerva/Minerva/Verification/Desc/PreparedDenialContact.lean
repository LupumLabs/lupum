import Minerva.Verification.Desc.PreparedDenialSource

/-! Finite source-specific metadata emitted from Horatio's admitted typed
`materialize`/`copy_state` capture. Checking these rows relates the decoded
reservation-supplied field paths to the core phase recipe; it does not interpret
Rust drops. `Vec.element` is the primitive packet-containment boundary.
Call, residual and acquisition site strings are retained provenance metadata:
the Rust auditor and exact generated artifact authenticate those strings. This
Lean checker does not validate them, and no theorem here depends on their values.

Packet-view prefix retirement precedes exclusive outer packet-vector backing
retirement. The latter must not run inclusive `Vec<Packet>` destruction again.
The internally empty fault history and `None` resource contribute no supplied
field token. Native field/backing release laws, execution, termination and cost
remain explicit primitive adequacy obligations. -/

namespace Minerva.Verification.Desc.PreparedDenial.Contact

structure Root where
  localId : Nat
  fields : List String
  deriving DecidableEq

structure Located where
  location : Location
  root : Root
  acquisition : String
  deriving DecidableEq

structure Descriptor where
  phase : Phase
  callSite : String
  residualSite : String
  initialized : List Located
  cleanup : List Location
  sourceDrops : List Root
  deriving DecidableEq

/-- Source-local roots after the actual moves at a reached returning cut. -/
def root : Location → Root
  | .statePrefix => ⟨48, ["State.prefix"]⟩
  | .trace => ⟨72, []⟩
  | .innerHistory => ⟨87, []⟩
  | .innerPacketView => ⟨87, ["Vec.element", "Packet.view", "State.prefix"]⟩
  | .tupleHistory => ⟨113, []⟩
  | .tuplePacketView => ⟨113, ["Vec.element", "Packet.view", "State.prefix"]⟩
  | .history => ⟨79, []⟩
  | .packetView => ⟨79, ["Vec.element", "Packet.view", "State.prefix"]⟩
  | .resourcePrefix => ⟨80, ["Option.Some.0", "State.prefix"]⟩

/-- Conditional source drop operands containing supplied fields. A root can
contain both a packet backing and its nested view; this is no native drop trace. -/
def dropRoots : Phase → List Root
  | .admission | .prefix => []
  | .trace => [⟨48, []⟩]
  | .packets | .faultCumulative => [⟨72, []⟩, ⟨48, []⟩]
  | .view => [⟨87, []⟩, ⟨72, []⟩, ⟨48, []⟩]
  | .resource => [⟨113, []⟩, ⟨72, []⟩, ⟨48, []⟩]
  | .cumulative => [⟨80, []⟩, ⟨79, []⟩, ⟨72, []⟩, ⟨48, []⟩]

def Descriptor.Valid (descriptor : Descriptor) : Prop :=
  descriptor.initialized.map (fun field => (field.location, field.root)) =
    descriptor.phase.locations.map (fun location => (location, root location)) ∧
  descriptor.cleanup = descriptor.phase.cleanup ∧
  descriptor.sourceDrops = dropRoots descriptor.phase

instance instDecidableValid (descriptor : Descriptor) : Decidable descriptor.Valid := inferInstanceAs (Decidable
  (descriptor.initialized.map (fun field => (field.location, field.root)) =
    descriptor.phase.locations.map (fun location => (location, root location)) ∧
    descriptor.cleanup = descriptor.phase.cleanup ∧
    descriptor.sourceDrops = dropRoots descriptor.phase))

def check (program : List Descriptor) : Bool :=
  decide (program.map Descriptor.phase =
    [.admission, .prefix, .trace, .packets, .view, .resource, .faultCumulative, .cumulative]) &&
  program.all (fun descriptor => decide descriptor.Valid)

theorem check_sound {program : List Descriptor} (accepted : check program = true)
    (descriptor : Descriptor) (member : descriptor ∈ program) : descriptor.Valid := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
  exact accepted.2 descriptor member

/-- Accepted source data has exactly the core supplied-field acquisition and
exclusive retirement recipe. Native realization is a separate premise. -/
theorem checked_recipe {program : List Descriptor} (accepted : check program = true)
    (descriptor : Descriptor) (member : descriptor ∈ program) :
    descriptor.initialized.map Located.location = descriptor.phase.locations ∧
    descriptor.cleanup = descriptor.phase.cleanup := by
  have valid := check_sound accepted descriptor member
  refine ⟨?_, valid.2.1⟩
  have same := congrArg (List.map Prod.fst) valid.1
  simpa [Function.comp_def] using same

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Contact.Root' does not depend on any axioms -/
#guard_msgs in
#print axioms Root
/-- info: 'Minerva.Verification.Desc.PreparedDenial.Contact.Located' does not depend on any axioms -/
#guard_msgs in
#print axioms Located
/-- info: 'Minerva.Verification.Desc.PreparedDenial.Contact.Descriptor' does not depend on any axioms -/
#guard_msgs in
#print axioms Descriptor
/-- info: 'Minerva.Verification.Desc.PreparedDenial.Contact.root' does not depend on any axioms -/
#guard_msgs in
#print axioms root
/-- info: 'Minerva.Verification.Desc.PreparedDenial.Contact.dropRoots' does not depend on any axioms -/
#guard_msgs in
#print axioms dropRoots
/-- info: 'Minerva.Verification.Desc.PreparedDenial.Contact.Descriptor.Valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Descriptor.Valid
/-- info: 'Minerva.Verification.Desc.PreparedDenial.Contact.instDecidableValid' does not depend on any axioms -/
#guard_msgs in
#print axioms instDecidableValid
/-- info: 'Minerva.Verification.Desc.PreparedDenial.Contact.check' does not depend on any axioms -/
#guard_msgs in
#print axioms check
/-- info: 'Minerva.Verification.Desc.PreparedDenial.Contact.check_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms check_sound
/-- info: 'Minerva.Verification.Desc.PreparedDenial.Contact.checked_recipe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checked_recipe

end Minerva.Verification.Desc.PreparedDenial.Contact

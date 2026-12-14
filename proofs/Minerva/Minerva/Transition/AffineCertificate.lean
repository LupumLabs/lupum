import Minerva.Transition.Execution
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Abel

/-! Finite affine certificates over full coordinate spaces. Coefficient execution
does not inspect validity proofs. Observation, literal descent and returned
refinement are separate judgments; no rank or minimality is required. -/

namespace Minerva.Transition.AffineCertificate

open MinervaOrder.Spine
open scoped Matrix

abbrev Vec (n : Nat) := Fin n → ℚ

abbrev Mat (rows columns : Nat) := Matrix (Fin rows) (Fin columns) ℚ

/-- Every vector is admitted. An edge is enabled solely by its source mode. -/
structure Machine where
  modes : Nat
  edges : Nat
  source : Fin edges → Fin modes
  target : Fin edges → Fin modes
  stateDim : Fin modes → Nat
  summaryDim : Fin modes → Nat
  observedDim : Fin modes → Nat
  A : (edge : Fin edges) → Mat (stateDim (target edge)) (stateDim (source edge))
  b : (edge : Fin edges) → Vec (stateDim (target edge))
  L : (mode : Fin modes) → Mat (summaryDim mode) (stateDim mode)
  l : (mode : Fin modes) → Vec (summaryDim mode)
  C : (mode : Fin modes) → Mat (observedDim mode) (stateDim mode)
  d : (mode : Fin modes) → Vec (observedDim mode)

namespace Machine

abbrev Mode (machine : Machine) := Fin machine.modes

abbrev Edge (machine : Machine) := Fin machine.edges

def control (machine : Machine) : LTS machine.Mode machine.Edge where
  step first edge last := machine.source edge = first ∧ machine.target edge = last

def update (machine : Machine) (edge : machine.Edge)
    (state : Vec (machine.stateDim (machine.source edge))) :
    Vec (machine.stateDim (machine.target edge)) := machine.A edge *ᵥ state + machine.b edge

def summary (machine : Machine) (mode : machine.Mode) (state : Vec (machine.stateDim mode)) :
    Vec (machine.summaryDim mode) := machine.L mode *ᵥ state + machine.l mode

def observe (machine : Machine) (mode : machine.Mode) (state : Vec (machine.stateDim mode)) :
    Vec (machine.observedDim mode) := machine.C mode *ᵥ state + machine.d mode

/-- Fold the actual canonical recorded control path, retaining its mode indices. -/
def fold (machine : Machine) (dimension : machine.Mode → Nat)
    (next : (edge : machine.Edge) → Vec (dimension (machine.source edge)) →
      Vec (dimension (machine.target edge))) {first last : machine.Mode}
    (execution : Execution machine.control first last) : Vec (dimension first) →
      Vec (dimension last) :=
  match execution with
  | .nil _ => id
  | .cons edge ⟨rfl, rfl⟩ rest => fun state => machine.fold dimension next rest (next edge state)

def run (machine : Machine) {first last : machine.Mode}
    (execution : Execution machine.control first last) : Vec (machine.stateDim first) →
      Vec (machine.stateDim last) := machine.fold machine.stateDim machine.update execution

end Machine

/-- Submitted coefficient data, independently of whether its equations hold. -/
structure ObservationData (machine : Machine) where
  residualDim : machine.Mode → Nat
  H : (mode : machine.Mode) → Mat (residualDim mode) (machine.stateDim mode)
  F : (mode : machine.Mode) → Mat (residualDim mode) (machine.summaryDim mode)
  D : (mode : machine.Mode) → Mat (machine.observedDim mode) (residualDim mode)
  B : (edge : machine.Edge) → Mat (residualDim (machine.target edge))
    (residualDim (machine.source edge))

namespace ObservationData

def Valid {machine : Machine} (data : ObservationData machine) : Prop :=
  (∀ mode, data.H mode = data.F mode * machine.L mode) ∧
  (∀ mode, machine.C mode = data.D mode * data.H mode) ∧
  (∀ edge, data.H (machine.target edge) * machine.A edge =
    data.B edge * data.H (machine.source edge))

instance decidableValid {machine : Machine} (data : ObservationData machine) : Decidable data.Valid := by
  unfold Valid
  infer_instance

def check {machine : Machine} (data : ObservationData machine) : Bool := decide data.Valid

theorem check_eq_true {machine : Machine} (data : ObservationData machine) :
    data.check = true ↔ data.Valid := by simp [check]

def init {machine : Machine} (data : ObservationData machine) (mode : machine.Mode)
    (submitted : Vec (machine.summaryDim mode)) : Vec (data.residualDim mode) :=
  data.F mode *ᵥ (submitted - machine.l mode)

def step {machine : Machine} (data : ObservationData machine) (edge : machine.Edge)
    (state : Vec (data.residualDim (machine.source edge))) :
    Vec (data.residualDim (machine.target edge)) :=
  data.B edge *ᵥ state + data.H (machine.target edge) *ᵥ machine.b edge

def observe {machine : Machine} (data : ObservationData machine) (mode : machine.Mode)
    (state : Vec (data.residualDim mode)) : Vec (machine.observedDim mode) :=
  data.D mode *ᵥ state + machine.d mode

def run {machine : Machine} (data : ObservationData machine) {first last : machine.Mode}
    (execution : Execution machine.control first last) : Vec (data.residualDim first) →
      Vec (data.residualDim last) := machine.fold data.residualDim data.step execution

theorem init_summary {machine : Machine} (data : ObservationData machine) (valid : data.Valid)
    (mode : machine.Mode) (state : Vec (machine.stateDim mode)) :
    data.init mode (machine.summary mode state) = data.H mode *ᵥ state := by
  simp only [init, Machine.summary, add_sub_cancel_right, Matrix.mulVec_mulVec]
  rw [← valid.1 mode]

theorem step_related {machine : Machine} (data : ObservationData machine) (valid : data.Valid)
    (edge : machine.Edge) (state : Vec (machine.stateDim (machine.source edge))) :
    data.step edge (data.H (machine.source edge) *ᵥ state) =
      data.H (machine.target edge) *ᵥ machine.update edge state := by
  simp only [step, Machine.update, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [valid.2.2 edge]

theorem observe_related {machine : Machine} (data : ObservationData machine)
    (valid : data.Valid) (mode : machine.Mode) (state : Vec (machine.stateDim mode)) :
    data.observe mode (data.H mode *ᵥ state) = machine.observe mode state := by
  simp only [observe, Machine.observe, Matrix.mulVec_mulVec]
  rw [← valid.2.1 mode]

/-- The invariant holds at the endpoint of every admitted path, including empty paths. -/
theorem run_related {machine : Machine} (data : ObservationData machine) (valid : data.Valid)
    {first last : machine.Mode} (execution : Execution machine.control first last)
    (state : Vec (machine.stateDim first)) :
    data.run execution (data.H first *ᵥ state) = data.H last *ᵥ machine.run execution state := by
  induction execution with
  | nil => rfl
  | @cons first middle last edge legal rest ih =>
      rcases legal with ⟨rfl, rfl⟩
      change data.run rest (data.step edge (data.H _ *ᵥ state)) =
        data.H last *ᵥ machine.run rest (machine.update edge state)
      rw [data.step_related valid, ih]

theorem run_summary {machine : Machine} (data : ObservationData machine) (valid : data.Valid)
    {first last : machine.Mode} (execution : Execution machine.control first last)
    (state : Vec (machine.stateDim first)) :
    data.run execution (data.init first (machine.summary first state)) =
      data.H last *ᵥ machine.run execution state := by
  rw [data.init_summary valid, data.run_related valid]

theorem future_observation {machine : Machine} (data : ObservationData machine)
    (valid : data.Valid) {first last : machine.Mode}
    (execution : Execution machine.control first last) (state : Vec (machine.stateDim first)) :
    data.observe last (data.run execution (data.init first (machine.summary first state))) =
      machine.observe last (machine.run execution state) := by
  rw [data.run_summary valid, data.observe_related valid]

/-- Equal submitted summaries agree after each same admitted finite path. -/
theorem equal_summary_future {machine : Machine} (data : ObservationData machine)
    (valid : data.Valid) {first last : machine.Mode}
    (execution : Execution machine.control first last) (left right : Vec (machine.stateDim first))
    (same : machine.summary first left = machine.summary first right) :
    machine.observe last (machine.run execution left) =
      machine.observe last (machine.run execution right) := by
  rw [← data.future_observation valid execution left, ← data.future_observation valid execution right,
    same]

end ObservationData

/-- Literal descent of q. Declared observation preservation needs separate ObservationData. -/
structure LiteralData (machine : Machine) where
  K : (edge : machine.Edge) → Mat (machine.summaryDim (machine.target edge))
    (machine.summaryDim (machine.source edge))

namespace LiteralData

def Valid {machine : Machine} (data : LiteralData machine) : Prop :=
  ∀ edge, machine.L (machine.target edge) * machine.A edge = data.K edge * machine.L (machine.source edge)

instance decidableValid {machine : Machine} (data : LiteralData machine) : Decidable data.Valid := by
  unfold Valid
  infer_instance

def check {machine : Machine} (data : LiteralData machine) : Bool := decide data.Valid

theorem check_eq_true {machine : Machine} (data : LiteralData machine) :
    data.check = true ↔ data.Valid := by simp [check]

/-- Raw ambient formula; the semantic operation below is restricted to the exact image. -/
def step {machine : Machine} (data : LiteralData machine) (edge : machine.Edge)
    (submitted : Vec (machine.summaryDim (machine.source edge))) :
    Vec (machine.summaryDim (machine.target edge)) :=
  data.K edge *ᵥ submitted + (machine.L (machine.target edge) *ᵥ machine.b edge +
    machine.l (machine.target edge) - data.K edge *ᵥ machine.l (machine.source edge))

theorem step_summary {machine : Machine} (data : LiteralData machine) (valid : data.Valid)
    (edge : machine.Edge) (state : Vec (machine.stateDim (machine.source edge))) :
    data.step edge (machine.summary (machine.source edge) state) =
      machine.summary (machine.target edge) (machine.update edge state) := by
  simp only [step, Machine.summary, Machine.update, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [← valid edge]
  abel

end LiteralData

namespace Machine

/-- An exact image carries membership, not a chosen representative. -/
def SummaryImage (machine : Machine) (mode : machine.Mode) :=
  {submitted : Vec (machine.summaryDim mode) // ∃ state, machine.summary mode state = submitted}

def toImage (machine : Machine) (mode : machine.Mode) (state : Vec (machine.stateDim mode)) :
    machine.SummaryImage mode := ⟨machine.summary mode state, state, rfl⟩

end Machine

namespace LiteralData

def imageStep {machine : Machine} (data : LiteralData machine) (valid : data.Valid)
    (edge : machine.Edge) (submitted : machine.SummaryImage (machine.source edge)) :
    machine.SummaryImage (machine.target edge) :=
  ⟨data.step edge submitted.val, by
    obtain ⟨state, equal⟩ := submitted.property
    exact ⟨machine.update edge state, by rw [← equal, data.step_summary valid]⟩⟩

theorem imageStep_toImage {machine : Machine} (data : LiteralData machine) (valid : data.Valid)
    (edge : machine.Edge) (state : Vec (machine.stateDim (machine.source edge))) :
    data.imageStep valid edge (machine.toImage _ state) =
      machine.toImage _ (machine.update edge state) := by
  apply Subtype.ext
  exact data.step_summary valid edge state

end LiteralData

/-- A returned affine representation and an affine projection back to the submitted q. -/
structure RefinementData (machine : Machine) where
  returnedDim : machine.Mode → Nat
  R : (mode : machine.Mode) → Mat (returnedDim mode) (machine.stateDim mode)
  r : (mode : machine.Mode) → Vec (returnedDim mode)
  P : (mode : machine.Mode) → Mat (machine.summaryDim mode) (returnedDim mode)
  p : (mode : machine.Mode) → Vec (machine.summaryDim mode)

namespace RefinementData

def returned {machine : Machine} (data : RefinementData machine) : Machine :=
  { machine with summaryDim := data.returnedDim, L := data.R, l := data.r }

/-- Replacing the summary leaves the original recorded source execution unchanged. -/
theorem run_returned {machine : Machine} (data : RefinementData machine)
    {first last : machine.Mode} (execution : Execution machine.control first last)
    (state : Vec (machine.stateDim first)) :
    data.returned.run execution state = machine.run execution state := by
  induction execution with
  | nil => rfl
  | @cons first middle last edge legal rest ih =>
      rcases legal with ⟨rfl, rfl⟩
      change data.returned.run rest (machine.update edge state) =
        machine.run rest (machine.update edge state)
      exact ih _

/-- This checks factorization only. Observation/literal evidence must concern returned. -/
def Valid {machine : Machine} (data : RefinementData machine) : Prop :=
  (∀ mode, machine.L mode = data.P mode * data.R mode) ∧
  (∀ mode, machine.l mode = data.P mode *ᵥ data.r mode + data.p mode)

instance decidableValid {machine : Machine} (data : RefinementData machine) : Decidable data.Valid := by
  unfold Valid
  infer_instance

def check {machine : Machine} (data : RefinementData machine) : Bool := decide data.Valid

theorem check_eq_true {machine : Machine} (data : RefinementData machine) :
    data.check = true ↔ data.Valid := by simp [check]

def project {machine : Machine} (data : RefinementData machine) (mode : machine.Mode)
    (value : Vec (data.returnedDim mode)) : Vec (machine.summaryDim mode) :=
  data.P mode *ᵥ value + data.p mode

theorem factor {machine : Machine} (data : RefinementData machine) (valid : data.Valid)
    (mode : machine.Mode) (state : Vec (machine.stateDim mode)) :
    machine.summary mode state = data.project mode (data.returned.summary mode state) := by
  change machine.L mode *ᵥ state + machine.l mode =
    data.P mode *ᵥ (data.R mode *ᵥ state + data.r mode) + data.p mode
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [← valid.1 mode, valid.2 mode]
  abel

end RefinementData

end Minerva.Transition.AffineCertificate

/-- info: 'Minerva.Transition.AffineCertificate.Vec' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Vec

/-- info: 'Minerva.Transition.AffineCertificate.Mat' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Mat

/-- info: 'Minerva.Transition.AffineCertificate.Machine' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Machine

/-- info: 'Minerva.Transition.AffineCertificate.Machine.Mode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Machine.Mode

/-- info: 'Minerva.Transition.AffineCertificate.Machine.Edge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Machine.Edge

/-- info: 'Minerva.Transition.AffineCertificate.Machine.control' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Machine.control

/-- info: 'Minerva.Transition.AffineCertificate.Machine.update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Machine.update

/-- info: 'Minerva.Transition.AffineCertificate.Machine.summary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Machine.summary

/-- info: 'Minerva.Transition.AffineCertificate.Machine.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Machine.observe

/-- info: 'Minerva.Transition.AffineCertificate.Machine.fold' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Machine.fold

/-- info: 'Minerva.Transition.AffineCertificate.Machine.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Machine.run

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.Valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.Valid

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.decidableValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.decidableValid

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.check

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.check_eq_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.check_eq_true

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.init

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.step

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.observe

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.run

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.init_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.init_summary

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.step_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.step_related

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.observe_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.observe_related

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.run_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.run_related

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.run_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.run_summary

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.future_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.future_observation

/-- info: 'Minerva.Transition.AffineCertificate.ObservationData.equal_summary_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.ObservationData.equal_summary_future

/-- info: 'Minerva.Transition.AffineCertificate.LiteralData' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.LiteralData

/-- info: 'Minerva.Transition.AffineCertificate.LiteralData.Valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.LiteralData.Valid

/-- info: 'Minerva.Transition.AffineCertificate.LiteralData.decidableValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.LiteralData.decidableValid

/-- info: 'Minerva.Transition.AffineCertificate.LiteralData.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.LiteralData.check

/-- info: 'Minerva.Transition.AffineCertificate.LiteralData.check_eq_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.LiteralData.check_eq_true

/-- info: 'Minerva.Transition.AffineCertificate.LiteralData.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.LiteralData.step

/-- info: 'Minerva.Transition.AffineCertificate.LiteralData.step_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.LiteralData.step_summary

/-- info: 'Minerva.Transition.AffineCertificate.Machine.SummaryImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Machine.SummaryImage

/-- info: 'Minerva.Transition.AffineCertificate.Machine.toImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.Machine.toImage

/-- info: 'Minerva.Transition.AffineCertificate.LiteralData.imageStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.LiteralData.imageStep

/-- info: 'Minerva.Transition.AffineCertificate.LiteralData.imageStep_toImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.LiteralData.imageStep_toImage

/-- info: 'Minerva.Transition.AffineCertificate.RefinementData' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.RefinementData

/-- info: 'Minerva.Transition.AffineCertificate.RefinementData.returned' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.RefinementData.returned

/-- info: 'Minerva.Transition.AffineCertificate.RefinementData.run_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.RefinementData.run_returned

/-- info: 'Minerva.Transition.AffineCertificate.RefinementData.Valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.RefinementData.Valid

/-- info: 'Minerva.Transition.AffineCertificate.RefinementData.decidableValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.RefinementData.decidableValid

/-- info: 'Minerva.Transition.AffineCertificate.RefinementData.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.RefinementData.check

/-- info: 'Minerva.Transition.AffineCertificate.RefinementData.check_eq_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.RefinementData.check_eq_true

/-- info: 'Minerva.Transition.AffineCertificate.RefinementData.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.RefinementData.project

/-- info: 'Minerva.Transition.AffineCertificate.RefinementData.factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineCertificate.RefinementData.factor

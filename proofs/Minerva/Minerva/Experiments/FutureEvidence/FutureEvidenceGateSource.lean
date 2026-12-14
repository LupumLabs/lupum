import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSigned
import Minerva.Experiments.FutureEvidence.FutureEvidenceThinStage

/-!
# Finite source admission for a gated Stage bind

The fragment has one root producer and a total continuation table on two
worlds. The producer is a union of root returns. A root continuation cell is a
union of seeds at the display world, and a display cell is a union of returns.
The checker visits all five cells, including cells the producer never reaches.
-/

namespace Minerva.Experiments.FutureEvidence.GateSource

open CategoryTheory
open MinervaOrder.FutureEvidence
open MinervaOrder.RestrictedEvidence.Examples (World step)
open ThinStage GateSeparation

inductive Early where
  | left
  | right
  | other
deriving DecidableEq, Repr

inductive Kind where
  | short
  | long
deriving DecidableEq, Repr

namespace Kind

def arity : Kind → Nat
  | .short => 2
  | .long => 3

def capturePosition : Kind → Nat
  | .short => 0
  | .long => 1

/-- The shared ordered readout of the selected source branch. -/
def receiptEntries : Kind → Bool → List Bool
  | .short, bit => [bit, !bit]
  | .long, bit => [!bit, bit, bit]

end Kind

/-- The displayed branch fixes the arity and the actual tail fixes an entry. -/
structure Entries (kind : Kind) (bit : Bool) where
  ordered : List Bool
  length : ordered.length = kind.arity
  capture : ordered[kind.capturePosition]? = some bit

def Kind.entries (kind : Kind) (bit : Bool) : Entries kind bit := by
  cases kind
  · exact ⟨Kind.receiptEntries .short bit, rfl, rfl⟩
  · exact ⟨Kind.receiptEntries .long bit, rfl, rfl⟩

def collapse : Early → Kind
  | .left | .right => .short
  | .other => .long

abbrev input : World ⥤ Type := ComposableArrows.mk₁ (↾collapse)

abbrev output : World ⥤ Type :=
  ComposableArrows.mk₁ (↾fun a : Empty => a.elim : Empty ⟶ Kind)

theorem world_cases (d : World) : d = 0 ∨ d = 1 := by
  fin_cases d <;> decide

theorem top_of_arrow {d : World} (f : (1 : World) ⟶ d) : d = 1 :=
  le_antisymm (Fin.le_last d) (leOfHom f)

/-- There is no displayed result at the root. -/
def gate : Set World := {d | d = 1}

theorem gate_eq_visibility : gate = visibility output := by
  ext d
  rcases world_cases d with rfl | rfl
  · change ((0 : World) = 1) ↔ Nonempty Empty
    simp
  · change ((1 : World) = 1) ↔ Nonempty Kind
    exact ⟨fun _ => ⟨.short⟩, fun _ => rfl⟩

theorem gate_separates : Separates gate (𝟙 output) := by
  rw [gate_eq_visibility]
  exact separates_visibility _

/-- A cell records which results the source offers at the display world. -/
structure Row where
  short : Bool
  long : Bool
deriving DecidableEq, Repr

namespace Row

def has (r : Row) : Kind → Bool
  | .short => r.short
  | .long => r.long

def values (r : Row) : List Kind :=
  [.short, .long].filter r.has

def members (r : Row) : Finset Kind := r.values.toFinset

theorem eq_of_members_eq {r s : Row} (same : r.members = s.members) : r = s := by
  rcases r with ⟨a, b⟩
  rcases s with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | exact False.elim (by
    revert same
    decide)

end Row

structure Source where
  left : Bool
  right : Bool
  other : Bool
  rootLeft : Row
  rootRight : Row
  rootOther : Row
  atShort : Row
  atLong : Row
deriving Repr

namespace Source

def enabled (s : Source) : Early → Bool
  | .left => s.left
  | .right => s.right
  | .other => s.other

def root (s : Source) : Early → Row
  | .left => s.rootLeft
  | .right => s.rootRight
  | .other => s.rootOther

def late (s : Source) : Kind → Row
  | .short => s.atShort
  | .long => s.atLong

def alternatives (s : Source) : List Early := [.left, .right, .other].filter s.enabled

def lateInputs (s : Source) : Finset Kind := s.alternatives.toFinset.image collapse

/-- The finite check is on the displayed rows of all continuation entries. -/
def Coherent (s : Source) : Prop :=
  s.rootLeft = s.atShort ∧ s.rootRight = s.atShort ∧ s.rootOther = s.atLong

instance (s : Source) : Decidable s.Coherent := by
  unfold Coherent
  infer_instance

theorem coherent_iff (s : Source) :
    s.Coherent ↔ ∀ a : Early, s.root a = s.late (collapse a) := by
  constructor
  · intro h a
    cases a
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · exact fun h => ⟨h .left, h .right, h .other⟩

/-- The producer and each total continuation cell must be thin at the gate. -/
def Admitted (s : Source) : Prop :=
  s.Coherent ∧ s.lateInputs.card ≤ 1 ∧
    s.rootLeft.members.card ≤ 1 ∧ s.rootRight.members.card ≤ 1 ∧
    s.rootOther.members.card ≤ 1 ∧ s.atShort.members.card ≤ 1 ∧ s.atLong.members.card ≤ 1

instance (s : Source) : Decidable s.Admitted := by
  unfold Admitted
  infer_instance

def accept (s : Source) : Bool := decide s.Admitted

theorem accept_iff (s : Source) : s.accept = true ↔ s.Admitted := by simp [accept]

/-- A bind admitted by the finite formation test. Its kernel is elaborated from the cells. -/
structure Checked (s : Source) : Type where
  formed : s.Admitted

def admit (s : Source) : Option (Checked s) :=
  if h : s.Admitted then some ⟨h⟩ else none

def lateOutputs (s : Source) : Finset Kind :=
  s.lateInputs.biUnion fun a => (s.late a).members

/-- Compare a claimed display and the entire ordered readout after formation. -/
def acceptObservation (s : Source) (display : Kind) (bit : Bool) (entries : List Bool) : Bool :=
  s.accept && decide (s.lateOutputs = {display}) && decide (entries = display.receiptEntries bit)

theorem acceptObservation_iff (s : Source) (display : Kind) (bit : Bool) (entries : List Bool) :
    s.acceptObservation display bit entries = true ↔
      s.Admitted ∧ s.lateOutputs = {display} ∧ entries = display.receiptEntries bit := by
  simp [acceptObservation, accept_iff, and_assoc]

private def unionTerms {α : Type} {B : World ⥤ Type} {c : World}
    (term : α → Term B c) : List α → Term B c
  | [] => .zero
  | a :: rest => .union (term a) (unionTerms term rest)

private theorem unionTerms_wf {α : Type} {B : World ⥤ Type} {c : World}
    (term : α → Term B c) (values : List α) (formed : ∀ a, WF (term a)) :
    WF (unionTerms term values) := by
  induction values with
  | nil => trivial
  | cons a rest ih => exact ⟨formed a, ih⟩

private theorem mem_unionTerms {α : Type} {B : World ⥤ Type} {c d : World}
    (term : α → Term B c) (values : List α) (f : c ⟶ d) (b : B.obj d) :
    b ∈ (denote (unionTerms term values)).app f ↔
      ∃ a ∈ values, b ∈ (denote (term a)).app f := by
  classical
  induction values with
  | nil => change b ∈ (Behavior.empty (B := B)).app f ↔ _; simp [Behavior.empty]
  | cons a rest ih =>
    change b ∈ ((denote (term a)).union (denote (unionTerms term rest))).app f ↔ _
    rw [CurrentGenerated.mem_union_iff, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨v, hv, hb⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨v, Or.inr hv, hb⟩
    · rintro ⟨v, rfl | hv, hb⟩
      · exact Or.inl hb
      · exact Or.inr ⟨v, hv, hb⟩

def producer (s : Source) : Term input 0 :=
  unionTerms (fun a : Early => .ret a) s.alternatives

theorem producer_wf (s : Source) : WF s.producer :=
  unionTerms_wf _ _ fun _ => trivial

private def seedAtDisplay (k : Kind) : Term output 0 :=
  .seed ⟨1, leOfHom step, k⟩

private def rootCell (r : Row) : Term output 0 := unionTerms seedAtDisplay r.values

private def lateCell (r : Row) : Term output 1 :=
  unionTerms (fun k : Kind => .ret k) r.values

/-- Every source cell is a Stage term, including unused rows. -/
def cell (s : Source) (d : World) : input.obj d → Term output d :=
  if h : d = 0 then
    h.symm ▸ (fun a : Early => rootCell (s.root a))
  else
    ((world_cases d).resolve_left h).symm ▸ (fun a : Kind => lateCell (s.late a))

theorem cell_zero (s : Source) (a : Early) : s.cell 0 a = rootCell (s.root a) := by
  simp [cell]

theorem cell_one (s : Source) (a : Kind) : s.cell 1 a = lateCell (s.late a) := by
  have h : (1 : World) ≠ 0 := by decide
  simp [cell, h]

theorem cell_wf (s : Source) (d : World) (a : input.obj d) : WF (s.cell d a) := by
  rcases world_cases d with rfl | rfl
  · rw [cell_zero]
    exact unionTerms_wf _ _ fun _ => trivial
  · rw [cell_one]
    exact unionTerms_wf _ _ fun _ => trivial

theorem producer_app_root (s : Source) :
    (denote s.producer).app (𝟙 (0 : World)) = s.alternatives.toFinset := by
  classical
  apply Finset.ext (α := Early)
  intro a
  erw [producer, mem_unionTerms, List.mem_toFinset]
  constructor
  · rintro ⟨v, member, current⟩
    have same := (Behavior.pure_app_mem (B := input) (c := 0) v (𝟙 0) a).mp current
    rw [Functor.map_id_apply] at same
    simpa [same] using member
  · intro member
    exact ⟨a, member, (Behavior.pure_app_mem (B := input) (c := 0) a (𝟙 0) a).mpr
      ((input.map_id_apply 0 a).symm)⟩

theorem producer_app_step (s : Source) : (denote s.producer).app step = s.lateInputs := by
  classical
  apply Finset.ext (α := Kind)
  intro k
  erw [producer, mem_unionTerms]
  change (∃ a ∈ s.alternatives, (k : Kind) ∈ (Behavior.pure (B := input) (c := 0) a).app step) ↔
    (k : Kind) ∈ s.lateInputs
  erw [lateInputs, Finset.mem_image]
  simp only [List.mem_toFinset]
  constructor
  · rintro ⟨a, ha, hk⟩
    exact ⟨a, ha, ((Behavior.pure_app_mem (B := input) (c := 0) a step k).mp hk).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, (Behavior.pure_app_mem (B := input) (c := 0) a step _).mpr rfl⟩

private theorem seed_mem_step (k b : Kind) :
    b ∈ (denote (seedAtDisplay k)).app step ↔ b = k := by
  change b ∈ (Seeds.Seed.trajectory (B := output) ⟨1, leOfHom step, k⟩).app step ↔ _
  refine (Seeds.Seed.mem_trajectory _ step _).trans ?_
  constructor
  · rintro ⟨h, hb⟩
    change output.map (homOfLE h) k = b at hb
    rw [show homOfLE h = 𝟙 (1 : World) from Subsingleton.elim _ _,
      Functor.map_id_apply] at hb
    exact hb.symm
  · rintro rfl
    exact Seeds.seed_at_birth _

private theorem rootCell_app (r : Row) : (denote (rootCell r)).app step = r.members := by
  classical
  apply Finset.ext (α := Kind)
  intro k
  erw [rootCell, mem_unionTerms]
  change (∃ a ∈ r.values, (k : Kind) ∈ (denote (seedAtDisplay a)).app step) ↔
    (k : Kind) ∈ r.values.toFinset
  erw [List.mem_toFinset]
  simp [seed_mem_step]

private theorem lateCell_app (r : Row) :
    (denote (lateCell r)).app (𝟙 (1 : World)) = r.members := by
  classical
  apply Finset.ext (α := Kind)
  intro k
  erw [lateCell, mem_unionTerms]
  change (∃ v ∈ r.values, (k : Kind) ∈ (Behavior.pure (B := output) (c := 1) v).app (𝟙 (1 : World))) ↔
    (k : Kind) ∈ r.values.toFinset
  erw [List.mem_toFinset]
  simp only [Behavior.pure_current]
  constructor
  · rintro ⟨v, member, current⟩
    have same : k = v := Finset.mem_singleton.mp current
    simpa [same] using member
  · intro member
    exact ⟨k, member, Finset.mem_singleton_self k⟩

private theorem rootCell_restrict (r : Row) :
    (denote (rootCell r)).restrict step = denote (lateCell r) := by
  apply Behavior.ext
  intro d f
  obtain rfl := top_of_arrow f
  have hf : f = 𝟙 (1 : World) := Subsingleton.elim _ _
  subst f
  rw [DiscardChart.restrict_current, rootCell_app, lateCell_app]

private theorem cell_restrict_step (s : Source) (a : Early) :
    (denote (s.cell 0 a)).restrict step = denote (lateCell (s.root a)) := by
  rw [cell_zero, rootCell_restrict]

theorem coherent_iff_cells (s : Source) :
    s.Coherent ↔ Natural (c := (0 : World)) (fun d _ a => denote (s.cell d a)) := by
  constructor
  · intro h d e f g a
    rcases world_cases d with rfl | rfl
    · rcases world_cases e with rfl | rfl
      · rw [show g = 𝟙 (0 : World) from Subsingleton.elim _ _, Behavior.restrict_id,
          Functor.map_id_apply]
      · rw [show g = step from Subsingleton.elim _ _]
        change (denote (s.cell 0 a)).restrict step = denote (s.cell 1 (collapse a))
        rw [cell_restrict_step, cell_one]
        exact congrArg (fun r => denote (lateCell r)) ((coherent_iff s).mp h a)
    · obtain rfl := top_of_arrow g
      rw [show g = 𝟙 (1 : World) from Subsingleton.elim _ _, Behavior.restrict_id,
        Functor.map_id_apply]
  · intro h
    apply (coherent_iff s).mpr
    intro a
    have same : (denote (s.cell 0 a)).restrict step = denote (s.cell 1 (collapse a)) :=
      h 0 1 (𝟙 0) step a
    rw [cell_restrict_step, cell_one] at same
    apply Row.eq_of_members_eq
    rw [← lateCell_app, ← lateCell_app, same]

/-- The checked judgments factor the actual source table through the native kernel type. -/
noncomputable def Checked.kernel {s : Source} (p : Checked s) : input ⟶ diagram output where
  app d := ↾fun a => denote (s.cell d a)
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro a
    have root : (0 : World) ⟶ d := homOfLE (Fin.zero_le d)
    exact ((coherent_iff_cells s).mp p.formed.1 d e root f a).symm

def bind (s : Source) : Term output 0 := .bind s.producer (fun d _ a => s.cell d a)

theorem bind_wf_iff (s : Source) : WF s.bind ↔ s.Coherent := by
  refine ⟨fun h => (coherent_iff_cells s).mpr h.2.2, fun h => ?_⟩
  exact ⟨s.producer_wf, fun d _ a => s.cell_wf d a, (coherent_iff_cells s).mp h⟩

theorem Checked.producer_gate {s : Source} (p : Checked s) : GateThin gate (denote s.producer) := by
  intro d f hd
  change d = 1 at hd
  subst d
  rw [show f = step from Subsingleton.elim _ _, producer_app_step]
  exact p.formed.2.1

theorem Checked.kernel_gate {s : Source} (p : Checked s) (d : World) (a : input.obj d) :
    GateThin gate (p.kernel.app d a) := by
  intro e f he
  change e = 1 at he
  subst e
  change ((denote (s.cell d a)).app f).card ≤ 1
  rcases world_cases d with rfl | rfl
  · rw [show f = step from Subsingleton.elim _ _, cell_zero, rootCell_app]
    cases a
    · exact p.formed.2.2.1
    · exact p.formed.2.2.2.1
    · exact p.formed.2.2.2.2.1
  · rw [show f = 𝟙 (1 : World) from Subsingleton.elim _ _, cell_one, lateCell_app]
    cases a
    · exact p.formed.2.2.2.2.2.1
    · exact p.formed.2.2.2.2.2.2

theorem Checked.denote_bind {s : Source} (p : Checked s) :
    denote s.bind = (Safety.kleisli p.kernel).app 0 (denote s.producer) := by
  change bindRecord (denote s.producer) (fun d _ a => p.kernel.app d a) = _
  rw [bindRecord_global, Safety.kleisli_apply]

theorem Checked.bind_gate {s : Source} (p : Checked s) : GateThin gate (denote s.bind) := by
  rw [p.denote_bind]
  exact p.producer_gate.bind p.kernel p.kernel_gate

theorem bind_step_of_coherent (s : Source) (coherent : s.Coherent) :
    (denote s.bind).app step = s.lateOutputs := by
  classical
  apply Finset.ext (α := Kind)
  intro k
  change k ∈ (bindRecord (denote s.producer) (fun d _ a => denote (s.cell d a))).app step ↔ _
  erw [mem_bindRecord _ _ ((coherent_iff_cells s).mp coherent), producer_app_step]
  change (∃ a ∈ s.lateInputs, (k : Kind) ∈ (denote (s.cell 1 a)).app (𝟙 (1 : World))) ↔
    (k : Kind) ∈ s.lateOutputs
  erw [lateOutputs, Finset.mem_biUnion]
  constructor <;> rintro ⟨a, ha, hk⟩ <;> refine ⟨a, ha, ?_⟩
  · rwa [cell_one, lateCell_app] at hk
  · rwa [cell_one, lateCell_app]

theorem Checked.bind_step {s : Source} (p : Checked s) :
    (denote s.bind).app step = s.lateOutputs :=
  bind_step_of_coherent s p.formed.1

theorem Checked.outputs_eq_singleton {s : Source} (p : Checked s) (k : Kind)
    (member : k ∈ s.lateOutputs) : s.lateOutputs = {k} := by
  have thin := p.bind_gate 1 step rfl
  rw [p.bind_step] at thin
  exact Finset.eq_singleton_iff_unique_mem.mpr
    ⟨member, fun a ha => Finset.card_le_one.mp thin a ha k member⟩

theorem Checked.bind_safe {s : Source} (p : Checked s) :
    DiscardChart.Safe (𝟙 output) (denote s.bind) :=
  safe_of_separates gate_separates p.bind_gate

theorem Checked.bind_pure {s : Source} (p : Checked s) (k : Kind)
    (member : k ∈ s.lateOutputs) : (denote s.bind).restrict step = Behavior.pure k := by
  have derived := p.bind_step
  have present : k ∈ (denote s.bind).app step := derived ▸ member
  exact p.bind_safe 1 step k present

end Source

end Minerva.Experiments.FutureEvidence.GateSource

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Source.acceptObservation_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Source.acceptObservation_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Source.bind_wf_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Source.bind_wf_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Source.Checked.denote_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Source.Checked.denote_bind

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Source.Checked.bind_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Source.Checked.bind_pure

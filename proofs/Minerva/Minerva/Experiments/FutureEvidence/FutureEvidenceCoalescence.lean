import Minerva.Experiments.FutureEvidence.FutureEvidenceThresholdRegions
import MinervaOrder.FunctorToTypesSlice

/-!
# Structurally admitted coalescing quotient displays

Merge thresholds define equivalence at every endpoint. Label projections
respect those equivalences before they are lifted to actual quotient values.
-/

namespace MinervaOrder.FutureEvidence.Coalescence

open CategoryTheory

universe u

variable {Label : Type u}

def Valid (merge : Label → Label → ℕ∞) : Prop :=
  (∀ i, merge i i = 0) ∧ (∀ i j, merge i j = merge j i) ∧
    ∀ i j k, merge i k ≤ max (merge i j) (merge j k)

instance [Fintype Label] (merge : Label → Label → ℕ∞) : Decidable (Valid merge) := by
  unfold Valid
  infer_instance

structure Descriptor (Label : Type u) where
  merge : Label → Label → ℕ∞
  valid : Valid merge

def admit [Fintype Label] (merge : Label → Label → ℕ∞) : Option (Descriptor Label) :=
  if valid : Valid merge then some ⟨merge, valid⟩ else none

theorem admit_some_iff [Fintype Label] (merge : Label → Label → ℕ∞)
    (d : Descriptor Label) : admit merge = some d ↔ d.merge = merge := by
  unfold admit
  split_ifs with valid
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      rfl
    · intro same
      cases d
      cases same
      rfl
  · constructor
    · intro impossible
      cases impossible
    · intro same
      exact False.elim (valid (same ▸ d.valid))

theorem admit_none_iff [Fintype Label] (merge : Label → Label → ℕ∞) :
    admit merge = none ↔ ¬ Valid merge := by
  unfold admit
  split_ifs <;> simp_all

def Descriptor.setoid (d : Descriptor Label) (count : Nat) : Setoid Label where
  r i j := d.merge i j ≤ count
  iseqv := {
    refl i := by rw [d.valid.1 i]; exact zero_le
    symm := fun {i j} same => by rwa [d.valid.2.1 j i]
    trans := fun {i j k} ij jk => (d.valid.2.2 i j k).trans (max_le ij jk)
  }

abbrev Descriptor.Value (d : Descriptor Label) (count : Nat) := Quotient (d.setoid count)

def Descriptor.label (d : Descriptor Label) (count : Nat) (l : Label) : d.Value count :=
  Quotient.mk (d.setoid count) l

@[simp]
theorem Descriptor.label_eq_iff (d : Descriptor Label) (count : Nat) (i j : Label) :
    d.label count i = d.label count j ↔ d.merge i j ≤ count :=
  ⟨Quotient.exact, fun same => @Quotient.sound Label (d.setoid count) i j same⟩

def Descriptor.move (d : Descriptor Label) {before after : Nat} (h : before ≤ after) :
    d.Value before → d.Value after :=
  Quotient.map id (fun _ _ same => same.trans (by exact_mod_cast h))

@[simp]
theorem Descriptor.move_label (d : Descriptor Label) {before after : Nat} (h : before ≤ after)
    (l : Label) : d.move h (d.label before l) = d.label after l := rfl

instance (d : Descriptor Label) (count : Nat) [Finite Label] : Finite (d.Value count) :=
  Quotient.finite _

variable {Atom : Type u}

def Descriptor.diagram (d : Descriptor Label) : Finset Atom ⥤ Type u where
  obj w := d.Value w.card
  map f := ↾d.move (Finset.card_le_card (leOfHom f))
  map_id _ := by
    ext x
    exact Quotient.inductionOn x (fun _ => rfl)
  map_comp _ _ := by
    ext x
    exact Quotient.inductionOn x (fun _ => rfl)

@[simp]
theorem Descriptor.map_label (d : Descriptor Label) {w z : Finset Atom} (f : w ⟶ z)
    (l : Label) : (d.diagram (Atom := Atom)).map f (d.label w.card l) = d.label z.card l := rfl

variable {Index : Type u}

structure Projection (total : Descriptor Label) (index : Descriptor Index) where
  label : Label → Index
  respects : ∀ i j, index.merge (label i) (label j) ≤ total.merge i j

def Projection.admit [Fintype Label] (total : Descriptor Label) (index : Descriptor Index)
    (label : Label → Index) : Option (Projection total index) :=
  if valid : ∀ i j, index.merge (label i) (label j) ≤ total.merge i j then
    some ⟨label, valid⟩ else none

theorem Projection.admit_some_iff [Fintype Label] (total : Descriptor Label)
    (index : Descriptor Index) (label : Label → Index) (p : Projection total index) :
    Projection.admit total index label = some p ↔ p.label = label := by
  unfold Projection.admit
  split_ifs with valid
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      rfl
    · intro same
      cases p
      cases same
      rfl
  · constructor
    · intro impossible
      cases impossible
    · intro same
      exact False.elim (valid (same ▸ p.respects))

theorem Projection.admit_none_iff [Fintype Label] (total : Descriptor Label)
    (index : Descriptor Index) (label : Label → Index) :
    Projection.admit total index label = none ↔
      ¬ ∀ i j, index.merge (label i) (label j) ≤ total.merge i j := by
  unfold Projection.admit
  split_ifs <;> simp_all

def Projection.map {total : Descriptor Label} {index : Descriptor Index}
    (p : Projection total index) (count : Nat) : total.Value count → index.Value count :=
  Quotient.map p.label (fun i j same => (p.respects i j).trans same)

@[simp]
theorem Projection.map_label {total : Descriptor Label} {index : Descriptor Index}
    (p : Projection total index) (count : Nat) (l : Label) :
    p.map count (total.label count l) = index.label count (p.label l) := rfl

def Projection.natural {total : Descriptor Label} {index : Descriptor Index}
    (p : Projection total index) : total.diagram (Atom := Atom) ⟶ index.diagram where
  app w := ↾p.map w.card
  naturality _ _ _ := by
    ext x
    exact Quotient.inductionOn x (fun _ => rfl)

def Projection.fibres {total : Descriptor Label} {index : Descriptor Index}
    (p : Projection total index) : (index.diagram (Atom := Atom)).Elements ⥤ Type u :=
  FunctorToTypesSlice.fiberFunctor (Over.mk p.natural)

/-- A total value retains its projection and the proof of its actual fibre. -/
def Projection.graphMap {total : Descriptor Label} {index : Descriptor Index}
    (p : Projection total index) : total.diagram (Atom := Atom) ⟶
      FunctorToTypesSlice.totalFunctor p.fibres where
  app w := ↾fun x => ⟨p.map w.card x, ⟨x, rfl⟩⟩
  naturality _ _ _ := by
    ext x
    exact Quotient.inductionOn x (fun _ => rfl)

end MinervaOrder.FutureEvidence.Coalescence

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.admit_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.admit_some_iff

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.admit_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.admit_none_iff

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Descriptor.label_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Descriptor.label_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Descriptor.move_label' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Descriptor.move_label

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Descriptor.map_label' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Descriptor.map_label

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Projection.admit_some_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Projection.admit_some_iff

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Projection.admit_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Projection.admit_none_iff

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Projection.map_label' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Projection.map_label

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.admit

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Descriptor.setoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Descriptor.setoid

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Descriptor.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Descriptor.move

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Descriptor.diagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Descriptor.diagram

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Projection.admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Projection.admit

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Projection.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Projection.map

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Projection.natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Projection.natural

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Projection.fibres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Projection.fibres

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Projection.graphMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Projection.graphMap

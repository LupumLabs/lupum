import Minerva.Experiments.FutureEvidence.FutureEvidenceQuotientSections

/-!
# Typed guarded-row compilation for admitted quotient families

The emitted code retains the source label and birth. Its guard supplies the
dependent fibre proof only at active endpoints of the selected argument.
-/

namespace MinervaOrder.FutureEvidence.Coalescence

open CategoryTheory ThresholdRegions FunctorToTypesSlice Seeds

universe u

variable {Atom Label Index : Type u} [DecidableEq Atom]
  {total : Descriptor Label} {index : Descriptor Index}
  {root support : Finset Atom}

def Code.select (p : Projection total index) (q : Index) (s : Code Label root support) :
    Code Label root support :=
  { s with guard := s.guard.intersection (cardinality support (index.merge (p.label s.label) q)) }

theorem Code.select_fields (p : Projection total index) (q : Index)
    (s : Code Label root support) :
    (s.select p q).birth = s.birth ∧ (s.select p q).label = s.label := ⟨rfl, rfl⟩

@[simp]
theorem Code.select_active (p : Projection total index) (q : Index)
    (s : Code Label root support) (w : Finset Atom) :
    (s.select p q).active.Holds w ↔
      s.active.Holds w ∧ index.merge (p.label s.label) q ≤ w.card := by
  simp only [Code.holds_active, Code.select, Table.holds_intersection, holds_cardinality]
  tauto

structure RowCode (p : Projection total index) (q : Index) (root support : Finset Atom) where
  code : Code Label root support
  aligned : ∀ w, code.active.Holds w → index.merge (p.label code.label) q ≤ w.card

def compileRow (p : Projection total index) (q : Index) (s : Code Label root support) :
    RowCode p q root support where
  code := s.select p q
  aligned w active := ((Code.select_active p q s w).mp active).2

def queryRoot (_p : Projection total index) (q : Index) (root : Finset Atom) :
    (index.diagram (Atom := Atom)).Elements := ⟨root, index.label root.card q⟩

omit [DecidableEq Atom] in
theorem query_endpoint (p : Projection total index) (q : Index)
    {y : (index.diagram (Atom := Atom)).Elements} (g : queryRoot p q root ⟶ y) :
    index.label y.1.card q = y.2 := g.property

def RowCode.interpret {p : Projection total index} {q : Index} (s : RowCode p q root support) :
    PartialSections.Entry p.fibres (queryRoot p q root) where
  domain := {
    app {y} _ := s.code.active.Holds y.1
    transport _ h active := s.code.active.persistent (leOfHom h.val) active
  }
  value {y} g active := ⟨total.label y.1.card s.code.label,
    ((index.label_eq_iff y.1.card _ _).mpr (s.aligned y.1 active)).trans (query_endpoint p q g)⟩
  naturality _ _ _ := by
    apply Subtype.ext
    rfl

noncomputable def rowDenote {p : Projection total index} {q : Index}
    (rows : List (RowCode p q root support)) : Behavior p.fibres (queryRoot p q root) :=
  PartialSections.denote (rows.map RowCode.interpret)

theorem mem_rowDenote {p : Projection total index} {q : Index}
    (rows : List (RowCode p q root support))
    {y : (index.diagram (Atom := Atom)).Elements} (g : queryRoot p q root ⟶ y)
    (v : p.fibres.obj y) : v ∈ (rowDenote rows).app g ↔
      ∃ s ∈ rows, s.code.active.Holds y.1 ∧ total.label y.1.card s.code.label = v.val := by
  classical
  rw [rowDenote, PartialSections.mem_denote]
  simp only [List.mem_map]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, active, same⟩
    exact ⟨t, ht, active, congrArg Subtype.val same⟩
  · rintro ⟨s, hs, active, same⟩
    exact ⟨s.interpret, ⟨s, hs, rfl⟩, active, Subtype.ext same⟩

omit [DecidableEq Atom] in
theorem Projection.graphMap_eq_cell (p : Projection total index)
    {y : (index.diagram (Atom := Atom)).Elements} (b : total.Value y.1.card)
    (v : p.fibres.obj y) :
    p.graphMap.app y.1 b = dependentCell p.fibres y.2 v ↔ b = v.val := by
  constructor
  · intro same
    exact congrArg (fun cell : (totalFunctor p.fibres).obj y.1 =>
      (show total.Value y.1.card from cell.2.val)) same
  · intro same
    subst b
    obtain ⟨w, a⟩ := y
    change { b : total.Value w.card // p.map w.card b = a } at v
    change (⟨p.map w.card v.val, ⟨v.val, rfl⟩⟩ :
      Σ a : index.Value w.card, { b : total.Value w.card // p.map w.card b = a }) = ⟨a, v⟩
    obtain ⟨v, aligned⟩ := v
    cases aligned
    rfl

def selectRows (p : Projection total index) (q : Index)
    (graph : List (Code Label root support)) : List (RowCode p q root support) :=
  graph.map (compileRow p q)

theorem selectRows_length (p : Projection total index) (q : Index)
    (graph : List (Code Label root support)) : (selectRows p q graph).length = graph.length := by
  simp [selectRows]

/-- Actual guarded output codes denote selection from the interpreted total graph. -/
theorem selectRows_realizes (p : Projection total index) (q : Index)
    (graph : List (Code Label root support)) :
    rowDenote (selectRows p q graph) =
      (graphRows ((denote total graph).map p.graphMap)).app
        (d := queryRoot p q root) (𝟙 root) := by
  classical
  apply Behavior.ext
  intro y g
  apply Finset.ext
  intro v
  rw [mem_rowDenote, mem_graphRows]
  change (∃ s ∈ selectRows p q graph, s.code.active.Holds y.1 ∧
    total.label y.1.card s.code.label = v.val) ↔
      dependentCell p.fibres y.2 v ∈ ((denote total graph).app g.val).image (p.graphMap.app y.1)
  rw [Finset.mem_image]
  simp only [mem_denote, Projection.graphMap_eq_cell, selectRows, List.mem_map]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, active, same⟩
    have source := ((Code.select_active p q t y.1).mp active).1
    exact ⟨total.label y.1.card t.label, ⟨t, ht, source, rfl⟩, same⟩
  · rintro ⟨b, ⟨s, hs, active, rfl⟩, same⟩
    have projected : index.label y.1.card (p.label s.label) = y.2 := by
      have same_projection := congrArg (p.map y.1.card) same
      exact same_projection.trans v.property
    have aligned : index.merge (p.label s.label) q ≤ y.1.card :=
      (index.label_eq_iff y.1.card _ _).mp (projected.trans (query_endpoint p q g).symm)
    exact ⟨compileRow p q s, ⟨s, hs, rfl⟩,
      (Code.select_active p q s y.1).mpr ⟨active, aligned⟩, same⟩

end MinervaOrder.FutureEvidence.Coalescence

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Code.select_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Code.select_fields

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Code.select_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Code.select_active

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.query_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.query_endpoint

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.mem_rowDenote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.mem_rowDenote

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Projection.graphMap_eq_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Projection.graphMap_eq_cell

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.selectRows_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.selectRows_length

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.selectRows_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.selectRows_realizes

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Code.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Code.select

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.compileRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.compileRow

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.RowCode.interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.RowCode.interpret

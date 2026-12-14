import Minerva.Experiments.FutureEvidence.FutureEvidencePartialSections
import Minerva.Experiments.FutureEvidence.FutureEvidenceGraph

/-!
# Dependent elimination of finite partial-section graphs

Activation retains a witness in the total display and aligns its index only
at the actual endpoint. No inhabitant of an inactive root fibre is needed.
-/

namespace MinervaOrder.FutureEvidence.PartialSections

open CategoryTheory FunctorToTypesSlice Seeds

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {D : A.Elements ⥤ Type u} {root : C}

theorem cell_has_index {w : C} (cell : (totalFunctor D).obj w) (a : A.obj w) :
    (∃ d : D.obj ⟨w, a⟩, cell = dependentCell D a d) ↔ cell.1 = a := by
  obtain ⟨b, d⟩ := cell
  constructor
  · rintro ⟨e, same⟩
    exact congrArg Sigma.fst same
  · intro same
    cases same
    exact ⟨d, rfl⟩

def rowDomain (s : Entry (totalFunctor D) root) {x : A.Elements} (f : root ⟶ x.1) :
    Domain x where
  app {y} g := ∃ d : D.obj y, ∃ active : s.domain.app (f ≫ g.val),
    s.value (f ≫ g.val) active = dependentCell D y.2 d
  transport := by
    intro y z g h active
    obtain ⟨d, hd, same⟩ := active
    refine ⟨D.map h d, ?_⟩
    have moved := congrArg ((totalFunctor D).map h.val) same
    rw [s.naturality, map_dependentCell D h.val h.property] at moved
    have active' := s.domain.transport (f ≫ g.val) h.val hd
    simpa only [CategoryOfElements.comp_val, Category.assoc] using
      (show ∃ a : s.domain.app ((f ≫ g.val) ≫ h.val),
        s.value ((f ≫ g.val) ≫ h.val) a = dependentCell D z.2 (D.map h d) from
        ⟨active', moved⟩)

theorem rowDomain_iff (s : Entry (totalFunctor D) root) {x y : A.Elements}
    (f : root ⟶ x.1) (g : x ⟶ y) :
    (rowDomain s f).app g ↔
      ∃ active : s.domain.app (f ≫ g.val), (s.value (f ≫ g.val) active).1 = y.2 := by
  constructor
  · rintro ⟨d, active, same⟩
    exact ⟨active, (cell_has_index _ _).mp ⟨d, same⟩⟩
  · rintro ⟨active, same⟩
    obtain ⟨d, cell⟩ := (cell_has_index _ _).mpr same
    exact ⟨d, active, cell⟩

noncomputable def rowValue (s : Entry (totalFunctor D) root) {x y : A.Elements}
    (f : root ⟶ x.1) (g : x ⟶ y) (active : (rowDomain s f).app g) : D.obj y :=
  Classical.choose active

theorem rowValue_cell (s : Entry (totalFunctor D) root) {x y : A.Elements}
    (f : root ⟶ x.1) (g : x ⟶ y) (active : (rowDomain s f).app g) :
    ∃ hs : s.domain.app (f ≫ g.val),
      s.value (f ≫ g.val) hs = dependentCell D y.2 (rowValue s f g active) :=
  Classical.choose_spec active

noncomputable def rowEntry (s : Entry (totalFunctor D) root) {x : A.Elements}
    (f : root ⟶ x.1) : Entry D x where
  domain := rowDomain s f
  value g active := rowValue s f g active
  naturality := by
    intro y z g h active
    apply dependentCell_injective D z.2
    obtain ⟨hs, same⟩ := rowValue_cell s f g active
    have moved := congrArg ((totalFunctor D).map h.val) same
    rw [s.naturality, map_dependentCell D h.val h.property] at moved
    obtain ⟨ht, next⟩ := rowValue_cell s f (g ≫ h) ((rowDomain s f).transport g h active)
    simp only [CategoryOfElements.comp_val, Category.assoc] at moved next
    exact moved.symm.trans next

@[simp]
theorem mem_rowEntry (s : Entry (totalFunctor D) root) {x y : A.Elements}
    (f : root ⟶ x.1) (g : x ⟶ y) (d : D.obj y) :
    d ∈ (rowEntry s f).behavior.app g ↔
      dependentCell D y.2 d ∈ s.behavior.app (f ≫ g.val) := by
  rw [Entry.mem_behavior, Entry.mem_behavior]
  constructor
  · rintro ⟨active, rfl⟩
    exact rowValue_cell s f g active
  · rintro ⟨active, same⟩
    have aligned : (rowDomain s f).app g := ⟨d, active, same⟩
    refine ⟨aligned, ?_⟩
    apply dependentCell_injective D y.2
    obtain ⟨hs, cell⟩ := rowValue_cell s f g aligned
    exact cell.symm.trans same

noncomputable def select (p : List (Entry (totalFunctor D) root)) {x : A.Elements}
    (f : root ⟶ x.1) : List (Entry D x) := p.map (fun s => rowEntry s f)

theorem select_length (p : List (Entry (totalFunctor D) root)) {x : A.Elements}
    (f : root ⟶ x.1) : (select p f).length = p.length := by simp [select]

/-- The target is the existing compatible family, at every future arrow. -/
theorem select_realizes (p : List (Entry (totalFunctor D) root)) {x : A.Elements}
    (f : root ⟶ x.1) : denote (select p f) = (graphRows (denote p)).app f := by
  classical
  apply Behavior.ext
  intro y g
  ext d
  rw [mem_graphRows]
  simp only [mem_denote, select, List.mem_map]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, active, same⟩
    have member := (Entry.mem_behavior (rowEntry t f) g d).mpr ⟨active, same⟩
    obtain ⟨hs, cell⟩ := (Entry.mem_behavior t (f ≫ g.val) _).mp
      ((mem_rowEntry t f g d).mp member)
    exact ⟨t, ht, hs, cell⟩
  · rintro ⟨s, hs, active, same⟩
    have member := (mem_rowEntry s f g d).mpr
      ((Entry.mem_behavior s (f ≫ g.val) _).mpr ⟨active, same⟩)
    obtain ⟨h, value⟩ := (Entry.mem_behavior (rowEntry s f) g d).mp member
    exact ⟨rowEntry s f, ⟨s, hs, rfl⟩, h, value⟩

theorem select_compatible (p : List (Entry (totalFunctor D) root))
    {x y : A.Elements} (f : root ⟶ x.1) (g : x ⟶ y) :
    (denote (select p f)).restrict g = denote (select p (f ≫ g.val)) := by
  rw [select_realizes, select_realizes]
  exact (graphRows (denote p)).naturality f g

end MinervaOrder.FutureEvidence.PartialSections

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.cell_has_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.cell_has_index

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.rowDomain_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.rowDomain_iff

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.rowValue_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.rowValue_cell

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.mem_rowEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.mem_rowEntry

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.select_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.select_length

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.select_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.select_realizes

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.select_compatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.select_compatible

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.rowDomain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.rowDomain

/-- info: 'MinervaOrder.FutureEvidence.PartialSections.rowEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.PartialSections.rowEntry

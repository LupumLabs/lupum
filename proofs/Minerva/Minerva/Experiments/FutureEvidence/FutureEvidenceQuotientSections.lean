import Minerva.Experiments.FutureEvidence.FutureEvidenceCoalescence
import Minerva.Experiments.FutureEvidence.FutureEvidencePartialRows

/-!
# Exact comparison of guarded quotient-label sections

Codes retain their source birth and label. A common support contains every
birth; alignment uses the existing exact support-enlargement operation.
-/

namespace MinervaOrder.FutureEvidence.Coalescence

open CategoryTheory ThresholdRegions

universe u

variable {Atom Label : Type u} [DecidableEq Atom]

def cardinality (support : Finset Atom) (threshold : ℕ∞) : Table support :=
  (Table.constant ∅ threshold).enlarge (Finset.empty_subset support)

@[simp]
theorem holds_cardinality (support w : Finset Atom) (threshold : ℕ∞) :
    (cardinality support threshold).Holds w ↔ threshold ≤ w.card := by
  rw [cardinality, Table.holds_enlarge]
  simp [Table.Holds, Table.constant]

structure Code (Label : Type u) (root support : Finset Atom) where
  birth : Finset Atom
  after : root ⊆ birth
  supported : birth ⊆ support
  label : Label
  guard : Table support

variable {root support : Finset Atom}

def Code.active (s : Code Label root support) : Table support :=
  s.guard.intersection ((Table.principal s.birth).enlarge s.supported)

@[simp]
theorem Code.holds_active (s : Code Label root support) (w : Finset Atom) :
    s.active.Holds w ↔ s.guard.Holds w ∧ s.birth ⊆ w := by
  simp [Code.active, Table.holds_enlarge]

def Code.restrict (s : Code Label root support) {later : Finset Atom} (_f : root ⟶ later) :
    Code Label later (support ∪ later) where
  birth := s.birth ∪ later
  after := Finset.subset_union_right
  supported := Finset.union_subset_union s.supported (Finset.Subset.refl _)
  label := s.label
  guard := s.guard.restrict later

theorem Code.restrict_active (s : Code Label root support) {later w : Finset Atom}
    (f : root ⟶ later) (after : later ⊆ w) :
    (s.restrict f).active.Holds w ↔ s.active.Holds w := by
  simp [Code.holds_active, Code.restrict, Table.restrict, Table.holds_enlarge,
    Finset.union_subset_iff, after]

def Code.interpret (d : Descriptor Label) (s : Code Label root support) :
    PartialSections.Entry (d.diagram (Atom := Atom)) root where
  domain := s.active.domain root
  value {w} _ _ := d.label w.card s.label
  naturality _ _ _ := rfl

noncomputable def denote (d : Descriptor Label) (p : List (Code Label root support)) :
    Behavior d.diagram root := PartialSections.denote (p.map (Code.interpret d))

@[simp]
theorem mem_denote (d : Descriptor Label) (p : List (Code Label root support))
    {w : Finset Atom} (f : root ⟶ w) (b : (d.diagram (Atom := Atom)).obj w) :
    b ∈ (denote d p).app f ↔
      ∃ s ∈ p, s.active.Holds w ∧ d.label w.card s.label = b := by
  classical
  rw [denote, PartialSections.mem_denote]
  simp only [List.mem_map]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, active, same⟩
    exact ⟨t, ht, active, same⟩
  · rintro ⟨s, hs, active, same⟩
    exact ⟨Code.interpret d s, ⟨s, hs, rfl⟩, active, same⟩

theorem denote_restrict (d : Descriptor Label) (p : List (Code Label root support))
    {later : Finset Atom} (f : root ⟶ later) :
    denote d (p.map (fun s => s.restrict f)) = (denote d p).restrict f := by
  classical
  apply Behavior.ext
  intro w g
  apply Finset.ext
  intro b
  change b ∈ (denote d (p.map (fun s => s.restrict f))).app g ↔
    b ∈ (denote d p).app (f ≫ g)
  rw [mem_denote, mem_denote]
  simp only [List.mem_map]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, active, same⟩
    exact ⟨t, ht, (t.restrict_active f (leOfHom g)).mp active, same⟩
  · rintro ⟨s, hs, active, same⟩
    exact ⟨s.restrict f, ⟨s, hs, rfl⟩, (s.restrict_active f (leOfHom g)).mpr active, same⟩

def Code.matching (d : Descriptor Label) (s t : Code Label root support) : Table support :=
  (s.active.intersection t.active).intersection
    (cardinality support (d.merge s.label t.label))

@[simp]
theorem Code.holds_matching (d : Descriptor Label) (s t : Code Label root support)
    (w : Finset Atom) : (s.matching d t).Holds w ↔
      s.active.Holds w ∧ t.active.Holds w ∧ d.label w.card s.label = d.label w.card t.label := by
  simp only [Code.matching, Table.holds_intersection, holds_cardinality,
    Descriptor.label_eq_iff, and_assoc]

def Code.intersect (d : Descriptor Label) (s t : Code Label root support) :
    Code Label root support := { s with guard := s.matching d t }

@[simp]
theorem Code.intersect_active (d : Descriptor Label) (s t : Code Label root support)
    (w : Finset Atom) : (s.intersect d t).active.Holds w ↔ (s.matching d t).Holds w := by
  rw [Code.holds_active]
  change (s.matching d t).Holds w ∧ s.birth ⊆ w ↔ (s.matching d t).Holds w
  constructor
  · exact And.left
  · intro matched
    exact ⟨matched, ((s.holds_active w).mp ((s.holds_matching d t w).mp matched).1).2⟩

def intersect (d : Descriptor Label) (p q : List (Code Label root support)) :
    List (Code Label root support) := p.flatMap fun s => q.map (s.intersect d)

theorem intersect_length (d : Descriptor Label) (p q : List (Code Label root support)) :
    (intersect d p q).length = p.length * q.length := by
  induction p with
  | nil => simp [intersect]
  | cons s p ih =>
    change (q.map (s.intersect d) ++ intersect d p q).length = (s :: p).length * q.length
    simp only [List.length_append, List.length_map, List.length_cons, ih, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

theorem intersect_realizes (d : Descriptor Label) (p q : List (Code Label root support)) :
    denote d (intersect d p q) = Seeds.nativeMeet (denote d p) (denote d q) := by
  classical
  apply Behavior.ext
  intro w f
  apply Finset.ext
  intro b
  change b ∈ (denote d (intersect d p q)).app f ↔
    b ∈ (denote d p).app f ∩ (denote d q).app f
  simp only [mem_denote, intersect, List.mem_flatMap, List.mem_map, Finset.mem_inter]
  constructor
  · rintro ⟨r, ⟨s, hs, t, ht, rfl⟩, active, same⟩
    obtain ⟨left, right, matched⟩ :=
      (s.holds_matching d t w).mp ((s.intersect_active d t w).mp active)
    exact ⟨⟨s, hs, left, same⟩, ⟨t, ht, right, matched.symm.trans same⟩⟩
  · rintro ⟨⟨s, hs, left, same⟩, ⟨t, ht, right, target⟩⟩
    exact ⟨s.intersect d t, ⟨s, hs, t, ht, rfl⟩,
      (s.intersect_active d t w).mpr
        ((s.holds_matching d t w).mpr ⟨left, right, same.trans target.symm⟩), same⟩

def coverage (d : Descriptor Label) (s : Code Label root support) :
    List (Code Label root support) → Table support
  | [] => Table.constant support ⊤
  | t :: q => (s.matching d t).union (coverage d s q)

@[simp]
theorem holds_coverage (d : Descriptor Label) (s : Code Label root support)
    (q : List (Code Label root support)) (w : Finset Atom) :
    (coverage d s q).Holds w ↔ ∃ t ∈ q, (s.matching d t).Holds w := by
  induction q with
  | nil => simp [coverage, Table.Holds, Table.constant]
  | cons t q ih => simp only [coverage, Table.holds_union, ih, List.mem_cons]; aesop

noncomputable def containment (d : Descriptor Label) :
    List (Code Label root support) → List (Code Label root support) → Table support
  | [], _ => Table.constant support 0
  | s :: p, q => (s.active.implication (coverage d s q)).intersection (containment d p q)

theorem containment_members (d : Descriptor Label) (p q : List (Code Label root support))
    (w : Finset Atom) : (containment d p q).Holds w ↔
      ∀ s ∈ p, (s.active.implication (coverage d s q)).Holds w := by
  induction p with
  | nil => simp [containment, Table.Holds, Table.constant]
  | cons s p ih => simp only [containment, Table.holds_intersection, ih, List.mem_cons]; aesop

/-- Comparison quantifies over the complete native tails of the interpreted records. -/
theorem containment_realizes [Infinite Atom] (d : Descriptor Label)
    (p q : List (Code Label root support)) {w : Finset Atom} (after : root ⊆ w) :
    (containment d p q).Holds w ↔ ∀ (z : Finset Atom) (wz : w ⊆ z),
      (denote d p).app (homOfLE (after.trans wz)) ⊆
        (denote d q).app (homOfLE (after.trans wz)) := by
  rw [containment_members]
  constructor
  · intro covered z wz b member
    obtain ⟨s, hs, active, rfl⟩ := (mem_denote d p _ b).mp member
    have event := (Table.holds_implication _ _ w).mp (covered s hs) z wz active
    obtain ⟨t, ht, matched⟩ := (holds_coverage d s q z).mp event
    obtain ⟨_, ht_active, same⟩ := (Code.holds_matching d s t z).mp matched
    exact (mem_denote d q _ _).mpr ⟨t, ht, ht_active, same.symm⟩
  · intro included s hs
    apply (Table.holds_implication _ _ w).mpr
    intro z wz active
    have source := (mem_denote d p (homOfLE (after.trans wz)) _).mpr ⟨s, hs, active, rfl⟩
    obtain ⟨t, ht, target, same⟩ := (mem_denote d q _ _).mp (included z wz source)
    exact (holds_coverage d s q z).mpr
      ⟨t, ht, (Code.holds_matching d s t z).mpr ⟨active, target, same.symm⟩⟩

noncomputable def equality (d : Descriptor Label) (p q : List (Code Label root support)) :
    Table support := (containment d p q).intersection (containment d q p)

theorem equality_realizes [Infinite Atom] (d : Descriptor Label)
    (p q : List (Code Label root support)) {w : Finset Atom} (after : root ⊆ w) :
    (equality d p q).Holds w ↔
      (denote d p).restrict (homOfLE after) = (denote d q).restrict (homOfLE after) := by
  rw [equality, Table.holds_intersection, containment_realizes d p q after,
    containment_realizes d q p after]
  constructor
  · rintro ⟨pq, qp⟩
    apply Behavior.ext
    intro z f
    exact Finset.Subset.antisymm (pq z (leOfHom f)) (qp z (leOfHom f))
  · intro same
    have components (z : Finset Atom) (wz : w ⊆ z) :=
      congrArg (fun R : Behavior d.diagram w => R.app (homOfLE wz)) same
    exact ⟨fun z wz => (components z wz).subset, fun z wz => (components z wz).superset⟩

end MinervaOrder.FutureEvidence.Coalescence

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.holds_cardinality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.holds_cardinality

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Code.holds_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Code.holds_active

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Code.restrict_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Code.restrict_active

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.mem_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.mem_denote

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.denote_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.denote_restrict

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Code.holds_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Code.holds_matching

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Code.intersect_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Code.intersect_active

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.intersect_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.intersect_length

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.intersect_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.intersect_realizes

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.holds_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.holds_coverage

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.containment_members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.containment_members

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.containment_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.containment_realizes

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.equality_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.equality_realizes

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.cardinality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.cardinality

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Code.active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Code.active

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Code.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Code.restrict

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Code.interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Code.interpret

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Code.matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Code.matching

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Code.intersect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Code.intersect

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.coverage

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.containment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.containment

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.equality

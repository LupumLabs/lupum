import MinervaOrder.FutureEvidenceSeedRestriction
import Mathlib.Data.Finset.SDiff

/-!
# Finite bases for future containment of represented evidence

Matching worlds contribute only the atoms not supplied by the source birth.
The constructor retains occurrences and needs no totality oracle. Its result
covers every future root where containment holds on the entire remaining cone.
-/

namespace MinervaOrder.FutureEvidence.Seeds.Containment

open CategoryTheory

universe u

variable {Atom : Type u} [DecidableEq Atom]

abbrev Rooted (root : Finset Atom) := {w : Finset Atom // root ⊆ w}

variable {root : Finset Atom}

def Covers (basis : List (Rooted root)) (w : Finset Atom) : Prop :=
  ∃ birth ∈ basis, birth.val ⊆ w

def combine (p q : List (Rooted root)) : List (Rooted root) :=
  p.flatMap fun a => q.map fun b =>
    ⟨a.val ∪ b.val, a.property.trans Finset.subset_union_left⟩

def product : List (List (Rooted root)) → List (Rooted root)
  | [] => [⟨root, Finset.Subset.refl root⟩]
  | row :: rows => combine row (product rows)

theorem combine_covers (p q : List (Rooted root)) (w : Finset Atom) :
    Covers (combine p q) w ↔ Covers p w ∧ Covers q w := by
  simp only [Covers, combine, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩
    exact ⟨⟨a, ha, Finset.subset_union_left.trans h⟩,
      ⟨b, hb, Finset.subset_union_right.trans h⟩⟩
  · rintro ⟨⟨a, ha, hw⟩, ⟨b, hb, hz⟩⟩
    exact ⟨_, ⟨a, ha, b, hb, rfl⟩, Finset.union_subset hw hz⟩

theorem product_covers (rows : List (List (Rooted root))) (w : Rooted root) :
    Covers (product rows) w.val ↔ ∀ row ∈ rows, Covers row w.val := by
  induction rows with
  | nil => simp [product, Covers, w.property]
  | cons row rows ih => simpa [product, combine_covers] using and_congr Iff.rfl ih

theorem combine_length (p q : List (Rooted root)) :
    (combine p q).length = p.length * q.length := by
  simp [combine, List.length_flatMap]

theorem product_length (rows : List (List (Rooted root))) :
    (product rows).length = (rows.map List.length).prod := by
  induction rows with
  | nil => simp [product]
  | cons row rows ih => simp [product, combine_length, ih]

variable {B : Finset Atom ⥤ Type u}

def residual {s t : Seed B root} (m : Match s t) : Rooted root :=
  ⟨root ∪ (m.birth \ s.birth), Finset.subset_union_left⟩

theorem residual_subset_iff {s t : Seed B root} (m : Match s t) (w : Rooted root) :
    (residual m).val ⊆ w.val ↔ m.birth ⊆ s.birth ∪ w.val := by
  constructor
  · intro h a ha
    by_cases hs : a ∈ s.birth
    · exact Finset.mem_union_left _ hs
    · exact Finset.mem_union_right _
        (h (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, hs⟩)))
  · intro h a ha
    rcases Finset.mem_union.mp ha with hr | hm
    · exact w.property hr
    · obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hm
      exact (Finset.mem_union.mp (h hm)).resolve_left hn

def options (loci : LocusProvider B root) (s : Seed B root)
    (q : List (Seed B root)) : List (Rooted root) :=
  q.flatMap fun t => (loci s t).basis.map residual

theorem options_covers (loci : LocusProvider B root) (s : Seed B root)
    (q : List (Seed B root)) (w : Rooted root) :
    Covers (options loci s q) w.val ↔
      ∃ t ∈ q, t.Reaches (s.birth ∪ w.val)
        (move B Finset.subset_union_left s.value) := by
  constructor
  · rintro ⟨birth, member, included⟩
    obtain ⟨t, ht, found⟩ := List.mem_flatMap.mp member
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp found
    have below := (residual_subset_iff m w).mp included
    have target := m.right.trans below
    have same := (loci s t).cover (s.birth ∪ w.val) Finset.subset_union_left target
    exact ⟨t, ht, target, ((same.mpr ⟨m, hm, below⟩)).symm⟩
  · rintro ⟨t, ht, target, same⟩
    obtain ⟨m, hm, below⟩ :=
      ((loci s t).cover (s.birth ∪ w.val) Finset.subset_union_left target).mp same.symm
    exact ⟨residual m, List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨m, hm, rfl⟩⟩,
      (residual_subset_iff m w).mpr below⟩

def Holds (p q : List (Seed B root)) (w : Rooted root) : Prop :=
  ∀ z (later : w.val ⊆ z),
    (denote p).app (homOfLE (w.property.trans later)) ⊆
      (denote q).app (homOfLE (w.property.trans later))

theorem holds_iff_birth (p q : List (Seed B root)) (w : Rooted root) :
    Holds p q w ↔ ∀ s ∈ p, ∃ t ∈ q,
      t.Reaches (s.birth ∪ w.val) (move B Finset.subset_union_left s.value) := by
  constructor
  · intro included s hs
    apply (mem_denote q _ _).mp
    apply included (s.birth ∪ w.val) Finset.subset_union_right
    exact (mem_denote p _ _).mpr ⟨s, hs, Finset.subset_union_left, rfl⟩
  · intro covered z later b member
    obtain ⟨s, hs, fromBirth, rfl⟩ := (mem_denote p _ _).mp member
    obtain ⟨t, ht, reaches⟩ := covered s hs
    have transported := reaches.transport (Finset.union_subset fromBirth later)
    rw [move_move] at transported
    exact (mem_denote q _ _).mpr ⟨t, ht, transported⟩

def basis (loci : LocusProvider B root) (p q : List (Seed B root)) :
    List (Rooted root) :=
  product (p.map fun s => options loci s q)

theorem basis_realizes (loci : LocusProvider B root) (p q : List (Seed B root))
    (w : Rooted root) : Covers (basis loci p q) w.val ↔ Holds p q w := by
  rw [basis, product_covers, holds_iff_birth]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  simp_rw [options_covers]

theorem options_length (loci : LocusProvider B root) (s : Seed B root)
    (q : List (Seed B root)) :
    (options loci s q).length = (q.map fun t => (loci s t).basis.length).sum := by
  simp [options, List.length_flatMap]

theorem basis_length (loci : LocusProvider B root) (p q : List (Seed B root)) :
    (basis loci p q).length =
      (p.map fun s => (q.map fun t => (loci s t).basis.length).sum).prod := by
  simp [basis, product_length, options_length, List.map_map, Function.comp_def]

theorem basis_respects_denotation (loci : LocusProvider B root)
    {p p' q q' : List (Seed B root)} (hp : denote p = denote p')
    (hq : denote q = denote q') (w : Rooted root) :
    Covers (basis loci p q) w.val ↔ Covers (basis loci p' q') w.val := by
  simp only [basis_realizes, Holds, hp, hq]

theorem basis_choice_independent (left right : LocusProvider B root)
    (p q : List (Seed B root)) (w : Rooted root) :
    Covers (basis left p q) w.val ↔ Covers (basis right p q) w.val := by
  rw [basis_realizes, basis_realizes]

theorem holds_atRoot (p q : List (Seed B root)) (target : Rooted root)
    (w : Rooted target.val) :
    Holds (atRoot p target.val) (atRoot q target.val) w ↔
      Holds p q ⟨w.val, target.property.trans w.property⟩ := by
  simp only [Holds, atRoot_realizes p target.property, atRoot_realizes q target.property]
  rfl

theorem basis_atRoot (loci : LocusProvider B root) (target : Rooted root)
    (targetLoci : LocusProvider B target.val) (p q : List (Seed B root))
    (w : Rooted target.val) :
    Covers (basis targetLoci (atRoot p target.val) (atRoot q target.val)) w.val ↔
      Covers (basis loci p q) w.val := by
  rw [basis_realizes, holds_atRoot]
  exact (basis_realizes loci p q ⟨w.val, target.property.trans w.property⟩).symm

theorem basis_empty_source (loci : LocusProvider B root) (q : List (Seed B root)) :
    basis loci [] q = [⟨root, Finset.Subset.refl root⟩] := rfl

theorem basis_empty_target (loci : LocusProvider B root) (s : Seed B root)
    (p : List (Seed B root)) : basis loci (s :: p) [] = [] := rfl

def equalityBasis (loci : LocusProvider B root) (p q : List (Seed B root)) :
    List (Rooted root) :=
  combine (basis loci p q) (basis loci q p)

theorem equalityBasis_realizes (loci : LocusProvider B root)
    (p q : List (Seed B root)) (w : Rooted root) :
    Covers (equalityBasis loci p q) w.val ↔
      (denote p).restrict (homOfLE w.property) =
        (denote q).restrict (homOfLE w.property) := by
  rw [equalityBasis, combine_covers, basis_realizes, basis_realizes]
  constructor
  · rintro ⟨pq, qp⟩
    apply Behavior.ext
    intro z f
    exact Finset.Subset.antisymm (pq z (leOfHom f)) (qp z (leOfHom f))
  · intro same
    constructor <;> intro z later
    · exact le_of_eq (congrArg (fun R => R.app (homOfLE later)) same)
    · exact le_of_eq (congrArg (fun R => R.app (homOfLE later)) same.symm)

theorem equalityBasis_length (loci : LocusProvider B root) (p q : List (Seed B root)) :
    (equalityBasis loci p q).length =
      (basis loci p q).length * (basis loci q p).length :=
  combine_length _ _

end MinervaOrder.FutureEvidence.Seeds.Containment

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.combine_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.combine_covers

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.product_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.product_covers

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.combine_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.combine_length

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.product_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.product_length

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.residual_subset_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.residual_subset_iff

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.options_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.options_covers

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.holds_iff_birth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.holds_iff_birth

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.basis_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.basis_realizes

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.options_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.options_length

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.basis_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.basis_length

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.basis_respects_denotation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.basis_respects_denotation

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.basis_choice_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.basis_choice_independent

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.holds_atRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.holds_atRoot

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.basis_atRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.basis_atRoot

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.basis_empty_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.basis_empty_source

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.basis_empty_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.basis_empty_target

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.equalityBasis_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.equalityBasis_realizes

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Containment.equalityBasis_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Containment.equalityBasis_length

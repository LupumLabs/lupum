import MinervaOrder.FutureEvidenceLoci

/-!
# A concrete display with value-dependent merging

Each value has a persistent natural-number label and one bit. The bit becomes
false when its label enters the world. Fibres are infinite, and no common
finite world profile accounts for all labels. This is a semantic target for
an extracted equality-locus primitive, not a finite encoding of every value.
-/

namespace MinervaOrder.FutureEvidence.LabelMerge

open CategoryTheory Seeds

abbrev World := Finset Nat
abbrev Raw := Nat × Bool

def normalize (w : World) (x : Raw) : Raw :=
  (x.1, if x.1 ∈ w then false else x.2)

@[simp]
theorem normalize_empty (x : Raw) : normalize ∅ x = x := by
  simp [normalize]

@[simp]
theorem normalize_idempotent (w : World) (x : Raw) :
    normalize w (normalize w x) = normalize w x := by
  simp [normalize]

theorem normalize_mono {v w : World} (h : v ⊆ w) (x : Raw) :
    normalize w (normalize v x) = normalize w x := by
  by_cases hw : x.1 ∈ w
  · simp [normalize, hw]
  · have hv : x.1 ∉ v := fun hm => hw (h hm)
    simp [normalize, hw, hv]

abbrev Value (w : World) := {x : Raw // normalize w x = x}

def transport {v w : World} (_h : v ⊆ w) (x : Value v) : Value w :=
  ⟨normalize w x.val, normalize_idempotent w x.val⟩

def display : World ⥤ Type where
  obj := Value
  map f := ↾fun x => transport (leOfHom f) x
  map_id _ := by
    ext x : 3
    apply Subtype.ext
    exact x.property
  map_comp f g := by
    ext x : 3
    apply Subtype.ext
    exact (normalize_mono (leOfHom g) x.val).symm

/-- Code entries at the empty root may contain either bit. -/
def rootValue (x : Raw) : display.obj ∅ := ⟨x, normalize_empty x⟩

/-- A raw returned entry is interpreted at its actual emitted birth. -/
def seed (birth : World) (x : Raw) : Seed display ∅ :=
  ⟨birth, Finset.empty_subset _, ⟨normalize birth x, normalize_idempotent birth x⟩⟩

@[simp]
theorem seed_reaches (birth w : World) (x : Raw) (b : display.obj w) :
    (seed birth x).Reaches w b ↔ birth ⊆ w ∧ normalize w x = b.val := by
  constructor
  · rintro ⟨h, same⟩
    change birth ⊆ w at h
    refine ⟨h, ?_⟩
    have raw := congrArg Subtype.val same
    change normalize w (normalize birth x) = b.val at raw
    rwa [normalize_mono h] at raw
  · rintro ⟨h, same⟩
    refine ⟨h, Subtype.ext ?_⟩
    change normalize w (normalize birth x) = b.val
    rw [normalize_mono h, same]

/-- Different persistent labels never enter a common result fibre value. -/
theorem different_labels (x y : Raw) (different : x.1 ≠ y.1) (w : World) :
    normalize w x ≠ normalize w y := by
  intro same
  have labels := congrArg (fun z : Raw => z.1) same
  exact different labels

/-- A differing bit on a common label has exactly one minimal equality birth. -/
theorem equality_locus (label : Nat) (left right : Bool) (w : World) :
    normalize w (label, left) = normalize w (label, right) ↔
      left = right ∨ label ∈ w := by
  by_cases member : label ∈ w
  · simp [normalize, member]
  · simp [normalize, member]

/-- Even an arbitrary proposed finite profile misses some value's merge. -/
theorem off_profile_merge (profile : World) :
    ∃ label, label ∉ profile ∧
      ¬Function.Injective
        (display.map (homOfLE (Finset.subset_insert label profile))) := by
  let label := profile.sup id + 1
  have outside : label ∉ profile := by
    intro member
    have bound : label ≤ profile.sup id := Finset.le_sup (f := id) member
    dsimp [label] at bound
    omega
  refine ⟨label, outside, ?_⟩
  intro injective
  let left : display.obj profile := ⟨(label, true), by simp [normalize, outside]⟩
  let right : display.obj profile := ⟨(label, false), by simp [normalize]⟩
  have same : left = right := injective (Subtype.ext (by
    change normalize (insert label profile) (label, true) =
      normalize (insert label profile) (label, false)
    simp [normalize]))
  have impossible : true = false := congrArg (fun x : Value profile => x.val.2) same
  cases impossible

/-- A later sound equality is insufficient when it omits the minimal merge birth. -/
theorem overly_late_seed_rejected (label extra : Nat) (different : extra ≠ label) :
    denote [seed {label, extra} (label, false)] ≠
      nativeMeet (denote [seed ∅ (label, true)]) (denote [seed ∅ (label, false)]) := by
  classical
  let b : display.obj {label} := ⟨(label, false), by simp [normalize]⟩
  let f : (∅ : World) ⟶ {label} := homOfLE (Finset.empty_subset _)
  have member : b ∈ (nativeMeet (denote [seed ∅ (label, true)])
      (denote [seed ∅ (label, false)])).app f := by
    simp [nativeMeet, mem_denote, seed_reaches, b, normalize]
  have absent : b ∉ (denote [seed {label, extra} (label, false)]).app f := by
    have noSubset : ¬({label, extra} : World) ⊆ {label} := by
      intro subset
      exact different (Finset.mem_singleton.mp (subset (by simp)))
    simp only [mem_denote, List.mem_singleton, exists_eq_left, seed_reaches,
      noSubset, false_and, not_false_eq_true]
  intro same
  rw [same] at absent
  exact absent member

end MinervaOrder.FutureEvidence.LabelMerge

/-- info: 'MinervaOrder.FutureEvidence.LabelMerge.normalize_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LabelMerge.normalize_empty

/-- info: 'MinervaOrder.FutureEvidence.LabelMerge.normalize_idempotent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LabelMerge.normalize_idempotent

/-- info: 'MinervaOrder.FutureEvidence.LabelMerge.normalize_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LabelMerge.normalize_mono

/-- info: 'MinervaOrder.FutureEvidence.LabelMerge.seed_reaches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LabelMerge.seed_reaches

/-- info: 'MinervaOrder.FutureEvidence.LabelMerge.different_labels' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LabelMerge.different_labels

/-- info: 'MinervaOrder.FutureEvidence.LabelMerge.equality_locus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LabelMerge.equality_locus

/-- info: 'MinervaOrder.FutureEvidence.LabelMerge.off_profile_merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LabelMerge.off_profile_merge

/-- info: 'MinervaOrder.FutureEvidence.LabelMerge.overly_late_seed_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LabelMerge.overly_late_seed_rejected

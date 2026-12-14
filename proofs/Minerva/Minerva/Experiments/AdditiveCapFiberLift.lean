import Minerva.Experiments.AdditiveCapComposition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Additive caps on rectangular fibers

Each full level records a coarse level and a suffix. Choosing one suffix per
coarse level on each axis gives an additive cap on the coarse grid. A section
through a matching of child positions preserves any specified child witnesses.
There is also a section that maximizes each axis profile within each block.
It detects exactly the blocks containing a rejection, even for a cap with
nonmonotone profiles and child positions sharing a leading coordinate.
-/

namespace Minerva.Experiments.AdditiveCapFiberLift

open AdditiveCapCertificates AdditiveCapComposition

variable {nx ny nz kx ky kz : Nat}

/-- Combine the leading digit and suffix on each of the three axes. -/
def blockCell (p : Cell nx ny nz) (s : Cell kx ky kz) :
    Cell (nx * kx) (ny * ky) (nz * kz) :=
  (finProdFinEquiv (p.1, s.1), finProdFinEquiv (p.2.1, s.2.1),
    finProdFinEquiv (p.2.2, s.2.2))

/-- Restrict a fine cap to the Cartesian section determined by three suffix choices. -/
def sectionCap (cap : Cap (nx * kx) (ny * ky) (nz * kz))
    (sx : Fin nx → Fin kx) (sy : Fin ny → Fin ky) (sz : Fin nz → Fin kz) : Cap nx ny nz where
  x i := cap.x (finProdFinEquiv (i, sx i))
  y j := cap.y (finProdFinEquiv (j, sy j))
  z k := cap.z (finProdFinEquiv (k, sz k))
  threshold := cap.threshold

theorem sectionCap_load (cap : Cap (nx * kx) (ny * ky) (nz * kz))
    (sx : Fin nx → Fin kx) (sy : Fin ny → Fin ky) (sz : Fin nz → Fin kz) (p : Cell nx ny nz) :
    (sectionCap cap sx sy sz).load p = cap.load (blockCell p (sx p.1, sy p.2.1, sz p.2.2)) :=
  rfl

section NonemptyFibers

variable [NeZero kx] [NeZero ky] [NeZero kz]

/-- If child positions have distinct coarse levels on each axis, a single
Cartesian section passes through every independently specified child suffix. -/
theorem exists_section_through {ι : Type*} (child : ι → Cell nx ny nz)
    (witness : ι → Cell kx ky kz) (hx : Function.Injective (fun i => (child i).1))
    (hy : Function.Injective (fun i => (child i).2.1))
    (hz : Function.Injective (fun i => (child i).2.2)) :
    ∃ (sx : Fin nx → Fin kx) (sy : Fin ny → Fin ky) (sz : Fin nz → Fin kz),
      ∀ i, (sx (child i).1, sy (child i).2.1, sz (child i).2.2) = witness i := by
  refine ⟨Function.extend (fun i => (child i).1) (fun i => (witness i).1) (fun _ => 0),
    Function.extend (fun i => (child i).2.1) (fun i => (witness i).2.1) (fun _ => 0),
    Function.extend (fun i => (child i).2.2) (fun i => (witness i).2.2) (fun _ => 0), ?_⟩
  intro i
  simp only [hx.extend_apply, hy.extend_apply, hz.extend_apply]

private theorem exists_max_suffix {n k : Nat} [NeZero k] (profile : Fin (n * k) → Int)
    (i : Fin n) : ∃ s : Fin k, ∀ t : Fin k,
      profile (finProdFinEquiv (i, t)) ≤ profile (finProdFinEquiv (i, s)) := by
  obtain ⟨s, _, h⟩ := Finset.exists_max_image Finset.univ
    (fun t : Fin k => profile (finProdFinEquiv (i, t))) Finset.univ_nonempty
  exact ⟨s, fun t => h t (Finset.mem_univ t)⟩

private noncomputable def maxSuffix {n k : Nat} [NeZero k] (profile : Fin (n * k) → Int)
    (i : Fin n) : Fin k :=
  Classical.choose (exists_max_suffix profile i)

/-- The coarse cap whose profile on each coarse level is the maximum over its suffixes. -/
noncomputable def maxSectionCap (cap : Cap (nx * kx) (ny * ky) (nz * kz)) : Cap nx ny nz :=
  sectionCap cap (maxSuffix cap.x) (maxSuffix cap.y) (maxSuffix cap.z)

private theorem load_le_maxSectionCap (cap : Cap (nx * kx) (ny * ky) (nz * kz))
    (p : Cell nx ny nz) (s : Cell kx ky kz) :
    cap.load (blockCell p s) ≤ (maxSectionCap cap).load p :=
  add_le_add (add_le_add ((exists_max_suffix cap.x p.1).choose_spec s.1)
    ((exists_max_suffix cap.y p.2.1).choose_spec s.2.1))
    ((exists_max_suffix cap.z p.2.2).choose_spec s.2.2)

/-- The coarse cap accepts exactly those blocks whose whole fiber is accepted. -/
theorem maxSectionCap_accepts_iff (cap : Cap (nx * kx) (ny * ky) (nz * kz))
    (p : Cell nx ny nz) :
    (maxSectionCap cap).Accepts p ↔ ∀ s, cap.Accepts (blockCell p s) :=
  ⟨fun h s => (load_le_maxSectionCap cap p s).trans h,
   fun h => h (maxSuffix cap.x p.1, maxSuffix cap.y p.2.1, maxSuffix cap.z p.2.2)⟩

/-- A coarse rejection is equivalent to a rejection at some actual suffix. -/
theorem maxSectionCap_rejects_iff (cap : Cap (nx * kx) (ny * ky) (nz * kz))
    (p : Cell nx ny nz) :
    (maxSectionCap cap).Rejects p ↔ ∃ s, cap.Rejects (blockCell p s) :=
  ⟨fun h => ⟨(maxSuffix cap.x p.1, maxSuffix cap.y p.2.1, maxSuffix cap.z p.2.2), h⟩,
   fun ⟨s, h⟩ => h.trans_le (load_le_maxSectionCap cap p s)⟩

end NonemptyFibers

variable {ι : Type*} [Fintype ι]

/-- The child indices where the cap rejects at least one full cell. -/
def activeChildren (cap : Cap (nx * kx) (ny * ky) (nz * kz)) (child : ι → Cell nx ny nz) :
    Finset ι :=
  Finset.univ.filter fun i => ∃ s ∈ (Finset.univ : Finset (Cell kx ky kz)),
    cap.threshold < cap.load (blockCell (child i) s)

/-- A bound on the coarse rejected seed count holds for the active fine children.
The fine cap only needs to accept every suffix over each coarse admission. -/
theorem activeChildren_card_le [NeZero kx] [NeZero ky] [NeZero kz]
    (table : Table nx ny nz) (child : ι → Cell nx ny nz) {r : Nat}
    (capacity : ∀ coarse : Cap nx ny nz, (∀ p, table p = true → coarse.Accepts p) →
      (Finset.univ.filter fun i => coarse.threshold < coarse.load (child i)).card ≤ r)
    (cap : Cap (nx * kx) (ny * ky) (nz * kz))
    (acceptsFibers : ∀ p, table p = true → ∀ s, cap.Accepts (blockCell p s)) :
    (activeChildren cap child).card ≤ r := by
  have equal : activeChildren cap child =
      Finset.univ.filter (fun i =>
        (maxSectionCap cap).threshold < (maxSectionCap cap).load (child i)) := by
    ext i
    simp only [activeChildren, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (maxSectionCap_rejects_iff cap (child i)).symm
  rw [equal]
  exact capacity (maxSectionCap cap) fun p hp =>
    (maxSectionCap_accepts_iff cap p).mpr (acceptsFibers p hp)

/-- The full cells above one coarse position, with all suffixes allowed. -/
def blockRegion (p : Cell nx ny nz) : Finset (Cell (nx * kx) (ny * ky) (nz * kz)) :=
  Finset.univ.image (fun s : Cell kx ky kz => blockCell p s)

private theorem mem_activeColors_blockRegion (caps : List (Cap (nx * kx) (ny * ky) (nz * kz)))
    (p : Cell nx ny nz) (i : Fin caps.length) :
    i ∈ activeColors caps (blockRegion p) ↔ ∃ s, caps[i].Rejects (blockCell p s) := by
  simp only [activeColors, blockRegion, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, Cap.Rejects]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, h⟩
    exact ⟨s, h⟩
  · rintro ⟨s, h⟩
    exact ⟨_, ⟨s, rfl⟩, h⟩

/-- Restrict the three fine profiles to the coordinate blocks of one child. -/
def restrictCap (cap : Cap (nx * kx) (ny * ky) (nz * kz)) (p : Cell nx ny nz) : Cap kx ky kz where
  x s := cap.x (finProdFinEquiv (p.1, s))
  y s := cap.y (finProdFinEquiv (p.2.1, s))
  z s := cap.z (finProdFinEquiv (p.2.2, s))
  threshold := cap.threshold

private theorem monotone_blockLevel {n k : Nat} (i : Fin n) :
    Monotone (fun s : Fin k => finProdFinEquiv (i, s)) :=
  fun _ _ h => Nat.add_le_add_right h _

/-- The caps active in one child, restricted to that child's suffix table. -/
noncomputable def activeRestrictions (caps : List (Cap (nx * kx) (ny * ky) (nz * kz)))
    (p : Cell nx ny nz) : List (Cap kx ky kz) :=
  (activeColors caps (blockRegion p)).toList.map fun i => restrictCap caps[i] p

/-- Restricting just the active members of a parent cover gives an exact child cover. -/
theorem activeRestrictions_realize {fine : Table (nx * kx) (ny * ky) (nz * kz)}
    {caps : List (Cap (nx * kx) (ny * ky) (nz * kz))} (cover : Realizes fine caps)
    (p : Cell nx ny nz) :
    Realizes (fun s => fine (blockCell p s)) (activeRestrictions caps p) := by
  constructor
  · intro cap member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    have profiles := cover.1 (caps.get i) (List.get_mem caps i)
    exact ⟨profiles.1.comp (monotone_blockLevel p.1),
      profiles.2.1.comp (monotone_blockLevel p.2.1), profiles.2.2.comp (monotone_blockLevel p.2.2)⟩
  · intro s
    constructor
    · intro admitted cap member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      exact (cover.2 _).mp admitted (caps.get i) (List.get_mem caps i)
    · intro accepted
      change fine (blockCell p s) = true
      cases label : fine (blockCell p s) with
      | true => rfl
      | false =>
        let q : Refusal fine := ⟨blockCell p s, label⟩
        let i := cover.refusalIndex q
        have rejected : caps[i].Rejects (blockCell p s) := cover.refusalIndex_rejects q
        have active := (mem_activeColors_blockRegion caps p i).mpr ⟨s, rejected⟩
        have member : restrictCap caps[i] p ∈ activeRestrictions caps p :=
          List.mem_map.mpr ⟨i, Finset.mem_toList.mpr active, rfl⟩
        exact False.elim ((not_lt_of_ge (accepted _ member)) rejected)

private theorem card_eq_sum_mem {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    S.card = ∑ i : α, if i ∈ S then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

/-- Count the same active incidences first by child and then by parent cap. -/
theorem sum_activeColors_eq_sum_activeChildren (caps : List (Cap (nx * kx) (ny * ky) (nz * kz)))
    (child : ι → Cell nx ny nz) :
    (∑ j, (activeColors caps (blockRegion (child j))).card) =
      ∑ i : Fin caps.length, (activeChildren caps[i] child).card := by
  classical
  calc
    (∑ j, (activeColors caps (blockRegion (child j))).card) =
        ∑ j, ∑ i : Fin caps.length, if i ∈ activeColors caps (blockRegion (child j)) then 1 else 0 :=
      Finset.sum_congr rfl fun j _ => card_eq_sum_mem _
    _ = ∑ i : Fin caps.length, ∑ j, if i ∈ activeColors caps (blockRegion (child j)) then 1 else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [card_eq_sum_mem]
      apply Finset.sum_congr rfl
      intro j _
      simp [activeChildren, mem_activeColors_blockRegion, Cap.Rejects]

/-- For any parent cover, each installed child's demand fits in the cover, and
the sum of all child demands is at most the coarse capacity times the cover size. -/
theorem cover_lower_bound [NeZero kx] [NeZero ky] [NeZero kz]
    (table : Table nx ny nz) (child : ι → Cell nx ny nz) {r : Nat}
    (capacity : ∀ coarse : Cap nx ny nz, (∀ p, table p = true → coarse.Accepts p) →
      (Finset.univ.filter fun j => coarse.threshold < coarse.load (child j)).card ≤ r)
    {fine : Table (nx * kx) (ny * ky) (nz * kz)}
    (admittedFibers : ∀ p, table p = true → ∀ s, fine (blockCell p s) = true)
    {caps : List (Cap (nx * kx) (ny * ky) (nz * kz))} (cover : Realizes fine caps)
    (demand : ι → Nat)
    (childLower : ∀ j (restricted : List (Cap kx ky kz)),
      Realizes (fun s => fine (blockCell (child j) s)) restricted → demand j ≤ restricted.length) :
    (∀ j, demand j ≤ caps.length) ∧ (∑ j, demand j) ≤ r * caps.length := by
  have lower (j : ι) : demand j ≤ (activeColors caps (blockRegion (child j))).card := by
    simpa [activeRestrictions] using
      childLower j (activeRestrictions caps (child j)) (activeRestrictions_realize cover (child j))
  refine ⟨fun j => (lower j).trans (card_finset_fin_le _), ?_⟩
  calc
    (∑ j, demand j) ≤ ∑ j, (activeColors caps (blockRegion (child j))).card :=
      Finset.sum_le_sum fun j _ => lower j
    _ = ∑ i : Fin caps.length, (activeChildren caps[i] child).card :=
      sum_activeColors_eq_sum_activeChildren caps child
    _ ≤ ∑ _ : Fin caps.length, r := by
      apply Finset.sum_le_sum
      intro i _
      apply activeChildren_card_le table child capacity
      intro p admitted s
      exact (cover.2 _).mp (admittedFibers p admitted s) _ (List.get_mem caps i)
    _ = r * caps.length := by simp [Nat.mul_comm]

/--
info: 'Minerva.Experiments.AdditiveCapFiberLift.blockCell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms blockCell

/--
info: 'Minerva.Experiments.AdditiveCapFiberLift.sectionCap_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sectionCap_load

/--
info: 'Minerva.Experiments.AdditiveCapFiberLift.exists_section_through' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_section_through

/--
info: 'Minerva.Experiments.AdditiveCapFiberLift.maxSectionCap_accepts_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms maxSectionCap_accepts_iff

/--
info: 'Minerva.Experiments.AdditiveCapFiberLift.maxSectionCap_rejects_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms maxSectionCap_rejects_iff

/--
info: 'Minerva.Experiments.AdditiveCapFiberLift.activeChildren_card_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms activeChildren_card_le

/--
info: 'Minerva.Experiments.AdditiveCapFiberLift.activeRestrictions_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms activeRestrictions_realize

/--
info: 'Minerva.Experiments.AdditiveCapFiberLift.sum_activeColors_eq_sum_activeChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_activeColors_eq_sum_activeChildren

/--
info: 'Minerva.Experiments.AdditiveCapFiberLift.cover_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cover_lower_bound

end Minerva.Experiments.AdditiveCapFiberLift

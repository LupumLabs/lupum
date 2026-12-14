import Minerva.Experiments.CutLogic.EndpointBlocks
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum

/-! Visible feasibility slices for antimatroids with arbitrary finite hidden events. -/

namespace Minerva.Experiments.CutLogic.HiddenReadiness

open MinervaOrder.FloorFamily

variable {σ η : Type*} [DecidableEq σ] [DecidableEq η] [Fintype σ] [Fintype η]

/-- A row for each hidden mask, containing exactly its feasible visible masks. -/
abbrev Table (σ η : Type*) := Finset η → Finset (Finset σ)

def family (U : Table σ η) : Family (σ ⊕ η) :=
  Finset.univ.filter fun t => t.toLeft ∈ U t.toRight

def slices (F : Family (σ ⊕ η)) : Table σ η :=
  fun T => Finset.univ.filter fun I => I.disjSum T ∈ F

omit [DecidableEq η] in
@[simp] theorem mem_family (U : Table σ η) (t : Finset (σ ⊕ η)) :
    t ∈ family U ↔ t.toLeft ∈ U t.toRight := by simp [family]

omit [Fintype η] in
@[simp] theorem mem_slices (F : Family (σ ⊕ η)) (I : Finset σ) (T : Finset η) :
    I ∈ slices F T ↔ I.disjSum T ∈ F := by simp [slices]

theorem family_slices (F : Family (σ ⊕ η)) : family (slices F) = F := by
  ext t; simp [Finset.toLeft_disjSum_toRight]

theorem slices_family (U : Table σ η) : slices (family U) = U := by
  funext T; ext I; simp

def Upper (U : Table σ η) : Prop :=
  ∀ T, IsUpperSet (↑(U T) : Set (Finset σ))

def AllVisible (U : Table σ η) : Prop := ∀ I, I ∈ U ∅

def Join (U : Table σ η) : Prop := ∀ T R, U T ∩ U R ⊆ U (T ∪ R)

def Drop (U : Table σ η) : Prop :=
  ∀ T, T ≠ ∅ → ∀ I ∈ U T, ∃ h ∈ T, I ∈ U (T.erase h)

omit [Fintype σ] [Fintype η] in
private theorem erase_left (I : Finset σ) (T : Finset η) (e : σ) :
    (I.disjSum T).erase (.inl e) = (I.erase e).disjSum T := by
  ext x; cases x <;> simp

omit [Fintype σ] [Fintype η] in
private theorem erase_right (I : Finset σ) (T : Finset η) (h : η) :
    (I.disjSum T).erase (.inr h) = I.disjSum (T.erase h) := by
  ext x; cases x <;> simp

theorem unionClosed_iff (U : Table σ η) (upper : Upper U) :
    UnionClosed (family U) ↔ Join U := by
  constructor
  · intro closed T R I both
    obtain ⟨t,r⟩ := Finset.mem_inter.mp both
    have u := closed (I.disjSum T) (by simpa using t) (I.disjSum R) (by simpa using r)
    simpa [Finset.toLeft_union, Finset.toRight_union] using u
  · intro join x hx y hy
    rw [mem_family, Finset.toLeft_union, Finset.toRight_union]
    apply join
    exact Finset.mem_inter.mpr ⟨upper _ Finset.subset_union_left ((mem_family _ _).1 hx),
      upper _ Finset.subset_union_right ((mem_family _ _).1 hy)⟩

theorem accessible_iff (U : Table σ η) (upper : Upper U) (visible : AllVisible U) :
    Accessible (family U) ↔ Drop U := by
  constructor
  · intro acc T positive I hI
    obtain ⟨J, sub, hJ, least⟩ := Finite.exists_le_minimal (p := fun J => J ∈ U T) hI
    have nz : J.disjSum T ≠ ∅ := fun eq => positive (Finset.disjSum_eq_empty.mp eq).2
    obtain ⟨e, member, smaller⟩ := acc (J.disjSum T) (by simpa using hJ) nz
    cases e with
    | inl v =>
      have erased : J.erase v ∈ U T := by simpa [erase_left] using smaller
      have memberJ : v ∈ J := by simpa using member
      exact False.elim (Finset.notMem_erase v J ((least erased (Finset.erase_subset v J)) memberJ))
    | inr h =>
      exact ⟨h, by simpa using member, upper _ sub (by simpa [erase_right] using smaller)⟩
  · intro drop x feasible nz
    rw [← Finset.toLeft_disjSum_toRight (u := x)] at nz ⊢
    have active := (mem_family U x).mp feasible
    by_cases empty : x.toRight = ∅
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (fun eq => nz (Finset.disjSum_eq_empty.mpr ⟨eq, empty⟩))
      exact ⟨.inl v, by simpa using hv, by rw [erase_left, mem_family, Finset.toLeft_disjSum, Finset.toRight_disjSum, empty]; exact visible _⟩
    · obtain ⟨h, hh, predecessor⟩ := drop _ empty _ active
      exact ⟨.inr h, by simpa using hh, by simpa [erase_right] using predecessor⟩

theorem antimatroid_iff (U : Table σ η) (upper : Upper U) (visible : AllVisible U) :
    Antimatroid (family U) ↔ Drop U ∧ Join U :=
  and_congr (accessible_iff U upper visible) (unionClosed_iff U upper)

omit [Fintype η] in
/-- If all visible masks are feasible without a hidden event, union closure
already forces every hidden row to be upper in its visible argument. -/
theorem upper_of_unionClosed (F : Family (σ ⊕ η)) (closed : UnionClosed F)
    (visible : AllVisible (slices F)) : Upper (slices F) := by
  intro T I J sub member
  have base := (mem_slices F J ∅).mp (visible J)
  have first := (mem_slices F I T).mp member
  have joint := closed _ first _ base
  apply (mem_slices F J T).mpr
  have eq : I.disjSum T ∪ J.disjSum ∅ = J.disjSum T := by
    apply Finset.eq_disjSum_iff.mpr
    simp only [Finset.toLeft_union, Finset.toRight_union, Finset.toLeft_disjSum, Finset.toRight_disjSum, Finset.union_empty, Finset.union_eq_right.mpr sub, and_self]
  exact eq ▸ joint


/-- A complete test on an arbitrary table with the full visible row. -/
theorem exact_table_iff (U : Table σ η) (visible : AllVisible U) :
    Antimatroid (family U) ↔ Upper U ∧ Drop U ∧ Join U := by
  constructor
  · intro anti
    have base : AllVisible (slices (family U)) := by rwa [slices_family]
    have upper := upper_of_unionClosed _ anti.2 base
    rw [slices_family] at upper
    exact ⟨upper, (antimatroid_iff U upper visible).mp anti⟩
  · rintro ⟨upper, drop, join⟩
    exact (antimatroid_iff U upper visible).mpr ⟨drop, join⟩

/-- With two hidden events the two row inclusions are sufficient and necessary.
The empty hidden row contains all visible masks. -/
theorem two_hidden_iff (U : Table σ Bool) (upper : Upper U) (visible : AllVisible U) :
    Antimatroid (family U) ↔
    U {false} ∩ U {true} ⊆ U {false, true} ∧ U {false, true} ⊆ U {false} ∪ U {true} := by
  rw [antimatroid_iff U upper visible]
  have eraseTrue : ({false,true} : Finset Bool).erase true = {false} := by decide
  constructor
  · rintro ⟨drop, join⟩
    refine ⟨by simpa using join {false} {true}, ?_⟩
    intro I hi
    obtain ⟨h, -, pred⟩ := drop {false,true} (by decide) I hi
    cases h with
    | false => exact Finset.mem_union_right _ (by simpa using pred)
    | true => exact Finset.mem_union_left _ (eraseTrue ▸ pred)
  · rintro ⟨pair, back⟩
    constructor
    · intro T nz I hi
      have masks : ∀ T : Finset Bool, T ≠ ∅ →
          T = {false} ∨ T = {true} ∨ T = {false,true} := by decide
      rcases masks T nz with rfl | rfl | rfl
      · exact ⟨false, by decide, by simpa using visible I⟩
      · exact ⟨true, by decide, by simpa using visible I⟩
      · rcases Finset.mem_union.mp (back hi) with left | right
        · exact ⟨true, by decide, eraseTrue ▸ left⟩
        · exact ⟨false, by decide, by simpa using right⟩
    · intro T R
      by_cases tr : T ⊆ R
      · rw [Finset.union_eq_right.mpr tr]; exact Finset.inter_subset_right
      by_cases rt : R ⊆ T
      · rw [Finset.union_eq_left.mpr rt]; exact Finset.inter_subset_left
      have incomparable : ∀ T R : Finset Bool, ¬ T ⊆ R → ¬ R ⊆ T →
          (T = {false} ∧ R = {true}) ∨ (T = {true} ∧ R = {false}) := by decide
      rcases incomparable T R tr rt with ⟨rfl, rfl⟩ | ⟨rfl,rfl⟩
      · simpa using pair
      · rw [Finset.inter_comm, Finset.union_comm]; simpa using pair

omit [DecidableEq η] in
theorem rooted_iff (U : Table σ η) : Rooted (family U) ↔ ∅ ∈ U ∅ := by
  change (∅ : Finset (σ ⊕ η)) ∈ family U ↔ _
  rw [mem_family]; rfl

theorem hidden_disabled_iff (U : Table σ η) (h : η) :
    Sum.inr h ∉ enabled (family U) ∅ ↔ ∅ ∉ U {h} := by
  have l : ({Sum.inr h} : Finset (σ ⊕ η)).toLeft = ∅ := by ext; simp
  have r : ({Sum.inr h} : Finset (σ ⊕ η)).toRight = {h} := by ext; simp
  simp [mem_enabled, l, r]

omit [DecidableEq η] in
theorem full_mem_iff (U : Table σ η) :
    (Finset.univ : Finset (σ ⊕ η)) ∈ family U ↔ Finset.univ ∈ U Finset.univ := by
  rw [mem_family]
  have l : (Finset.univ : Finset (σ ⊕ η)).toLeft = Finset.univ := by ext; simp
  have r : (Finset.univ : Finset (σ ⊕ η)).toRight = Finset.univ := by ext; simp
  rw [l,r]

omit [Fintype η] in
/-- In an actual rooted antimatroid, the full visible cube at the empty
hidden mask is equivalent to every visible singleton being enabled. -/
theorem allVisible_iff_enabled (F : Family (σ ⊕ η)) (anti : Antimatroid F) (root : Rooted F) :
    AllVisible (slices F) ↔ ∀ a : σ, Sum.inl a ∈ enabled F ∅ := by
  constructor
  · intro all a
    have single := (mem_slices F {a} ∅).mp (all {a})
    simpa [mem_enabled] using single
  · intro active I
    apply (mem_slices F I ∅).mpr
    have sub : I.disjSum (∅ : Finset η) ⊆ enabled F ∅ := by
      intro e he
      cases e with
      | inl a => exact active a
      | inr h => exact False.elim (Finset.notMem_empty h (Finset.inr_mem_disjSum.mp he))
    simpa only [Finset.empty_union] using union_mem_of_subset_enabled anti root sub

/-- For a rooted union-closed family, using the whole displayed universe as
carrier amounts exactly to accepting the full visible and hidden masks. -/
theorem full_carrier_iff (U : Table σ η) (closed : UnionClosed (family U))
    (root : Rooted (family U)) :
    carrier (family U) = Finset.univ ↔ Finset.univ ∈ U Finset.univ := by
  rw [← full_mem_iff]
  constructor
  · intro eq
    exact eq ▸ carrier_mem closed ⟨∅, root⟩
  · intro member
    exact Finset.Subset.antisymm (Finset.subset_univ _) (feasible_le_carrier ⟨_, member⟩)

private def control (strictPair : Bool) : Table Bool Bool := fun T =>
  if T = ∅ then Finset.univ else if (T.card = 2) = (strictPair = true) then {Finset.univ}
  else Finset.univ.filter fun I => I ≠ ∅

/-- Both controls have full declared ground, all visible masks, and neither
hidden singleton enabled at the root. Tightening only the pair row breaks
union closure; enlarging only that row breaks accessibility. -/
theorem independent_inclusions :
    (∀ b, AllVisible (control b) ∧ Upper (control b) ∧ Finset.univ ∈ family (control b) ∧
      ∀ h : Bool, Sum.inr h ∉ enabled (family (control b)) ∅) ∧
    Accessible (family (control true)) ∧ ¬UnionClosed (family (control true)) ∧
    UnionClosed (family (control false)) ∧ ¬Accessible (family (control false)) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I; revert b I; decide
  · intro T I J sub hi
    change J ∈ control b T
    change I ∈ control b T at hi
    revert b T I J sub hi; decide
  · revert b; decide
  · revert b; decide

end Minerva.Experiments.CutLogic.HiddenReadiness
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.mem_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.mem_family
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.mem_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.mem_slices
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.family_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.family_slices
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.slices_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.slices_family
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.unionClosed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.unionClosed_iff
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.accessible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.accessible_iff
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.antimatroid_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.antimatroid_iff
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.upper_of_unionClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.upper_of_unionClosed
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.two_hidden_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.two_hidden_iff
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.rooted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.rooted_iff
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.hidden_disabled_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.hidden_disabled_iff
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.full_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.full_mem_iff
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.allVisible_iff_enabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.allVisible_iff_enabled
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.full_carrier_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.full_carrier_iff
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.independent_inclusions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.independent_inclusions
/-- info: 'Minerva.Experiments.CutLogic.HiddenReadiness.exact_table_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.HiddenReadiness.exact_table_iff

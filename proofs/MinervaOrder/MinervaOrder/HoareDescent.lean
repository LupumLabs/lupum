/-
Quotient descent for transported Hoare aggregation (S650 intake).

Strict functoriality makes opposed transports along mutual Hoare
comparison inverse. Aggregation is representative independent exactly
when branch data are covariant along singleton refinement. Requiring
descent for every branch assignment empties every fiber below a strict
successor.

Maximal generators normalize a finite Hoare class. Soundness and
idempotence need a preorder; uniqueness needs a partial order. The
operation laws cover singleton evaluation, finite-cover reassociation,
constant-family bind agreement, base change, and naturality. The cover
law keeps one result family and its singleton branches fixed, so it
does not establish result-changing dependent Kleisli composition.

All indices remain raw or normalized finite sets; no quotient-indexed
carrier or full dCBPV model is bundled. Unique backward lifts require
bijective transport. The collapse family witnesses permitted merging,
and a two-point example rejects strict naturality of normalization.
-/
import Mathlib.Order.Antichain
import Mathlib.Order.Preorder.Finite
import MinervaOrder.HoareExtension

namespace MinervaOrder

namespace HoareDescent

open Hoare

variable {α : Type*}

/-! ## Mutual comparison

The kernel of the posetal reflection. Because the comparison is
proposition valued, definitional proof irrelevance supplies the
cocycle laws of kernel-pair descent with no extra field: the two
transports of a mutually comparable pair are inverse bijections. -/

section MutualComparison

variable [Preorder α]

/-- Mutual Hoare comparison: the congruence of the posetal reflection. -/
def eqv (S T : Finset α) : Prop := Hoare.le S T ∧ Hoare.le T S

theorem eqv_refl (S : Finset α) : eqv S S :=
  ⟨Hoare.le_refl S, Hoare.le_refl S⟩

theorem eqv_symm {S T : Finset α} (h : eqv S T) : eqv T S :=
  ⟨h.2, h.1⟩

theorem eqv_trans {S T U : Finset α} (h : eqv S T) (h' : eqv T U) :
    eqv S U :=
  ⟨Hoare.le_trans h.1 h'.1, Hoare.le_trans h'.2 h.2⟩

/-- The comparison arrow between singleton worlds of comparable
outcomes. -/
theorem singleton_le_singleton {a b : α} (h : a ≤ b) :
    Hoare.le ({a} : Finset α) {b} := by
  intro s hs
  rw [Finset.mem_singleton] at hs
  exact ⟨b, Finset.mem_singleton_self b, hs ▸ h⟩

/-- Opposed transports compose to the identity. Proof irrelevance of
the comparison witnesses is definitional, so strict functoriality is
the whole cocycle. -/
theorem transport_transport (B : Family.{_, v} α) {S T : Finset α}
    (h : Hoare.le S T) (h' : Hoare.le T S) (x : B.fiber S) :
    B.transport h' (B.transport h x) = x := by
  rw [B.transport_trans]
  exact B.transport_refl S x

/-- Family descent, pointwise form: along mutual comparison the
transport is a bijection of representative fibers. -/
theorem transport_bijective (B : Family.{_, v} α) {S T : Finset α}
    (h : eqv S T) : Function.Bijective (B.transport h.1) :=
  ⟨fun x y hxy => by
    have hx := transport_transport B h.1 h.2 x
    rw [hxy, transport_transport B h.1 h.2 y] at hx
    exact hx.symm,
    fun y => ⟨B.transport h.2 y, transport_transport B h.2 h.1 y⟩⟩

end MutualComparison

/-! ## The unique-lift boundary

The category of elements of a family is always a discrete opfibration;
the extra discrete-fibration half is unique backward lifts. The lemma
prices that half exactly: it is bijectivity of every transport, which
reads refinement as fiber renaming and excludes both certificate
creation and certificate merging. The raw extension laws neither need
nor imply it; this discharges the R-143 boundary-lemma debt. -/

section UniqueLift

variable [Preorder α]

/-- Unique backward lifts along every comparison: the elementary
content of the discrete-fibration half of a discrete bifibration. -/
def UniqueLifts (B : Family.{_, v} α) : Prop :=
  ∀ {S T : Finset α} (h : Hoare.le S T) (y : B.fiber T),
    ∃! x : B.fiber S, B.transport h x = y

/-- **The bifibration boundary.** Unique backward lifts hold exactly
when every forward transport is a bijection. A discrete bifibration is
therefore not a completion of may-style refinement; it is the
renaming regime. -/
theorem uniqueLifts_iff_bijective (B : Family.{_, v} α) :
    UniqueLifts B ↔
      ∀ {S T : Finset α} (h : Hoare.le S T),
        Function.Bijective (B.transport h) :=
  ⟨fun hu _ _ h => (Function.bijective_iff_existsUnique _).mpr (hu h),
    fun hb _ _ h => (Function.bijective_iff_existsUnique _).mp (hb h)⟩

end UniqueLift

/-! ## The collapse family

A lawful family whose crossing transport merges two certificates. The
three raw laws hold for it because they are theorems over every strict
family, so the laws force no injectivity. Interpretations that count
or recover distinct certificates are invalidated by merging; the
may-style reading survives it. -/

section CollapseFamily

/-- Fibers are a doubleton below the empty world and pinned at every
nonempty world; the crossing transport collapses. -/
def collapseFamily : Family Bool where
  fiber S := { b : Bool // S.Nonempty → b = false }
  transport {_ T} _ x :=
    ⟨if T.Nonempty then false else x.1, fun hT => if_pos hT⟩
  transport_refl S x := by
    apply Subtype.ext
    show (if S.Nonempty then false else x.1) = x.1
    by_cases hS : S.Nonempty
    · rw [if_pos hS, x.2 hS]
    · rw [if_neg hS]
  transport_trans {S T U} h₁ h₂ x := by
    apply Subtype.ext
    show (if U.Nonempty then false else if T.Nonempty then false else x.1) =
      (if U.Nonempty then false else x.1)
    by_cases hU : U.Nonempty
    · rw [if_pos hU, if_pos hU]
    · have hT : ¬T.Nonempty := fun ⟨t, ht⟩ =>
        hU (let ⟨w, hw, _⟩ := h₂ t ht; ⟨w, hw⟩)
      rw [if_neg hU, if_neg hU, if_neg hT]

/-- The raw laws admit certificate merging: the collapse family is
strictly functorial and one of its transports is not injective. -/
theorem collapse_transport_not_injective :
    ∃ (S T : Finset Bool) (h : Hoare.le S T),
      ¬Function.Injective (collapseFamily.transport h) := by
  refine ⟨∅, {false},
    fun s hs => absurd hs (Finset.notMem_empty s), fun hinj => ?_⟩
  have h2 := hinj
    (a₁ := ⟨false, fun h => absurd h (by simp)⟩)
    (a₂ := ⟨true, fun h => absurd h (by simp)⟩)
    (Subtype.ext (by simp [collapseFamily]))
  exact Bool.false_ne_true (congrArg Subtype.val h2)

end CollapseFamily

/-! ## Carrier normalization

The maximal generators of a finite set. Soundness and idempotence
need only a preorder and no chain condition: any ascent from a
generator stays inside the finite generating set. Antisymmetry enters
only in the posetal layer: the antichain property and completeness. -/

section Normalize

variable [Preorder α] [DecidableLE α]

/-- The maximal generators of a finite set: the canonical
representative of its Hoare class. -/
def normalize (S : Finset α) : Finset α :=
  S.filter fun a => ∀ b ∈ S, a ≤ b → b ≤ a

theorem mem_normalize {S : Finset α} {a : α} :
    a ∈ normalize S ↔ a ∈ S ∧ ∀ b ∈ S, a ≤ b → b ≤ a :=
  Finset.mem_filter

theorem normalize_subset (S : Finset α) : normalize S ⊆ S :=
  Finset.filter_subset _ S

/-- Every generator lies below a maximal generator. Finiteness of the
generating set replaces any ascending-chain condition. -/
theorem exists_normalize_ge {S : Finset α} {a : α} (ha : a ∈ S) :
    ∃ m ∈ normalize S, a ≤ m := by
  obtain ⟨m, ham, hm⟩ := S.exists_le_maximal ha
  exact ⟨m, mem_normalize.mpr ⟨hm.1, fun b hb hmb => hm.2 hb hmb⟩, ham⟩

theorem le_normalize (S : Finset α) : Hoare.le S (normalize S) :=
  fun _ ha => exists_normalize_ge ha

theorem normalize_le (S : Finset α) : Hoare.le (normalize S) S :=
  Hoare.le_of_subset (normalize_subset S)

/-- Soundness: normalization stays in the Hoare class. -/
theorem eqv_normalize (S : Finset α) : eqv S (normalize S) :=
  ⟨le_normalize S, normalize_le S⟩

theorem normalize_idem (S : Finset α) :
    normalize (normalize S) = normalize S :=
  Finset.Subset.antisymm (normalize_subset _) fun _ ha =>
    mem_normalize.mpr
      ⟨ha, fun b hb => (mem_normalize.mp ha).2 b (normalize_subset S hb)⟩

theorem normalize_singleton (a : α) : normalize ({a} : Finset α) = {a} := by
  ext b
  simp only [mem_normalize, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl, -⟩
    rfl
  · rintro rfl
    refine ⟨rfl, fun c hc h => ?_⟩
    subst hc
    exact h

/-- Canonical family descent, naturality square: transporting to the
normal form commutes with transport along any comparison. Both routes
are transport along one proposition-valued arrow, so strict
functoriality closes the square; the vertical edges are bijections by
`transport_bijective`. -/
theorem transport_normalize_natural (B : Family.{_, v} α)
    {S T : Finset α} (h : Hoare.le S T) (x : B.fiber S) :
    B.transport (le_normalize T) (B.transport h x) =
      B.transport
        (Hoare.le_trans (normalize_le S)
          (Hoare.le_trans h (le_normalize T)))
        (B.transport (le_normalize S) x) := by
  rw [B.transport_trans, B.transport_trans]

end Normalize

section NormalizeComplete

variable [PartialOrder α] [DecidableLE α]

/-- The canonical representative is an antichain of the base order. -/
theorem normalize_isAntichain (S : Finset α) :
    IsAntichain (· ≤ ·) (normalize S : Set α) := by
  intro a ha b hb hab hle
  rw [Finset.mem_coe] at ha hb
  exact hab (le_antisymm hle ((mem_normalize.mp ha).2 b (normalize_subset S hb) hle))

/-- Completeness: mutually comparable sets have equal normal forms.
The proof bounces a maximal generator through both comparisons and
closes with antisymmetry. -/
theorem normalize_eq_normalize {S T : Finset α} (h : eqv S T) :
    normalize S = normalize T := by
  have key : ∀ {S T : Finset α}, eqv S T → normalize S ⊆ normalize T := by
    intro S T h m hm
    obtain ⟨t, ht, hmt⟩ := h.1 m (normalize_subset S hm)
    obtain ⟨n, hn, htn⟩ := exists_normalize_ge ht
    obtain ⟨s, hs, hns⟩ := h.2 n (normalize_subset T hn)
    have hsm : s ≤ m :=
      (mem_normalize.mp hm).2 s hs (hmt.trans (htn.trans hns))
    have hmn : m = n :=
      le_antisymm (hmt.trans htn) (hns.trans hsm)
    exact hmn ▸ hn
  exact Finset.Subset.antisymm (key h) (key (eqv_symm h))

/-- Quotient equality is executable: mutual Hoare comparison is Finset
equality of normal forms. -/
theorem eqv_iff_normalize_eq {S T : Finset α} :
    eqv S T ↔ normalize S = normalize T := by
  constructor
  · exact normalize_eq_normalize
  · intro h
    refine eqv_trans (eqv_normalize S) ?_
    rw [h]
    exact eqv_symm (eqv_normalize T)

end NormalizeComplete

/-! ## The descent gate

Family descent is automatic; the operation must be gated. Branch
covariance along singleton refinement is necessary and sufficient for
the transport-corrected union to be representative independent. The
necessity witness is the two-world comparison `{a, b} ~ {b}`. -/

section DescentGate

variable [Preorder α]
variable (B : Family.{_, v} α) [∀ t : Finset α, DecidableEq (B.fiber t)]

/-- Covariant branch data: finite branch subsets closed under
singleton transport. Equivalently, the branches form a finite
subfamily of the singleton restriction of `B` along the base
preorder. -/
def BranchCovariant (f : ∀ a : α, Finset (B.fiber {a})) : Prop :=
  ∀ {a b : α} (h : a ≤ b), ∀ x ∈ f a,
    B.transport (singleton_le_singleton h) x ∈ f b

/-- Representative independence of the extension across mutual Hoare
comparison, with the comparison transport explicit. -/
def OperationDescent (f : ∀ a : α, Finset (B.fiber {a})) : Prop :=
  ∀ {S T : Finset α} (h : eqv S T),
    (dke B f S).image (B.transport h.1) = dke B f T

/-- One-sided descent: a covariant branch pushes the extension forward
along any comparison. The transported element re-factors through a
dominating outcome of the target world. -/
theorem image_dke_subset {f : ∀ a : α, Finset (B.fiber {a})}
    (hf : BranchCovariant B f) {S T : Finset α} (h : Hoare.le S T) :
    (dke B f S).image (B.transport h) ⊆ dke B f T := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨a, ha, z, hz, rfl⟩ := (mem_dke B).mp hy
  obtain ⟨b, hb, hab⟩ := h a ha
  rw [mem_dke]
  refine ⟨b, hb, B.transport (singleton_le_singleton hab) z, hf hab z hz, ?_⟩
  rw [B.transport_trans, B.transport_trans]

theorem operationDescent_of_branchCovariant
    {f : ∀ a : α, Finset (B.fiber {a})} (hf : BranchCovariant B f) :
    OperationDescent B f := by
  intro S T h
  refine Finset.Subset.antisymm (image_dke_subset B hf h.1) fun x hx => ?_
  have hmem : B.transport h.2 x ∈ dke B f S :=
    image_dke_subset B hf h.2 (Finset.mem_image_of_mem _ hx)
  have himg : B.transport h.1 (B.transport h.2 x) ∈
      (dke B f S).image (B.transport h.1) :=
    Finset.mem_image_of_mem _ hmem
  rwa [transport_transport B h.2 h.1 x] at himg

theorem branchCovariant_of_operationDescent [DecidableEq α]
    {f : ∀ a : α, Finset (B.fiber {a})} (hd : OperationDescent B f) :
    BranchCovariant B f := by
  intro a b hab x hx
  have ha' : a ∈ ({a, b} : Finset α) := Finset.mem_insert_self a {b}
  have hpair : eqv ({a, b} : Finset α) {b} := by
    constructor
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨b, Finset.mem_singleton_self b, hab⟩
      · rw [Finset.mem_singleton] at hs
        exact ⟨b, Finset.mem_singleton_self b, hs ▸ le_rfl⟩
    · exact Hoare.le_of_subset
        (Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
  have hy : B.transport (singleton_le ha') x ∈ dke B f {a, b} :=
    (mem_dke B).mpr ⟨a, ha', x, hx, rfl⟩
  have himg : B.transport hpair.1 (B.transport (singleton_le ha') x) ∈ f b := by
    have hmem := Finset.mem_image_of_mem (B.transport hpair.1) hy
    rwa [hd hpair, dke_singleton] at hmem
  have hrw : B.transport hpair.1 (B.transport (singleton_le ha') x) =
      B.transport (singleton_le_singleton hab) x := by
    rw [B.transport_trans]
  rwa [hrw] at himg

/-- **The descent gate**. The transport-
corrected extension is representative independent exactly when the
branch data are covariant along singleton refinement. Family descent
never suffices on its own; `no_unrestricted_operationDescent` is the
minimal separation. -/
theorem operationDescent_iff_branchCovariant [DecidableEq α]
    (f : ∀ a : α, Finset (B.fiber {a})) :
    OperationDescent B f ↔ BranchCovariant B f :=
  ⟨branchCovariant_of_operationDescent B, operationDescent_of_branchCovariant B⟩

/-- Normalization form of operation descent: the raw result
transported to the canonical index is the extension at the normal
form. -/
theorem image_dke_normalize [DecidableLE α]
    {f : ∀ a : α, Finset (B.fiber {a})} (hf : BranchCovariant B f)
    (S : Finset α) :
    (dke B f S).image (B.transport (le_normalize S)) =
      dke B f (normalize S) :=
  operationDescent_of_branchCovariant B hf (eqv_normalize S)

/-- Representative independence with every transport index explicit:
one composite transport carries any representative onto the extension
at the other representative's normal form. -/
theorem dke_repr_independent [DecidableLE α]
    {f : ∀ a : α, Finset (B.fiber {a})} (hf : BranchCovariant B f)
    {S T : Finset α} (h : eqv S T) :
    (dke B f S).image
        (B.transport (Hoare.le_trans h.1 (le_normalize T))) =
      dke B f (normalize T) :=
  operationDescent_of_branchCovariant B hf (eqv_trans h (eqv_normalize T))

/-- Singleton evaluation: at a singleton world the canonical aggregation
is the branch transported onto the normal form. `normalize_singleton`
identifies the indices; the transport realizes that identification
and is a bijection by `transport_bijective`. -/
theorem dke_normalize_singleton [DecidableLE α]
    {f : ∀ a : α, Finset (B.fiber {a})} (hf : BranchCovariant B f)
    (a : α) :
    dke B f (normalize {a}) =
      (f a).image (B.transport (le_normalize {a})) := by
  rw [← image_dke_normalize B hf {a}, dke_singleton]

end DescentGate

/-! ## The degeneracy countertheorem

Quantifying descent over every branch assignment is not an
admissibility class: it suppresses evidence exactly at the outcomes
that normalization removes. -/

section Degeneracy

variable [PartialOrder α] [DecidableEq α]
variable (B : Family.{_, v} α) [∀ t : Finset α, DecidableEq (B.fiber t)]

/-- **Unrestricted branch quantification degenerates.** Every branch
assignment descends exactly when every singleton fiber below a strict
successor is empty. -/
theorem forall_operationDescent_iff_isEmpty :
    (∀ f : ∀ a : α, Finset (B.fiber {a}), OperationDescent B f) ↔
      ∀ a : α, (∃ b : α, a < b) → IsEmpty (B.fiber {a}) := by
  constructor
  · rintro hall a ⟨b, hab⟩
    refine ⟨fun x => ?_⟩
    have hx : x ∈
        (if h : a = a then
          {B.transport (singleton_le_singleton (le_of_eq h)) x}
        else (∅ : Finset (B.fiber {a}))) := by
      rw [dif_pos rfl]
      exact Finset.mem_singleton.mpr (B.transport_refl _ x).symm
    have hd : OperationDescent B fun c =>
        if h : a = c then
          {B.transport (singleton_le_singleton (le_of_eq h)) x}
        else ∅ :=
      hall _
    have hmem := branchCovariant_of_operationDescent B hd hab.le x hx
    rw [dif_neg hab.ne] at hmem
    exact absurd hmem (Finset.notMem_empty _)
  · intro hempty f
    apply operationDescent_of_branchCovariant
    intro a b hab x hx
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hid : B.transport (singleton_le_singleton hab) x = x :=
        B.transport_refl _ x
      rwa [hid]
    · exact ((hempty a ⟨b, hlt⟩).false x).elim

end Degeneracy

/-! ## Descended agreement and cover reassociation

Constant-family agreement descends as the monotone quotient bind; the
raw law needed no monotonicity, and the quotient law cannot drop it.
Cover reassociation needs covariant final branch data. Hoare monotonicity
of the intermediate branch separately makes the flattened index canonical.
The result family and singleton branch data remain fixed. -/

section QuotientBind

variable [Preorder α]

/-- **The quotient Hoare bind.** For a monotone branch the ordinary
bind is invariant across mutual Hoare comparison. Monotonicity is
exactly branch covariance at the constant family, so this is the
descended constant-family agreement law. -/
theorem biUnion_eq_of_eqv {β : Type*} [DecidableEq β]
    {f : α → Finset β} (hf : ∀ {a b : α}, a ≤ b → f a ⊆ f b)
    {S T : Finset α} (h : eqv S T) :
    S.biUnion f = T.biUnion f := by
  have key : ∀ {S T : Finset α}, Hoare.le S T →
      S.biUnion f ⊆ T.biUnion f := by
    intro S T hle x hx
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨b, hb, hab⟩ := hle a ha
    exact Finset.mem_biUnion.mpr ⟨b, hb, hf hab hxa⟩
  exact Finset.Subset.antisymm (key h.1) (key h.2)

variable {α' : Type*}

theorem le_biUnion [Preorder α'] [DecidableEq α']
    {g : α → Finset α'} (hg : ∀ {a b : α}, a ≤ b → Hoare.le (g a) (g b))
    {S T : Finset α} (h : Hoare.le S T) :
    Hoare.le (S.biUnion g) (T.biUnion g) := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨b, hb, hab⟩ := h a ha
  obtain ⟨y, hy, hxy⟩ := hg hab x hxa
  exact ⟨y, Finset.mem_biUnion.mpr ⟨b, hb, hy⟩, hxy⟩

theorem eqv_biUnion [Preorder α'] [DecidableEq α']
    {g : α → Finset α'} (hg : ∀ {a b : α}, a ≤ b → Hoare.le (g a) (g b))
    {S T : Finset α} (h : eqv S T) :
    eqv (S.biUnion g) (T.biUnion g) :=
  ⟨le_biUnion hg h.1, le_biUnion hg h.2⟩

/-- The flattened cover index is canonical: a
Hoare-monotone intermediate branch sends mutually comparable outer
sets to mutually comparable flattenings, so the normal form depends
only on the outer Hoare class. -/
theorem normalize_biUnion_eq [PartialOrder α'] [DecidableLE α'] [DecidableEq α']
    {g : α → Finset α'} (hg : ∀ {a b : α}, a ≤ b → Hoare.le (g a) (g b))
    {S T : Finset α} (h : eqv S T) :
    normalize (S.biUnion g) = normalize (T.biUnion g) :=
  normalize_eq_normalize (eqv_biUnion hg h)

omit [Preorder α] in
/-- Reassociate aggregation over a normalized cover, keeping `C` and `h` fixed.
Each partial aggregate transports through its inclusion and normalization.
Canonicality of the cover index is separate in `normalize_biUnion_eq`. -/
theorem dke_comp_normalize [Preorder α'] [DecidableLE α'] [DecidableEq α']
    (C : Family.{_, v} α') [∀ t : Finset α', DecidableEq (C.fiber t)]
    (g : α → Finset α') {h : ∀ a' : α', Finset (C.fiber {a'})}
    (hh : BranchCovariant C h) (t : Finset α) :
    dke C h (normalize (t.biUnion g)) =
      t.attach.biUnion fun a =>
        (dke C h (g a.1)).image
          (C.transport (Hoare.le_trans
            (Hoare.le_of_subset (Finset.subset_biUnion_of_mem g a.2))
            (le_normalize (t.biUnion g)))) := by
  rw [← image_dke_normalize C hh (t.biUnion g), dke_comp,
    Finset.biUnion_image]
  refine Finset.biUnion_congr rfl fun a _ => ?_
  rw [Finset.image_image]
  exact Finset.image_congr fun x _ => C.transport_trans _ _ x

end QuotientBind

/-! ## Base change and naturality

The substitution interface: monotone outcome maps reindex worlds by
direct image and evidence by transport along the image comparison; no
equality cast enters, because the singleton-image identification is
itself a mutual comparison. Family morphisms commute with the
extension. -/

section BaseChange

variable [Preorder α] {α' : Type*} [Preorder α'] [DecidableEq α']
variable {u : α → α'}

theorem le_image (hu : Monotone u) {S T : Finset α} (h : Hoare.le S T) :
    Hoare.le (S.image u) (T.image u) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, hab⟩ := h a ha
  exact ⟨u b, Finset.mem_image_of_mem u hb, hu hab⟩

/-- The pullback family along a monotone outcome map: fibers at the
direct image, transports along the image comparison. Strict
functoriality transfers by proof irrelevance. -/
def pullback (hu : Monotone u) (B' : Family.{_, v} α') : Family α where
  fiber S := B'.fiber (S.image u)
  transport h x := B'.transport (le_image hu h) x
  transport_refl S x := B'.transport_refl (S.image u) x
  transport_trans h₁ h₂ x :=
    B'.transport_trans (le_image hu h₁) (le_image hu h₂) x

instance {B' : Family.{_, v} α'} [∀ t : Finset α', DecidableEq (B'.fiber t)]
    {hu : Monotone u} (t : Finset α) :
    DecidableEq ((pullback hu B').fiber t) :=
  inferInstanceAs (DecidableEq (B'.fiber (t.image u)))

/-- Branch reindexing along the outcome map. The singleton fiber of
the pullback sits at the image singleton; the transport along
`u a ∈ {a}.image u` realizes the identification and is a bijection
because the two indices are mutually comparable. -/
def pullbackBranch (hu : Monotone u) (B' : Family.{_, v} α')
    [∀ t : Finset α', DecidableEq (B'.fiber t)]
    (f' : ∀ a' : α', Finset (B'.fiber {a'})) :
    ∀ a : α, Finset ((pullback hu B').fiber {a}) :=
  fun a => (f' (u a)).image
    (B'.transport (singleton_le
      (Finset.mem_image_of_mem u (Finset.mem_singleton_self a))))

/-- **Base change.** Extending the reindexed branch over `T` is
extending the original branch over the direct image; duplicate images
collapse by finite-set idempotence. This is the raw substitution law
for the operation, and at canonical indices it composes with
`normalize_eq_normalize`. -/
theorem dke_pullback (hu : Monotone u) (B' : Family.{_, v} α')
    [∀ t : Finset α', DecidableEq (B'.fiber t)]
    (f' : ∀ a' : α', Finset (B'.fiber {a'})) (T : Finset α) :
    dke (pullback hu B') (pullbackBranch hu B' f') T =
      dke B' f' (T.image u) := by
  ext x
  rw [mem_dke]
  constructor
  · rintro ⟨a, ha, y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact (mem_dke B').mpr ⟨u a, Finset.mem_image_of_mem u ha, z, hz,
      (B'.transport_trans
        (singleton_le (Finset.mem_image_of_mem u (Finset.mem_singleton_self a)))
        (le_image hu (singleton_le ha)) z).symm⟩
  · intro hx
    obtain ⟨a', ha', z, hz, hxz⟩ := (mem_dke B').mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    refine ⟨a, ha,
      B'.transport (singleton_le
        (Finset.mem_image_of_mem u (Finset.mem_singleton_self a))) z,
      Finset.mem_image_of_mem _ hz, ?_⟩
    rw [← hxz]
    exact B'.transport_trans
      (singleton_le (Finset.mem_image_of_mem u (Finset.mem_singleton_self a)))
      (le_image hu (singleton_le ha)) z

/-- Substitution preserves the admissible class: the reindexed branch
of a covariant branch is covariant. -/
theorem pullbackBranch_covariant (hu : Monotone u) (B' : Family.{_, v} α')
    [∀ t : Finset α', DecidableEq (B'.fiber t)]
    {f' : ∀ a' : α', Finset (B'.fiber {a'})}
    (hf' : BranchCovariant B' f') :
    BranchCovariant (pullback hu B') (pullbackBranch hu B' f') := by
  intro a b hab x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr
    ⟨B'.transport (singleton_le_singleton (hu hab)) z, hf' (hu hab) z hz, ?_⟩
  exact (B'.transport_trans (singleton_le_singleton (hu hab))
      (singleton_le (Finset.mem_image_of_mem u (Finset.mem_singleton_self b)))
      z).trans
    (B'.transport_trans
      (singleton_le (Finset.mem_image_of_mem u (Finset.mem_singleton_self a)))
      (le_image hu (singleton_le_singleton hab)) z).symm

end BaseChange

section FamilyMorphism

variable [Preorder α]

/-- A morphism of Hoare families: fiberwise maps commuting with
transport. -/
structure Hom (B : Family.{_, v} α) (C : Family.{_, w} α) where
  app : ∀ S : Finset α, B.fiber S → C.fiber S
  naturality : ∀ {S T : Finset α} (h : Hoare.le S T) (x : B.fiber S),
    C.transport h (app S x) = app T (B.transport h x)

variable (B : Family.{_, v} α) (C : Family.{_, w} α)
variable [∀ t : Finset α, DecidableEq (B.fiber t)]
variable [∀ t : Finset α, DecidableEq (C.fiber t)]

/-- Naturality of the extension in the evidence family: pushing the
result along a family morphism is extending the pushed branch. -/
theorem dke_map (θ : Hom B C) (f : ∀ a : α, Finset (B.fiber {a}))
    (T : Finset α) :
    (dke B f T).image (θ.app T) =
      dke C (fun a => (f a).image (θ.app {a})) T := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, ha, z, hz, rfl⟩ := (mem_dke B).mp hy
    exact (mem_dke C).mpr ⟨a, ha, θ.app {a} z, Finset.mem_image_of_mem _ hz,
      θ.naturality (singleton_le ha) z⟩
  · intro hx
    obtain ⟨a, ha, y, hy, rfl⟩ := (mem_dke C).mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr
      ⟨B.transport (singleton_le ha) z, (mem_dke B).mpr ⟨a, ha, z, hz, rfl⟩,
        (θ.naturality (singleton_le ha) z).symm⟩

omit [∀ t : Finset α, DecidableEq (B.fiber t)] in
/-- Family morphisms preserve the admissible class. -/
theorem branchCovariant_map (θ : Hom B C)
    {f : ∀ a : α, Finset (B.fiber {a})} (hf : BranchCovariant B f) :
    BranchCovariant C (fun a => (f a).image (θ.app {a})) := by
  intro a b hab x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr
    ⟨B.transport (singleton_le_singleton hab) z, hf hab z hz,
      (θ.naturality (singleton_le_singleton hab) z).symm⟩

end FamilyMorphism

/-! ## Finite countermodels

Both pins are two-point. The bind failure shows family descent never
implies operation descent, on a family that is constant, bijective,
and fully descended. The naturality failure shows the canonical
representative is not strictly natural under base change; the
comparison survives after renormalization. -/

section Countermodels

/-- **The minimal descent failure.** Constant `Unit` evidence on the
two-point chain, with a branch only at the dominated outcome, fails
descent at `{false, true} ~ {true}`. Every raw law holds and every
transport is a bijection; the branch is simply not covariant. -/
theorem no_unrestricted_operationDescent :
    ¬OperationDescent (Family.const Bool Unit)
      (fun b => if b then ∅ else {()}) := by
  intro hd
  have h : eqv ({false, true} : Finset Bool) {true} := by
    constructor
    · intro s hs
      exact ⟨true, Finset.mem_singleton_self true, Bool.le_true s⟩
    · intro s hs
      rw [Finset.mem_singleton] at hs
      exact ⟨true, Finset.mem_insert_of_mem (Finset.mem_singleton_self true),
        hs ▸ le_rfl⟩
  have hdes := hd h
  have hmem : (() : Unit) ∈
      dke (Family.const Bool Unit) (fun b => if b then ∅ else {()})
        {false, true} := by
    rw [dke_const]
    decide
  have hone : (() : Unit) ∈
      dke (Family.const Bool Unit) (fun b => if b then ∅ else {()}) {true} := by
    rw [← hdes]
    exact Finset.mem_image_of_mem _ hmem
  rw [dke_const] at hone
  revert hone
  decide

/-- **Normalization is not strictly natural.** A monotone map of a
two-point antichain onto the two-point chain sends a normal form to a
set that is not normal. The canonical action on representatives is
therefore image followed by renormalization, and only the Hoare class
of the image is functorial on the nose. -/
theorem no_strict_normalize_naturality :
    ∃ (u : Finset (Fin 2) → Bool) (S : Finset (Finset (Fin 2))),
      Monotone u ∧ (normalize S).image u ≠ normalize (S.image u) := by
  refine ⟨fun s => decide ((0 : Fin 2) ∈ s), {{0}, {1}}, ?_, ?_⟩
  · intro s t hst
    by_cases h0 : (0 : Fin 2) ∈ s
    · simp [h0, hst h0]
    · simp [h0]
  · decide

end Countermodels

end HoareDescent

end MinervaOrder

/-! The descent layer stays within the established mathlib footprint.
These guards make any axiom growth fail the build. -/

/-- info: 'MinervaOrder.HoareDescent.eqv_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.eqv_refl

/-- info: 'MinervaOrder.HoareDescent.eqv_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.eqv_symm

/-- info: 'MinervaOrder.HoareDescent.eqv_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.eqv_trans

/-- info: 'MinervaOrder.HoareDescent.singleton_le_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.singleton_le_singleton

/-- info: 'MinervaOrder.HoareDescent.transport_transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.transport_transport

/-- info: 'MinervaOrder.HoareDescent.transport_bijective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.transport_bijective

/-- info: 'MinervaOrder.HoareDescent.uniqueLifts_iff_bijective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.uniqueLifts_iff_bijective

/-- info: 'MinervaOrder.HoareDescent.collapse_transport_not_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.collapse_transport_not_injective

/-- info: 'MinervaOrder.HoareDescent.mem_normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.mem_normalize

/-- info: 'MinervaOrder.HoareDescent.normalize_subset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.normalize_subset

/-- info: 'MinervaOrder.HoareDescent.exists_normalize_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.exists_normalize_ge

/-- info: 'MinervaOrder.HoareDescent.le_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.le_normalize

/-- info: 'MinervaOrder.HoareDescent.normalize_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.normalize_le

/-- info: 'MinervaOrder.HoareDescent.eqv_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.eqv_normalize

/-- info: 'MinervaOrder.HoareDescent.normalize_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.normalize_idem

/-- info: 'MinervaOrder.HoareDescent.normalize_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.normalize_singleton

/-- info: 'MinervaOrder.HoareDescent.normalize_isAntichain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.normalize_isAntichain

/-- info: 'MinervaOrder.HoareDescent.normalize_eq_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.normalize_eq_normalize

/-- info: 'MinervaOrder.HoareDescent.eqv_iff_normalize_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.eqv_iff_normalize_eq

/-- info: 'MinervaOrder.HoareDescent.transport_normalize_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.transport_normalize_natural

/-- info: 'MinervaOrder.HoareDescent.image_dke_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.image_dke_subset

/--
info: 'MinervaOrder.HoareDescent.operationDescent_of_branchCovariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.operationDescent_of_branchCovariant

/--
info: 'MinervaOrder.HoareDescent.branchCovariant_of_operationDescent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.branchCovariant_of_operationDescent

/--
info: 'MinervaOrder.HoareDescent.operationDescent_iff_branchCovariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.operationDescent_iff_branchCovariant

/-- info: 'MinervaOrder.HoareDescent.image_dke_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.image_dke_normalize

/-- info: 'MinervaOrder.HoareDescent.dke_repr_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.dke_repr_independent

/-- info: 'MinervaOrder.HoareDescent.dke_normalize_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.dke_normalize_singleton

/--
info: 'MinervaOrder.HoareDescent.forall_operationDescent_iff_isEmpty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.forall_operationDescent_iff_isEmpty

/-- info: 'MinervaOrder.HoareDescent.biUnion_eq_of_eqv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.biUnion_eq_of_eqv

/-- info: 'MinervaOrder.HoareDescent.le_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.le_biUnion

/-- info: 'MinervaOrder.HoareDescent.eqv_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.eqv_biUnion

/-- info: 'MinervaOrder.HoareDescent.normalize_biUnion_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.normalize_biUnion_eq

/-- info: 'MinervaOrder.HoareDescent.dke_comp_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.dke_comp_normalize

/-- info: 'MinervaOrder.HoareDescent.le_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.le_image

/-- info: 'MinervaOrder.HoareDescent.dke_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.dke_pullback

/-- info: 'MinervaOrder.HoareDescent.pullbackBranch_covariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.pullbackBranch_covariant

/-- info: 'MinervaOrder.HoareDescent.dke_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.dke_map

/-- info: 'MinervaOrder.HoareDescent.branchCovariant_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.branchCovariant_map

/-- info: 'MinervaOrder.HoareDescent.no_unrestricted_operationDescent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.no_unrestricted_operationDescent

/-- info: 'MinervaOrder.HoareDescent.no_strict_normalize_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HoareDescent.no_strict_normalize_naturality

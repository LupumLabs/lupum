/-
Transported singleton aggregation over finite Hoare choices (S439, R-143).

Strict covariant transport supplies singleton evaluation, reassociation
over a finite cover, and ordinary-bind agreement for constant families.
The cover law keeps one result family and its branch data fixed. It does
not establish result-changing dependent Kleisli composition or a full
dCBPV model. `RestrictedEvidenceFusion` separates these obligations.

Contravariant Smyth families supply the same aggregation laws. The other
two variance choices fail to supply singleton-to-aggregate transport in
general. Proposition-valued must validates contraction, while arbitrary
Type-valued branch tuples do not. Exception pairings commute for every
input exactly when the exception carrier is subsingleton.
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum.Eq

namespace MinervaOrder

namespace Hoare

variable {α : Type*} [Preorder α]

/-- The Hoare (lower) comparison on finite possibility sets: every
alternative on the left refines into some alternative on the right. -/
def le (S T : Finset α) : Prop := ∀ s ∈ S, ∃ t ∈ T, s ≤ t

theorem le_refl (S : Finset α) : le S S :=
  fun s hs => ⟨s, hs, Preorder.le_refl s⟩

theorem le_trans {S T U : Finset α} (hST : le S T) (hTU : le T U) :
    le S U := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hST s hs
  obtain ⟨u, hu, htu⟩ := hTU t ht
  exact ⟨u, hu, Preorder.le_trans _ _ _ hst htu⟩

/-- Membership supplies a singleton-to-aggregate comparison. -/
theorem singleton_le {a : α} {t : Finset α} (ha : a ∈ t) :
    le {a} t := by
  intro s hs
  rw [Finset.mem_singleton] at hs
  exact ⟨a, ha, hs ▸ Preorder.le_refl s⟩

theorem le_of_subset {S T : Finset α} (h : S ⊆ T) : le S T :=
  fun s hs => ⟨s, h hs, Preorder.le_refl s⟩

/-- Fibers with strictly functorial covariant transport along Hoare comparison. -/
structure Family (α : Type u) [Preorder α] : Type (max u (v + 1)) where
  fiber : Finset α → Type v
  transport : ∀ {S T : Finset α}, le S T → fiber S → fiber T
  transport_refl : ∀ (S : Finset α) (x : fiber S),
    transport (le_refl S) x = x
  transport_trans : ∀ {S T U : Finset α} (h₁ : le S T) (h₂ : le T U)
    (x : fiber S), transport h₂ (transport h₁ x) = transport (le_trans h₁ h₂) x

variable (B : Family.{_, v} α) [∀ t : Finset α, DecidableEq (B.fiber t)]

/-- Transport each singleton branch into the aggregate fiber, then take its union. -/
def dke (f : ∀ a : α, Finset (B.fiber {a})) (t : Finset α) :
    Finset (B.fiber t) :=
  t.attach.biUnion fun a => (f a.1).image (B.transport (singleton_le a.2))

theorem mem_dke {f : ∀ a : α, Finset (B.fiber {a})} {t : Finset α}
    {x : B.fiber t} :
    x ∈ dke B f t ↔
      ∃ a, ∃ ha : a ∈ t, ∃ y ∈ f a, B.transport (singleton_le ha) y = x := by
  simp only [dke, Finset.mem_biUnion, Finset.mem_attach, Finset.mem_image,
    true_and, Subtype.exists]

/-- Singleton aggregation evaluates the branch with identity transport. -/
theorem dke_singleton (f : ∀ a : α, Finset (B.fiber {a})) (a : α) :
    dke B f {a} = f a := by
  ext x
  rw [mem_dke]
  constructor
  · rintro ⟨b, hb, y, hy, rfl⟩
    rw [Finset.mem_singleton] at hb
    subst hb
    rwa [B.transport_refl]
  · intro hx
    exact ⟨a, Finset.mem_singleton_self a, x, hx, B.transport_refl _ x⟩

omit [Preorder α] in
/-- Reassociate a finite cover, transporting each partial aggregate into its union.
The result family and singleton branch data stay fixed. -/
theorem dke_comp {α' : Type*} [Preorder α'] [DecidableEq α']
    (B : Family.{_, v} α') [∀ t : Finset α', DecidableEq (B.fiber t)]
    (g : α → Finset α') (h : ∀ a' : α', Finset (B.fiber {a'}))
    (t : Finset α) :
    dke B h (t.biUnion g) =
      t.attach.biUnion fun a =>
        (dke B h (g a.1)).image
          (B.transport (le_of_subset (Finset.subset_biUnion_of_mem g a.2))) := by
  ext x
  rw [mem_dke]
  constructor
  · rintro ⟨a', ha', y, hy, rfl⟩
    obtain ⟨a, ha, ha'g⟩ := Finset.mem_biUnion.mp ha'
    rw [Finset.mem_biUnion]
    refine ⟨⟨a, ha⟩, Finset.mem_attach _ _, ?_⟩
    rw [Finset.mem_image]
    refine ⟨B.transport (singleton_le ha'g) y, ?_, ?_⟩
    · rw [mem_dke]
      exact ⟨a', ha'g, y, hy, rfl⟩
    · rw [B.transport_trans]
  · intro hx
    obtain ⟨⟨a, ha⟩, -, hmem⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨a', ha'g, y, hy, rfl⟩ := (mem_dke B).mp hz
    refine ⟨a', Finset.mem_biUnion.mpr ⟨a, ha, ha'g⟩, y, hy, ?_⟩
    rw [B.transport_trans]

def Family.const (α : Type u) [Preorder α] (β : Type v) : Family α where
  fiber _ := β
  transport _ x := x
  transport_refl _ _ := rfl
  transport_trans _ _ _ := rfl

instance {β : Type v} [DecidableEq β] (t : Finset α) :
    DecidableEq ((Family.const α β).fiber t) :=
  inferInstanceAs (DecidableEq β)

/-- Constant-family aggregation agrees with ordinary finite-set bind. -/
theorem dke_const {β : Type v} [DecidableEq β]
    (f : α → Finset β) (t : Finset α) :
    dke (Family.const α β) f t = t.biUnion f := by
  ext x
  rw [mem_dke]
  constructor
  · rintro ⟨a, ha, y, hy, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, hy⟩
  · intro hx
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
    exact ⟨a, ha, x, hxa, rfl⟩

/-- A strictly functorial contravariant family along subset inclusion,
the discrete specialization of the negative Hoare corner. -/
structure ContraFamily (α : Type u) : Type (max u (v + 1)) where
  fiber : Finset α → Type v
  transport : ∀ {S T : Finset α}, S ⊆ T → fiber T → fiber S
  transport_refl : ∀ (S : Finset α) (x : fiber S),
    transport (Finset.Subset.refl S) x = x
  transport_trans : ∀ {S T U : Finset α} (hST : S ⊆ T) (hTU : T ⊆ U)
    (x : fiber U), transport hST (transport hTU x) = transport (hST.trans hTU) x

/-- The dual negative corner, at the discrete two-point witness. A
strictly functorial contravariant family along inclusion has no required
map from a singleton fiber into the aggregate fiber. -/
theorem no_contravariant_union_transport :
    ∃ B : ContraFamily.{0, 0} (Fin 2), IsEmpty (B.fiber {0} → B.fiber {0, 1}) := by
  let B : ContraFamily.{0, 0} (Fin 2) :=
    { fiber := fun S => PLift (¬ ({0, 1} : Finset (Fin 2)) ⊆ S)
      transport := fun {S T} hST x => ⟨fun hS => x.down (hS.trans hST)⟩
      transport_refl := fun _ _ => Subsingleton.elim _ _
      transport_trans := fun _ _ _ => Subsingleton.elim _ _ }
  refine ⟨B, ?_⟩
  exact ⟨fun f => (f ⟨by decide⟩).down (Finset.Subset.refl _)⟩

end Hoare

namespace Smyth

/-- The Smyth (upper) comparison: every alternative on the right is
refined by some alternative on the left. -/
def le {α : Type*} [Preorder α] (S T : Finset α) : Prop :=
  ∀ t ∈ T, ∃ s ∈ S, s ≤ t

theorem le_refl {α : Type*} [Preorder α] (S : Finset α) : le S S :=
  fun s hs => ⟨s, hs, Preorder.le_refl s⟩

theorem le_trans {α : Type*} [Preorder α] {S T U : Finset α}
    (hST : le S T) (hTU : le T U) : le S U := by
  intro u hu
  obtain ⟨t, ht, htu⟩ := hTU u hu
  obtain ⟨s, hs, hst⟩ := hST t ht
  exact ⟨s, hs, Preorder.le_trans _ _ _ hst htu⟩

/-- Membership orients the Smyth singleton arrow the other way:
`a ∈ t` gives `t ≤_S {a}`, never `{a} ≤_S t`. -/
theorem le_singleton {α : Type*} [Preorder α] {a : α} {t : Finset α}
    (ha : a ∈ t) : le t {a} := by
  intro s hs
  rw [Finset.mem_singleton] at hs
  exact ⟨a, ha, hs ▸ Preorder.le_refl s⟩

/-- Inclusion induces the reversed Smyth comparison. This is the arrow
used to transport a stagewise aggregate into the flattened aggregate. -/
theorem le_of_subset {α : Type*} [Preorder α] {S T : Finset α}
    (h : S ⊆ T) : le T S :=
  fun s hs => ⟨s, h hs, Preorder.le_refl s⟩

/-- A split negative family over finite Smyth choices: transport is
contravariant along the Smyth comparison. Membership then supplies the
same singleton-to-aggregate map used by the covariant Hoare extension. -/
structure Family (α : Type u) [Preorder α] : Type (max u (v + 1)) where
  fiber : Finset α → Type v
  transport : ∀ {S T : Finset α}, le S T → fiber T → fiber S
  transport_refl : ∀ (S : Finset α) (x : fiber S),
    transport (le_refl S) x = x
  transport_trans : ∀ {S T U : Finset α} (h₁ : le S T) (h₂ : le T U)
    (x : fiber U), transport h₁ (transport h₂ x) = transport (le_trans h₁ h₂) x

variable {α : Type*} [Preorder α]
variable (B : Family.{_, v} α) [∀ t : Finset α, DecidableEq (B.fiber t)]

/-- The transport-corrected union for a contravariant Smyth family. -/
def dke (f : ∀ a : α, Finset (B.fiber {a})) (t : Finset α) :
    Finset (B.fiber t) :=
  t.attach.biUnion fun a => (f a.1).image (B.transport (le_singleton a.2))

theorem mem_dke {f : ∀ a : α, Finset (B.fiber {a})} {t : Finset α}
    {x : B.fiber t} :
    x ∈ dke B f t ↔
      ∃ a, ∃ ha : a ∈ t, ∃ y ∈ f a, B.transport (le_singleton ha) y = x := by
  simp only [dke, Finset.mem_biUnion, Finset.mem_attach, Finset.mem_image,
    true_and, Subtype.exists]

/-- Singleton aggregation evaluates the branch with identity transport. -/
theorem dke_singleton (f : ∀ a : α, Finset (B.fiber {a})) (a : α) :
    dke B f {a} = f a := by
  ext x
  rw [mem_dke]
  constructor
  · rintro ⟨b, hb, y, hy, rfl⟩
    rw [Finset.mem_singleton] at hb
    subst hb
    rwa [B.transport_refl]
  · intro hx
    exact ⟨a, Finset.mem_singleton_self a, x, hx, B.transport_refl _ x⟩

omit [Preorder α] in
/-- Reassociate a finite cover with contravariant Smyth transport.
The result family and singleton branch data stay fixed. -/
theorem dke_comp {α' : Type*} [Preorder α'] [DecidableEq α']
    (B : Family.{_, v} α') [∀ t : Finset α', DecidableEq (B.fiber t)]
    (g : α → Finset α') (h : ∀ a' : α', Finset (B.fiber {a'}))
    (t : Finset α) :
    dke B h (t.biUnion g) =
      t.attach.biUnion fun a =>
        (dke B h (g a.1)).image
          (B.transport (le_of_subset (Finset.subset_biUnion_of_mem g a.2))) := by
  ext x
  rw [mem_dke]
  constructor
  · rintro ⟨a', ha', y, hy, rfl⟩
    obtain ⟨a, ha, ha'g⟩ := Finset.mem_biUnion.mp ha'
    rw [Finset.mem_biUnion]
    refine ⟨⟨a, ha⟩, Finset.mem_attach _ _, ?_⟩
    rw [Finset.mem_image]
    refine ⟨B.transport (le_singleton ha'g) y, ?_, ?_⟩
    · rw [mem_dke]
      exact ⟨a', ha'g, y, hy, rfl⟩
    · rw [B.transport_trans]
  · intro hx
    obtain ⟨⟨a, ha⟩, -, hmem⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨a', ha'g, y, hy, rfl⟩ := (mem_dke B).mp hz
    refine ⟨a', Finset.mem_biUnion.mpr ⟨a, ha, ha'g⟩, y, hy, ?_⟩
    rw [B.transport_trans]

def Family.const (α : Type u) [Preorder α] (β : Type v) : Family α where
  fiber _ := β
  transport _ x := x
  transport_refl _ _ := rfl
  transport_trans _ _ _ := rfl

instance {β : Type v} [DecidableEq β] (t : Finset α) :
    DecidableEq ((Family.const α β).fiber t) :=
  inferInstanceAs (DecidableEq β)

/-- Agreement with ordinary finite-set bind on constant families. -/
theorem dke_const {β : Type v} [DecidableEq β]
    (f : α → Finset β) (t : Finset α) :
    dke (Family.const α β) f t = t.biUnion f := by
  ext x
  rw [mem_dke]
  constructor
  · rintro ⟨a, ha, y, hy, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, hy⟩
  · intro hx
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
    exact ⟨a, ha, x, hxa, rfl⟩

/-- Covariant transport along Smyth comparison on a discrete carrier.
It need not supply singleton-to-aggregate transport. -/
structure CovFamily (α : Type u) : Type (max u (v + 1)) where
  fiber : Finset α → Type v
  transport : ∀ {S T : Finset α}, T ⊆ S → fiber S → fiber T
  transport_refl : ∀ (S : Finset α) (x : fiber S),
    transport (Finset.Subset.refl S) x = x
  transport_trans : ∀ {S T U : Finset α} (hTS : T ⊆ S) (hUT : U ⊆ T)
    (x : fiber S), transport hUT (transport hTS x) = transport (hUT.trans hTS) x

theorem no_union_transport :
    ∃ B : CovFamily.{0, 0} (Fin 2), IsEmpty (B.fiber {0} → B.fiber {0, 1}) := by
  let B : CovFamily.{0, 0} (Fin 2) :=
    { fiber := fun S => PLift (¬ ({0, 1} : Finset (Fin 2)) ⊆ S)
      transport := fun {S T} hTS x => ⟨fun hT => x.down (hT.trans hTS)⟩
      transport_refl := fun _ _ => Subsingleton.elim _ _
      transport_trans := fun _ _ _ => Subsingleton.elim _ _ }
  refine ⟨B, ?_⟩
  exact ⟨fun f => (f ⟨by decide⟩).down (Finset.Subset.refl _)⟩

end Smyth

namespace MustSpecification

/-- The demonic observation of a finite possibility set. -/
def Must {α : Type*} (t : Finset α) (Q : α → Prop) : Prop :=
  ∀ a ∈ t, Q a

theorem must_singleton {α : Type*} (a : α) (Q : α → Prop) :
    Must {a} Q ↔ Q a := by
  classical
  simp [Must]

/-- Exact specification-level bind for universal nondeterminism. -/
theorem must_biUnion {α β : Type*} [DecidableEq β]
    (t : Finset α) (k : α → Finset β) (Q : β → Prop) :
    Must (t.biUnion k) Q ↔ ∀ a ∈ t, Must (k a) Q := by
  constructor
  · intro h a ha b hb
    exact h b (Finset.mem_biUnion.mpr ⟨a, ha, hb⟩)
  · intro h b hb
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp hb
    exact h a ha b hba

/-- Proposition-valued must validates contraction. -/
theorem prop_contraction (P : Prop) : (P ∧ P) ↔ P :=
  ⟨And.left, fun h => ⟨h, h⟩⟩

/-- Arbitrary Type-valued branch tuples do not validate contraction.
This two-element witness is the finite-powerset provenance obstruction. -/
theorem no_bool_contraction : IsEmpty ((Bool × Bool) ≃ Bool) := by
  constructor
  intro h
  have hcard := Fintype.card_congr h
  norm_num at hcard

end MustSpecification

namespace ExceptionCostrength

variable {E : Type*}

/-- The left dependent pairing: the first computation's exception wins. -/
def dstL {A B : Type*} : E ⊕ A → E ⊕ B → E ⊕ (A × B)
  | .inl e, _ => .inl e
  | .inr _, .inl e => .inl e
  | .inr a, .inr b => .inr (a, b)

/-- The right dependent pairing: the second computation's exception wins. -/
def dstR {A B : Type*} : E ⊕ A → E ⊕ B → E ⊕ (A × B)
  | _, .inl e => .inl e
  | .inl e, .inr _ => .inl e
  | .inr a, .inr b => .inr (a, b)

/-- With at most one exception, evaluation order is unobservable. -/
theorem dstL_eq_dstR_of_subsingleton [Subsingleton E] {A B : Type*}
    (x : E ⊕ A) (y : E ⊕ B) : dstL x y = dstR x y := by
  cases x with
  | inl e₁ =>
    cases y with
    | inl e₂ => exact congrArg Sum.inl (Subsingleton.elim e₁ e₂)
    | inr b => rfl
  | inr a =>
    cases y with
    | inl e₂ => rfl
    | inr b => rfl

/-- With two distinguishable exceptions, the pairings disagree on the
double-error input: error precedence is genuine information. -/
theorem subsingleton_of_dst_eq
    (h : ∀ x y : E ⊕ PUnit, dstL x y = dstR x y) : Subsingleton E := by
  constructor
  intro e₁ e₂
  have := h (.inl e₁) (.inl e₂)
  simpa [dstL, dstR] using this

end ExceptionCostrength

end MinervaOrder

/-! The extension algebra admits no domain axioms beyond the mathlib
baseline. These guards make any footprint growth fail the build. -/

/-- info: 'MinervaOrder.Hoare.le_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Hoare.le_refl

/-- info: 'MinervaOrder.Hoare.le_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Hoare.le_trans

/-- info: 'MinervaOrder.Hoare.singleton_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Hoare.singleton_le

/-- info: 'MinervaOrder.Hoare.le_of_subset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Hoare.le_of_subset

/-- info: 'MinervaOrder.Hoare.mem_dke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Hoare.mem_dke

/-- info: 'MinervaOrder.Hoare.dke_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Hoare.dke_singleton

/-- info: 'MinervaOrder.Hoare.dke_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Hoare.dke_comp

/-- info: 'MinervaOrder.Hoare.dke_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Hoare.dke_const

/-- info: 'MinervaOrder.Hoare.no_contravariant_union_transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Hoare.no_contravariant_union_transport

/-- info: 'MinervaOrder.Smyth.le_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Smyth.le_refl

/-- info: 'MinervaOrder.Smyth.le_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Smyth.le_trans

/-- info: 'MinervaOrder.Smyth.le_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Smyth.le_singleton

/-- info: 'MinervaOrder.Smyth.le_of_subset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Smyth.le_of_subset

/-- info: 'MinervaOrder.Smyth.no_union_transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Smyth.no_union_transport

/-- info: 'MinervaOrder.ExceptionCostrength.dstL_eq_dstR_of_subsingleton' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.ExceptionCostrength.dstL_eq_dstR_of_subsingleton

/-- info: 'MinervaOrder.ExceptionCostrength.subsingleton_of_dst_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ExceptionCostrength.subsingleton_of_dst_eq

/-- info: 'MinervaOrder.Smyth.mem_dke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Smyth.mem_dke

/-- info: 'MinervaOrder.Smyth.dke_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Smyth.dke_singleton

/-- info: 'MinervaOrder.Smyth.dke_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Smyth.dke_comp

/-- info: 'MinervaOrder.Smyth.dke_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Smyth.dke_const

/-- info: 'MinervaOrder.MustSpecification.must_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MustSpecification.must_singleton

/-- info: 'MinervaOrder.MustSpecification.must_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MustSpecification.must_biUnion

/-- info: 'MinervaOrder.MustSpecification.prop_contraction' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.MustSpecification.prop_contraction

/-- info: 'MinervaOrder.MustSpecification.no_bool_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MustSpecification.no_bool_contraction

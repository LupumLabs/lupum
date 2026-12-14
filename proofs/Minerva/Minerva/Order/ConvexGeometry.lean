import MinervaOrder.FloorFamily
import MinervaOrder.CanonicalWords

/-!
# The convex-geometry dual of finite antimatroids

The question. `FloorFamily` grades a finite family on its feasible
side: an antimatroid is accessible and closed under union. The
closure side is the convex geometry: a closure system whose closure
satisfies the anti-exchange axiom. Björner and Ziegler (1992, notes,
p. 346) credit the fact that the two are one structure under
complementation to Björner (1985); Edelman and Jamison state it in
1985. This module mechanizes that duality over explicit finite families, so a feasible family can
be graded by its closure, and a closure by its feasible family.

What the module owns:

* complementation in a ground set `E` (`compl`), an involution on the
  families on `E` (`compl_compl`), and the clause dictionary: `E` is a
  complement member exactly when the family is rooted, `∅` exactly
  when `E` is a member, intersection closure of the complements is
  union closure, and the one-element extension of the complements is
  accessibility (`univ`-free, over any `E`);
* the family cryptomorphism, both ways: for a family on `E`, `E` is a
  member and the family is an antimatroid exactly when its complements
  form a convex geometry on `E` (`antimatroid_iff_compl_convexGeometry`);
  a convex geometry is a family on `E` whose complements are a rooted
  antimatroid with `E` as a member
  (`convexGeometry_iff_compl_antimatroid`); a nonempty family is an
  antimatroid exactly when its complements in its carrier form a
  convex geometry (`antimatroid_iff_compl_carrier`). Rootedness is
  derived, not assumed, by `FloorFamily.Accessible.rooted` (imported,
  not owned here): an accessible family with a member is rooted;
* the closure form, over `Finset.univ` as the ground set, the ground
  set of `FloorFamily.close`: for an intersection-closed family with
  `univ` as a member, one-element extension is the anti-exchange axiom
  of its closure (`extension_iff_antiExchange`), so the family is a
  convex geometry exactly when `∅` is a member and its closure is
  anti-exchange (`convexGeometry_iff_antiExchange`);
* the closure form of the duality, with complements taken in
  `Finset.univ`: a rooted union-closed family is
  accessible exactly when the closure of its complements is
  anti-exchange (`accessible_iff_antiExchange_compl_close`), and a
  rooted family is an antimatroid exactly when it is union-closed with
  that closure anti-exchange (`antimatroid_iff_antiExchange_compl_close`);
* the poset case: the complements of the ideals of a relation are the
  ideals of the reversed relation, the up-sets (`compl_ideals`); under
  a preorder their closure is the up-closure
  (`close_dual_ideals_eq_upClosure`); under a partial order the
  up-closure is anti-exchange (`upClosure_antiExchange`), a corollary
  of `ideals_accessible` and the theorem above;
* the decided rows on three atoms: the non-poset antimatroid `three`
  of `CanonicalWords` (`three_row`), the uniform matroid `U(2,3)`,
  whose closure has exchange and not anti-exchange and whose
  complements are not accessible (`matroid_row`), and a chain
  (`chain_row`).

Citations. Björner and Ziegler, Introduction to greedoids, in White
(ed.), Matroid Applications, CUP 1992: Definition 8.7.1 and
Proposition 8.7.2, (i) iff (iii), p. 320, is
`extension_iff_antiExchange` (their anti-exchange quantifies over every
set, as here; their convex geometry does not require the empty set
closed, so `convexGeometry_iff_antiExchange` adds that clause);
Proposition 8.7.3, p. 322, is `antimatroid_iff_compl_convexGeometry`,
with `E` a member exactly when the empty set is closed; Example (1),
p. 321, is the partial-order case; the preorder identities are ours.
Origin: P. H. Edelman and R. E. Jamison, The theory of convex
geometries, Geom. Dedicata 19 (1985), 247-270, Theorem 2.1, p. 249
(anti-exchange over closed sets), and Section 3, Example V, p. 257 (the
duality, unnumbered); P. H. Edelman, Meet-distributive lattices and the
anti-exchange closure, Algebra Universalis 10 (1980), 290-299,
Example 1, p. 292 (the partial-order case); both read from an
author-deposited facsimile. Korte, Lovász and Schrader, Greedoids
(Springer, 1991), Ch. III: section not opened. Every statement above
is mechanized here; the citations locate the literature only.

Non-claims. Every family is finite and explicit. The closure form
uses `Finset.univ` as the ground set because `FloorFamily.close`
needs `univ` as a member; a closure relative to a proper ground set
`E` is not defined here and is a later slice if a consumer needs it. Meet-distributivity of the closed-set
lattice, the shelling and path characterizations, and the convex
dimension are not mechanized. No carrier of the trace machine is
classified here; `minerva/src/metis/tests/history/convex_audit.rs` is the
bounded audit at carrier size.
-/

namespace Minerva.Order.ConvexGeometry

open MinervaOrder.FloorFamily

variable {α : Type*} [DecidableEq α]

/-! ## Complements in a ground set -/

/-- Every member is a subset of the ground set. -/
def Within (E : Finset α) (C : Family α) : Prop := ∀ X ∈ C, X ⊆ E

instance (E : Finset α) (C : Family α) : Decidable (Within E C) :=
  inferInstanceAs (Decidable (∀ X ∈ C, X ⊆ E))

/-- The complements in `E` of the members. -/
def compl (E : Finset α) (C : Family α) : Family α := C.image (E \ ·)

theorem mem_compl {E X : Finset α} {C : Family α} :
    X ∈ compl E C ↔ ∃ Y ∈ C, E \ Y = X := by
  simp [compl]

theorem compl_within (E : Finset α) (C : Family α) : Within E (compl E C) := by
  intro X hX
  obtain ⟨Y, -, rfl⟩ := mem_compl.mp hX
  exact Finset.sdiff_subset

theorem sdiff_mem_compl {E X : Finset α} {C : Family α} (h : X ∈ C) : E \ X ∈ compl E C :=
  mem_compl.mpr ⟨X, h, rfl⟩

/-- On a family on `E`, a subset of `E` has its complement as a
complement member exactly when it is a member. -/
theorem sdiff_mem_compl_iff {E X : Finset α} {C : Family α} (hC : Within E C)
    (hX : X ⊆ E) : E \ X ∈ compl E C ↔ X ∈ C := by
  refine ⟨fun h => ?_, sdiff_mem_compl⟩
  obtain ⟨Y, hY, hYX⟩ := mem_compl.mp h
  have h' := congrArg (E \ ·) hYX
  rw [Finset.sdiff_sdiff_eq_self (hC Y hY), Finset.sdiff_sdiff_eq_self hX] at h'
  exact h' ▸ hY

/-- **Complementation is an involution** on the families on `E`. -/
theorem compl_compl {E : Finset α} {C : Family α} (hC : Within E C) :
    compl E (compl E C) = C := by
  ext X
  constructor
  · intro h
    obtain ⟨Y, hY, rfl⟩ := mem_compl.mp h
    obtain ⟨Z, hZ, rfl⟩ := mem_compl.mp hY
    rwa [Finset.sdiff_sdiff_eq_self (hC Z hZ)]
  · intro h
    exact mem_compl.mpr ⟨E \ X, sdiff_mem_compl h, Finset.sdiff_sdiff_eq_self (hC X h)⟩

/-! ## Convex geometries -/

/-- Every member other than `E` grows by one element of `E` to a
member. -/
def Extension (E : Finset α) (K : Family α) : Prop :=
  ∀ X ∈ K, X ≠ E → ∃ x ∈ E \ X, insert x X ∈ K

instance (E : Finset α) (K : Family α) : Decidable (Extension E K) :=
  inferInstanceAs (Decidable (∀ X ∈ K, X ≠ E → ∃ x ∈ E \ X, insert x X ∈ K))

/-- A convex geometry on `E`: `E` and `∅` are members, the family is
closed under intersection, and every member other than `E` has a
one-element extension. `∅ ∈ K` is an axiom: `{{a}, {a, b}}` satisfies
the other three clauses on `{a, b}`. `E ∈ K` is redundant given
`∅ ∈ K` and `Extension`, since extension from `∅` reaches `E`; the
clause is kept for the reading. Containment in `E` is derived
(`within_of_extension`). -/
def IsConvexGeometry (E : Finset α) (K : Family α) : Prop :=
  E ∈ K ∧ ∅ ∈ K ∧ InterClosed K ∧ Extension E K

instance (E : Finset α) (K : Family α) : Decidable (IsConvexGeometry E K) :=
  inferInstanceAs (Decidable (E ∈ K ∧ ∅ ∈ K ∧ InterClosed K ∧ Extension E K))

/-- One-element extension keeps every member inside `E`: a member
outside `E` would extend forever. -/
theorem within_of_extension {E : Finset α} {K : Family α} (h : Extension E K) :
    Within E K := by
  suffices ∀ n, ∀ X ∈ K, (E \ X).card = n → X ⊆ E from fun X hX => this _ X hX rfl
  intro n
  induction n with
  | zero =>
    intro X hX hc
    by_cases hXE : X = E
    · exact hXE.le
    · obtain ⟨x, hx, -⟩ := h X hX hXE
      rw [Finset.card_eq_zero.mp hc] at hx
      exact absurd hx (Finset.notMem_empty x)
  | succ n ih =>
    intro X hX hc
    by_cases hXE : X = E
    · exact hXE.le
    · obtain ⟨x, hx, hxK⟩ := h X hX hXE
      have hcard : (E \ insert x X).card = n := by
        rw [Finset.sdiff_insert, Finset.card_erase_of_mem hx, hc]
        omega
      exact (Finset.subset_insert x X).trans (ih _ hxK hcard)

/-! ## The clause dictionary -/

theorem ground_mem_compl_iff {E : Finset α} {C : Family α} (hC : Within E C) :
    E ∈ compl E C ↔ Rooted C := by
  have h := sdiff_mem_compl_iff hC (Finset.empty_subset E)
  rwa [Finset.sdiff_empty] at h

theorem empty_mem_compl_iff {E : Finset α} {C : Family α} (hC : Within E C) :
    ∅ ∈ compl E C ↔ E ∈ C := by
  have h := sdiff_mem_compl_iff hC (subset_refl E)
  rwa [Finset.sdiff_self] at h

theorem interClosed_compl_iff {E : Finset α} {C : Family α} (hC : Within E C) :
    InterClosed (compl E C) ↔ UnionClosed C := by
  constructor
  · intro hi X hX Y hY
    have h := hi _ (sdiff_mem_compl (E := E) hX) _ (sdiff_mem_compl (E := E) hY)
    rw [← Finset.sdiff_union_distrib] at h
    exact (sdiff_mem_compl_iff hC (Finset.union_subset (hC X hX) (hC Y hY))).mp h
  · intro hu X' hX' Y' hY'
    obtain ⟨X, hX, rfl⟩ := mem_compl.mp hX'
    obtain ⟨Y, hY, rfl⟩ := mem_compl.mp hY'
    rw [← Finset.sdiff_union_distrib]
    exact sdiff_mem_compl (hu X hX Y hY)

theorem insert_sdiff_eq_sdiff_erase {E X : Finset α} {x : α} (hXE : X ⊆ E) (hx : x ∈ X) :
    insert x (E \ X) = E \ X.erase x := by
  ext a
  by_cases h : a = x
  · subst h
    simp [hXE hx]
  · simp [h]

/-- **One-element extension of the complements is accessibility.** -/
theorem extension_compl_iff {E : Finset α} {C : Family α} (hC : Within E C) :
    Extension E (compl E C) ↔ Accessible C := by
  constructor
  · intro hx X hX hne
    have hXE := hC X hX
    have hne' : E \ X ≠ E := by
      intro h
      have h' := Finset.sdiff_sdiff_eq_self hXE
      rw [h, Finset.sdiff_self] at h'
      exact hne h'.symm
    obtain ⟨e, he, heK⟩ := hx _ (sdiff_mem_compl hX) hne'
    rw [Finset.sdiff_sdiff_eq_self hXE] at he
    rw [insert_sdiff_eq_sdiff_erase hXE he] at heK
    exact ⟨e, he, (sdiff_mem_compl_iff hC ((Finset.erase_subset e X).trans hXE)).mp heK⟩
  · intro ha X' hX' hne
    obtain ⟨X, hX, rfl⟩ := mem_compl.mp hX'
    have hXE := hC X hX
    have hXne : X ≠ ∅ := by
      rintro rfl
      exact hne (Finset.sdiff_empty)
    obtain ⟨e, he, heC⟩ := ha X hX hXne
    refine ⟨e, ?_, ?_⟩
    · rwa [Finset.sdiff_sdiff_eq_self hXE]
    · rw [insert_sdiff_eq_sdiff_erase hXE he]
      exact sdiff_mem_compl heC

/-! ## The family cryptomorphism -/

/-- **The complements of an antimatroid form a convex geometry**, and
conversely. Over a family on `E`: `E ∈ C` matches `∅` in the
complements, union closure matches intersection closure,
accessibility matches extension, and rootedness, derived from
accessibility, matches `E` in the complements. -/
theorem antimatroid_iff_compl_convexGeometry {E : Finset α} {C : Family α}
    (hC : Within E C) : (E ∈ C ∧ Antimatroid C) ↔ IsConvexGeometry E (compl E C) := by
  constructor
  · rintro ⟨hE, ha, hu⟩
    exact ⟨(ground_mem_compl_iff hC).mpr (ha.rooted ⟨E, hE⟩),
      (empty_mem_compl_iff hC).mpr hE, (interClosed_compl_iff hC).mpr hu,
      (extension_compl_iff hC).mpr ha⟩
  · rintro ⟨-, h0, hi, hx⟩
    exact ⟨(empty_mem_compl_iff hC).mp h0, (extension_compl_iff hC).mp hx,
      (interClosed_compl_iff hC).mp hi⟩

/-- **The complements of a convex geometry form an antimatroid** with
`E` as a member. -/
theorem convexGeometry_iff_compl_antimatroid {E : Finset α} {K : Family α} :
    IsConvexGeometry E K ↔ Within E K ∧ E ∈ compl E K ∧ Antimatroid (compl E K) := by
  constructor
  · intro h
    have hK := within_of_extension h.2.2.2
    refine ⟨hK, (antimatroid_iff_compl_convexGeometry (compl_within E K)).mpr ?_⟩
    rwa [compl_compl hK]
  · rintro ⟨hK, h⟩
    have h' := (antimatroid_iff_compl_convexGeometry (compl_within E K)).mp h
    rwa [compl_compl hK] at h'

/-- A nonempty family is an antimatroid exactly when its complements
in its carrier form a convex geometry. -/
theorem antimatroid_iff_compl_carrier {C : Family α} (hne : C.Nonempty) :
    Antimatroid C ↔ IsConvexGeometry (carrier C) (compl (carrier C) C) := by
  have hC : Within (carrier C) C := fun X hX => Finset.le_sup (f := id) hX
  rw [← antimatroid_iff_compl_convexGeometry hC]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  obtain ⟨g, hg, hall⟩ := hasGreatest_of_unionClosed h.2 hne
  have hcg : carrier C = g := le_antisymm (Finset.sup_le fun x hx => hall x hx) (hC g hg)
  rwa [hcg]

/-! ## The closure form

Over `Finset.univ` as the ground set, the ground set of
`FloorFamily.close`. -/

section Closure

variable [Fintype α]

/-- The anti-exchange axiom: two points outside a closed hull do not
each lie in the hull of the other added. -/
def AntiExchange (τ : Finset α → Finset α) : Prop :=
  ∀ A y z, y ∉ τ A → z ∉ τ A → y ≠ z → z ∈ τ (insert y A) → y ∉ τ (insert z A)

instance (τ : Finset α → Finset α) : Decidable (AntiExchange τ) :=
  inferInstanceAs (Decidable
    (∀ A y z, y ∉ τ A → z ∉ τ A → y ≠ z → z ∈ τ (insert y A) → y ∉ τ (insert z A)))

/-- The exchange axiom of a matroid closure. -/
def Exchange (τ : Finset α → Finset α) : Prop :=
  ∀ A y z, z ∉ τ A → z ∈ τ (insert y A) → y ∈ τ (insert z A)

instance (τ : Finset α → Finset α) : Decidable (Exchange τ) :=
  inferInstanceAs (Decidable (∀ A y z, z ∉ τ A → z ∈ τ (insert y A) → y ∈ τ (insert z A)))

theorem close_idem {K : Family α} (hK : Finset.univ ∈ K) (hi : InterClosed K)
    (J : Finset α) : close K hK (close K hK J) = close K hK J :=
  (close_eq_iff hK hi _).mpr (close_mem hK hi J)

theorem close_insert_close {K : Family α} (hK : Finset.univ ∈ K) (hi : InterClosed K)
    (A : Finset α) (y : α) : close K hK (insert y (close K hK A)) = close K hK (insert y A) := by
  apply le_antisymm
  · refine close_le K hK (Finset.insert_subset (subset_close K hK _ (Finset.mem_insert_self y A))
      ?_) (close_mem hK hi _)
    exact close_mono K hK (Finset.subset_insert y A)
  · exact close_mono K hK (Finset.insert_subset_insert y (subset_close K hK A))

/-- Under one-element extension no closed set has two outside points
each in the hull of the other added. Descending induction on the
complement: the extension point either closes one of the two hulls or
gives a larger closed set with the same defect. -/
theorem not_swap_of_extension {K : Family α} (hK : Finset.univ ∈ K) (hi : InterClosed K)
    (hx : Extension Finset.univ K) {X : Finset α} (hX : X ∈ K) {y z : α} (hy : y ∉ X)
    (hz : z ∉ X) (hyz : y ≠ z) (hzy : z ∈ close K hK (insert y X))
    (hyz' : y ∈ close K hK (insert z X)) : False := by
  suffices ∀ n, ∀ X ∈ K, (Finset.univ \ X).card = n → y ∉ X → z ∉ X →
      z ∈ close K hK (insert y X) → y ∈ close K hK (insert z X) → False from
    this _ X hX rfl hy hz hzy hyz'
  intro n
  induction n with
  | zero =>
    intro X _ hc hy _ _ _
    have hmem : y ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
    rw [Finset.card_eq_zero.mp hc] at hmem
    exact Finset.notMem_empty y hmem
  | succ n ih =>
    intro X hX hc hy hz hzy hyz'
    have hne : X ≠ Finset.univ := fun h => hy (h ▸ Finset.mem_univ y)
    obtain ⟨x, hxX, hxK⟩ := hx X hX hne
    have hxX' : x ∉ X := (Finset.mem_sdiff.mp hxX).2
    by_cases hxy : x = y
    · subst hxy
      rw [(close_eq_iff hK hi _).mpr hxK, Finset.mem_insert] at hzy
      rcases hzy with h | h
      · exact hyz h.symm
      · exact hz h
    by_cases hxz : x = z
    · subst hxz
      rw [(close_eq_iff hK hi _).mpr hxK, Finset.mem_insert] at hyz'
      rcases hyz' with h | h
      · exact hyz h
      · exact hy h
    have hcard : (Finset.univ \ insert x X).card = n := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem hxX, hc]
      omega
    refine ih _ hxK hcard ?_ ?_ ?_ ?_
    · rw [Finset.mem_insert]
      rintro (h | h)
      · exact hxy h.symm
      · exact hy h
    · rw [Finset.mem_insert]
      rintro (h | h)
      · exact hxz h.symm
      · exact hz h
    · exact close_mono K hK (Finset.insert_subset_insert y (Finset.subset_insert x X)) hzy
    · exact close_mono K hK (Finset.insert_subset_insert z (Finset.subset_insert x X)) hyz'

/-- **One-element extension is the anti-exchange axiom of the
closure.** -/
theorem extension_iff_antiExchange {K : Family α} (hK : Finset.univ ∈ K)
    (hi : InterClosed K) : Extension Finset.univ K ↔ AntiExchange (close K hK) := by
  constructor
  · intro hx A y z hy hz hyz hzy hyz'
    have hX := close_mem hK hi A
    rw [← close_insert_close hK hi] at hzy hyz'
    exact not_swap_of_extension hK hi hx hX hy hz hyz hzy hyz'
  · intro hae X hX hne
    have hS : (Finset.univ \ X).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset,
        Finset.univ_subset_iff]
      exact hne
    obtain ⟨x, hxS, hmin⟩ := Finset.exists_min_image (Finset.univ \ X)
      (fun x => (close K hK (insert x X)).card) hS
    refine ⟨x, hxS, ?_⟩
    by_contra hnot
    have hxX : x ∉ X := (Finset.mem_sdiff.mp hxS).2
    have hcX : close K hK X = X := (close_eq_iff hK hi X).mpr hX
    have hss : insert x X ⊂ close K hK (insert x X) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_close K hK _, fun h => hnot ?_⟩
      rw [h]
      exact close_mem hK hi _
    obtain ⟨z, hzc, hzn⟩ := Finset.exists_of_ssubset hss
    rw [Finset.mem_insert, not_or] at hzn
    have hxn := hae X x z (by rwa [hcX]) (by rw [hcX]; exact hzn.2) (Ne.symm hzn.1) hzc
    have hle : close K hK (insert z X) ⊆ close K hK (insert x X) :=
      close_le K hK (Finset.insert_subset hzc
        ((Finset.subset_insert x X).trans (subset_close K hK _))) (close_mem hK hi _)
    have hlt : close K hK (insert z X) ⊂ close K hK (insert x X) :=
      (Finset.ssubset_iff_of_subset hle).mpr
        ⟨x, subset_close K hK _ (Finset.mem_insert_self x X), hxn⟩
    have h1 := Finset.card_lt_card hlt
    have h2 := hmin z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzn.2⟩)
    omega

/-- **A closure system is a convex geometry exactly when `∅` is closed
and its closure is anti-exchange.** -/
theorem convexGeometry_iff_antiExchange {K : Family α} (hK : Finset.univ ∈ K)
    (hi : InterClosed K) :
    IsConvexGeometry Finset.univ K ↔ ∅ ∈ K ∧ AntiExchange (close K hK) := by
  rw [← extension_iff_antiExchange hK hi]
  exact ⟨fun h => ⟨h.2.1, h.2.2.2⟩, fun h => ⟨hK, h.1, hi, h.2⟩⟩

theorem univ_mem_compl {C : Family α} (hr : Rooted C) : Finset.univ ∈ compl Finset.univ C := by
  have h := sdiff_mem_compl (E := Finset.univ) hr
  rwa [Finset.sdiff_empty] at h

/-- **The duality, closure form.** A rooted union-closed family is
accessible exactly when the closure of its complements in
`Finset.univ` is anti-exchange. Björner and Ziegler 1992,
Propositions 8.7.2 and 8.7.3, pp. 320 and 322, composed. -/
theorem accessible_iff_antiExchange_compl_close {C : Family α} (hr : Rooted C)
    (hu : UnionClosed C) :
    Accessible C ↔ AntiExchange (close (compl Finset.univ C) (univ_mem_compl hr)) := by
  have hC : Within Finset.univ C := fun X _ => Finset.subset_univ X
  rw [← extension_compl_iff hC]
  exact extension_iff_antiExchange _ ((interClosed_compl_iff hC).mpr hu)

/-- **The antimatroid, closure form.** A rooted family is an
antimatroid exactly when it is union-closed and the closure of its
complements in `Finset.univ` is anti-exchange. -/
theorem antimatroid_iff_antiExchange_compl_close {C : Family α} (hr : Rooted C) :
    Antimatroid C ↔
      UnionClosed C ∧ AntiExchange (close (compl Finset.univ C) (univ_mem_compl hr)) :=
  ⟨fun h => ⟨h.2, (accessible_iff_antiExchange_compl_close hr h.2).mp h.1⟩,
    fun h => ⟨(accessible_iff_antiExchange_compl_close hr h.1).mpr h.2, h.1⟩⟩

end Closure

/-! ## The poset case -/

/-- The reversed relation. -/
def dual (r : α → α → Prop) : α → α → Prop := fun a b => r b a

instance (r : α → α → Prop) [DecidableRel r] : DecidableRel (dual r) :=
  fun a b => inferInstanceAs (Decidable (r b a))

/-- **The complements of the ideals are the up-sets**: the ideals of
the reversed relation, over any relation. -/
theorem compl_ideals (r : α → α → Prop) [DecidableRel r] (E : Finset α) :
    compl E (ideals r E) = ideals (dual r) E := by
  ext X
  constructor
  · intro h
    obtain ⟨J, hJ, rfl⟩ := mem_compl.mp h
    rw [mem_ideals] at hJ ⊢
    refine ⟨Finset.sdiff_subset, fun e he d hd hde => Finset.mem_sdiff.mpr ⟨hd, fun hdJ => ?_⟩⟩
    exact (Finset.mem_sdiff.mp he).2 (hJ.2 d hdJ e (Finset.mem_sdiff.mp he).1 hde)
  · intro h
    rw [mem_ideals] at h
    have hJ : E \ X ∈ ideals r E := by
      refine mem_ideals.mpr ⟨Finset.sdiff_subset, fun e he d hd hde => ?_⟩
      refine Finset.mem_sdiff.mpr ⟨hd, fun hdX => ?_⟩
      exact (Finset.mem_sdiff.mp he).2 (h.2 d hdX e (Finset.mem_sdiff.mp he).1 hde)
    exact mem_compl.mpr ⟨E \ X, hJ, Finset.sdiff_sdiff_eq_self h.1⟩

theorem univ_mem_ideals [Fintype α] (r : α → α → Prop) [DecidableRel r] :
    Finset.univ ∈ ideals r Finset.univ :=
  mem_ideals.mpr ⟨subset_refl _, fun _ _ d _ _ => Finset.mem_univ d⟩

theorem close_congr [Fintype α] {F G : Family α} (hFG : F = G) (hF : Finset.univ ∈ F)
    (hG : Finset.univ ∈ G) : close F hF = close G hG := by
  subst hFG
  rfl

section Poset

variable [Fintype α]

/-- The up-closure: every element above an element of the set. -/
def upClosure [Preorder α] [DecidableLE α] (J : Finset α) : Finset α :=
  Finset.univ.filter fun e => ∃ d ∈ J, d ≤ e

/-- **The closure of the up-sets is the up-closure.** -/
theorem close_dual_ideals_eq_upClosure [Preorder α] [DecidableLE α] (J : Finset α) :
    close (ideals (dual (· ≤ ·)) Finset.univ) (univ_mem_ideals _) J = upClosure J := by
  apply le_antisymm
  · refine close_le _ _ (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ d, d, hd, le_rfl⟩)
      (mem_ideals.mpr ⟨Finset.subset_univ _, fun e he d _ hde => ?_⟩)
    obtain ⟨-, c, hc, hce⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, c, hc, hce.trans hde⟩
  · intro e he
    obtain ⟨-, d, hd, hde⟩ := Finset.mem_filter.mp he
    have hmem := close_mem (univ_mem_ideals (dual (α := α) (· ≤ ·)))
      (ideals_interClosed _ _) J
    exact (mem_ideals.mp hmem).2 d (subset_close _ _ J hd) e (Finset.mem_univ e) hde

/-- **The up-closure of a partial order is anti-exchange**: a
corollary of `ideals_accessible` and
`accessible_iff_antiExchange_compl_close`. -/
theorem upClosure_antiExchange [PartialOrder α] [DecidableLE α] :
    AntiExchange (upClosure (α := α)) := by
  have h := (accessible_iff_antiExchange_compl_close
    (ideals_rooted (α := α) (· ≤ ·) Finset.univ) (ideals_unionClosed _ _)).mp
    (ideals_accessible Finset.univ)
  rwa [close_congr (compl_ideals _ _) _ (univ_mem_ideals _),
    funext close_dual_ideals_eq_upClosure] at h

end Poset

/-! ## Decided rows on three atoms -/

/-- The non-poset antimatroid `three` of `CanonicalWords`: every
subset of `Fin 3` but `{1}`. -/
def threeFamily : Family (Fin 3) :=
  Finset.univ.powerset.filter MinervaOrder.CanonicalWords.three.Feasible

theorem threeFamily_rooted : Rooted threeFamily := by
  decide

/-- **`three` is dual to a convex geometry** with an anti-exchange
closure, and it is not a poset family: it is not closed under
intersection, so it is not the ideal family of its canonical
relation (`closed_iff_eq_ideals`). -/
theorem three_row :
    Antimatroid threeFamily ∧ IsConvexGeometry Finset.univ (compl Finset.univ threeFamily) ∧
      AntiExchange (close (compl Finset.univ threeFamily) (univ_mem_compl threeFamily_rooted)) ∧
      ¬InterClosed threeFamily ∧
      threeFamily ≠ ideals (canon threeFamily) (carrier threeFamily) := by
  have ha : Antimatroid threeFamily := by decide
  have hni : ¬InterClosed threeFamily := by decide
  refine ⟨ha, ?_, (antimatroid_iff_antiExchange_compl_close threeFamily_rooted).mp ha |>.2,
    hni, fun h => hni ((closed_iff_eq_ideals threeFamily).mpr h).2.2⟩
  exact (antimatroid_iff_compl_convexGeometry fun X _ => Finset.subset_univ X).mp
    ⟨by decide, ha⟩

/-- The closed sets of the uniform matroid `U(2,3)`: the sets of size
other than two. -/
def uniformFamily : Family (Fin 3) :=
  Finset.univ.powerset.filter fun X => X.card ≠ 2

theorem uniformFamily_univ : Finset.univ ∈ uniformFamily := by
  decide

/-- **The matroid row.** `U(2,3)` is a closure system with `∅` closed
whose closure has exchange and not anti-exchange; its complements are
not accessible, and it is not a convex geometry. -/
theorem matroid_row :
    InterClosed uniformFamily ∧ ∅ ∈ uniformFamily ∧
      Exchange (close uniformFamily uniformFamily_univ) ∧
      ¬AntiExchange (close uniformFamily uniformFamily_univ) ∧
      ¬Accessible (compl Finset.univ uniformFamily) ∧
      ¬IsConvexGeometry Finset.univ uniformFamily := by
  decide

/-- A chain of ideals on three atoms. -/
def chainFamily : Family (Fin 3) := {∅, {0}, {0, 1}, Finset.univ}

theorem chainFamily_rooted : Rooted chainFamily := by
  decide

/-- Every two members are comparable. -/
def Nested (K : Family α) : Prop := ∀ x ∈ K, ∀ y ∈ K, x ⊆ y ∨ y ⊆ x

instance (K : Family α) : Decidable (Nested K) :=
  inferInstanceAs (Decidable (∀ x ∈ K, ∀ y ∈ K, x ⊆ y ∨ y ⊆ x))

/-- **The chain row.** A chain antimatroid has a chain of complements,
a convex geometry with an anti-exchange closure. -/
theorem chain_row :
    Antimatroid chainFamily ∧ Nested (compl Finset.univ chainFamily) ∧
      compl Finset.univ chainFamily = {Finset.univ, {1, 2}, {2}, ∅} ∧
      IsConvexGeometry Finset.univ (compl Finset.univ chainFamily) ∧
      AntiExchange (close (compl Finset.univ chainFamily) (univ_mem_compl chainFamily_rooted)) := by
  decide

end Minerva.Order.ConvexGeometry

/-! ## Axiom guards -/

/-- info: 'Minerva.Order.ConvexGeometry.mem_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.mem_compl

/-- info: 'Minerva.Order.ConvexGeometry.compl_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.compl_within

/-- info: 'Minerva.Order.ConvexGeometry.sdiff_mem_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.sdiff_mem_compl

/-- info: 'Minerva.Order.ConvexGeometry.sdiff_mem_compl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.sdiff_mem_compl_iff

/-- info: 'Minerva.Order.ConvexGeometry.compl_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.compl_compl

/-- info: 'Minerva.Order.ConvexGeometry.within_of_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.within_of_extension

/-- info: 'Minerva.Order.ConvexGeometry.ground_mem_compl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.ground_mem_compl_iff

/-- info: 'Minerva.Order.ConvexGeometry.empty_mem_compl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.empty_mem_compl_iff

/-- info: 'Minerva.Order.ConvexGeometry.interClosed_compl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.interClosed_compl_iff

/-- info: 'Minerva.Order.ConvexGeometry.insert_sdiff_eq_sdiff_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.insert_sdiff_eq_sdiff_erase

/-- info: 'Minerva.Order.ConvexGeometry.extension_compl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.extension_compl_iff

/--
info: 'Minerva.Order.ConvexGeometry.antimatroid_iff_compl_convexGeometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.antimatroid_iff_compl_convexGeometry

/--
info: 'Minerva.Order.ConvexGeometry.convexGeometry_iff_compl_antimatroid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.convexGeometry_iff_compl_antimatroid

/-- info: 'Minerva.Order.ConvexGeometry.antimatroid_iff_compl_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.antimatroid_iff_compl_carrier

/-- info: 'Minerva.Order.ConvexGeometry.close_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.close_idem

/-- info: 'Minerva.Order.ConvexGeometry.close_insert_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.close_insert_close

/-- info: 'Minerva.Order.ConvexGeometry.not_swap_of_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.not_swap_of_extension

/-- info: 'Minerva.Order.ConvexGeometry.extension_iff_antiExchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.extension_iff_antiExchange

/--
info: 'Minerva.Order.ConvexGeometry.convexGeometry_iff_antiExchange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.convexGeometry_iff_antiExchange

/-- info: 'Minerva.Order.ConvexGeometry.univ_mem_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.univ_mem_compl

/--
info: 'Minerva.Order.ConvexGeometry.accessible_iff_antiExchange_compl_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.accessible_iff_antiExchange_compl_close

/--
info: 'Minerva.Order.ConvexGeometry.antimatroid_iff_antiExchange_compl_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.antimatroid_iff_antiExchange_compl_close

/-- info: 'Minerva.Order.ConvexGeometry.compl_ideals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.compl_ideals

/-- info: 'Minerva.Order.ConvexGeometry.univ_mem_ideals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.univ_mem_ideals

/-- info: 'Minerva.Order.ConvexGeometry.close_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.close_congr

/-- info: 'Minerva.Order.ConvexGeometry.close_dual_ideals_eq_upClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.close_dual_ideals_eq_upClosure

/-- info: 'Minerva.Order.ConvexGeometry.upClosure_antiExchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.upClosure_antiExchange

/-- info: 'Minerva.Order.ConvexGeometry.threeFamily_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.threeFamily_rooted

/-- info: 'Minerva.Order.ConvexGeometry.three_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.three_row

/-- info: 'Minerva.Order.ConvexGeometry.uniformFamily_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.uniformFamily_univ

/-- info: 'Minerva.Order.ConvexGeometry.matroid_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.matroid_row

/-- info: 'Minerva.Order.ConvexGeometry.chainFamily_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.chainFamily_rooted

/-- info: 'Minerva.Order.ConvexGeometry.chain_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ConvexGeometry.chain_row

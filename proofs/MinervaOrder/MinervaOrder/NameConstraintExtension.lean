import MinervaOrder.NameConstraints

/-!
# Extending retained name knowledge

Every refinement of a restriction lifts to a full refinement. Equality paths
normalize to an old equality or one retained equality between old aliases.
Distinctions then saturate under that equivalence without collapsing endpoints.
-/

namespace MinervaOrder.NameConstraints.World

universe u v

variable {N : Type u} {M : Type v}

@[ext]
theorem ext {W V : World N}
    (same : ∀ a b, W.same a b ↔ V.same a b)
    (apart : ∀ a b, W.apart a b ↔ V.apart a b) : W = V := by
  have hs : W.same = V.same := funext fun a => funext fun b => propext (same a b)
  have ha : W.apart = V.apart := funext fun a => funext fun b => propext (apart a b)
  cases W
  cases V
  cases hs
  cases ha
  rfl

namespace Extension

variable (W : World M) (V : World N) (f : N → M)

private def Same (x y : M) : Prop :=
  W.same x y ∨ ∃ a b, W.same x (f a) ∧ V.same a b ∧ W.same (f b) y

private theorem same_refl (x : M) : Same W V f x x := .inl (W.equivalence.refl x)

private theorem same_symm {x y : M} : Same W V f x y → Same W V f y x := by
  rintro (h | ⟨a, b, hx, hab, hy⟩)
  · exact .inl (W.equivalence.symm h)
  · exact .inr ⟨b, a, W.equivalence.symm hy, V.equivalence.symm hab,
      W.equivalence.symm hx⟩

private theorem same_trans (h : (W.pullback f).Refines V) {x y z : M}
    (hxy : Same W V f x y) (hyz : Same W V f y z) : Same W V f x z := by
  rcases hxy with hxy | ⟨a, b, hx, hab, hy⟩
  · rcases hyz with hyz | ⟨a, b, hy, hab, hz⟩
    · exact .inl (W.equivalence.trans hxy hyz)
    · exact .inr ⟨a, b, W.equivalence.trans hxy hy, hab, hz⟩
  · rcases hyz with hyz | ⟨c, d, hy', hcd, hz⟩
    · exact .inr ⟨a, b, hx, hab, W.equivalence.trans hy hyz⟩
    · exact .inr ⟨a, d, hx,
        V.equivalence.trans hab
          (V.equivalence.trans (h.1 (W.equivalence.trans hy hy')) hcd), hz⟩

private theorem same_map_iff (h : (W.pullback f).Refines V) (a b : N) :
    Same W V f (f a) (f b) ↔ V.same a b := by
  constructor
  · rintro (hab | ⟨c, d, hac, hcd, hdb⟩)
    · exact h.1 hab
    · exact V.equivalence.trans (h.1 hac) (V.equivalence.trans hcd (h.1 hdb))
  · intro hab
    exact .inr ⟨a, b, W.equivalence.refl _, hab, W.equivalence.refl _⟩

private theorem old_apart_not_same (h : (W.pullback f).Refines V) {x y : M}
    (apart : W.apart x y) : ¬Same W V f x y := by
  rintro (same | ⟨a, b, hx, hab, hy⟩)
  · exact W.apart_not_same apart same
  · exact V.apart_not_same (h.2 (W.apart_congr hx (W.equivalence.symm hy) apart)) hab

private def Apart (x y : M) : Prop :=
  (∃ a b, W.apart a b ∧ Same W V f a x ∧ Same W V f b y) ∨
  (∃ a b, V.apart a b ∧ Same W V f (f a) x ∧ Same W V f (f b) y)

private theorem apart_symm {x y : M} : Apart W V f x y → Apart W V f y x := by
  rintro (⟨a, b, hab, hx, hy⟩ | ⟨a, b, hab, hx, hy⟩)
  · exact .inl ⟨b, a, W.apart_symm hab, hy, hx⟩
  · exact .inr ⟨b, a, V.apart_symm hab, hy, hx⟩

private theorem apart_irrefl (h : (W.pullback f).Refines V) (x : M) :
    ¬Apart W V f x x := by
  rintro (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩)
  · exact old_apart_not_same W V f h hab
      (same_trans W V f h ha (same_symm W V f hb))
  · exact V.apart_not_same hab ((same_map_iff W V f h a b).mp
      (same_trans W V f h ha (same_symm W V f hb)))

private theorem apart_congr (h : (W.pullback f).Refines V) {x x' y y' : M}
    (hx : Same W V f x x') (hy : Same W V f y y') :
    Apart W V f x y → Apart W V f x' y' := by
  rintro (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩)
  · exact .inl ⟨a, b, hab, same_trans W V f h ha hx, same_trans W V f h hb hy⟩
  · exact .inr ⟨a, b, hab, same_trans W V f h ha hx, same_trans W V f h hb hy⟩

private theorem apart_map_iff (h : (W.pullback f).Refines V) (a b : N) :
    Apart W V f (f a) (f b) ↔ V.apart a b := by
  constructor
  · rintro (⟨x, y, hxy, hx, hy⟩ | ⟨c, d, hcd, hc, hd⟩)
    · have retained_alias : ∀ {x a}, Same W V f x (f a) →
          ∃ c, W.same x (f c) ∧ V.same c a := by
        rintro x a (hx | ⟨c, d, hx, hcd, hd⟩)
        · exact ⟨a, hx, V.equivalence.refl a⟩
        · exact ⟨c, hx, V.equivalence.trans hcd (h.1 hd)⟩
      obtain ⟨c, hxc, hca⟩ := retained_alias hx
      obtain ⟨d, hyd, hdb⟩ := retained_alias hy
      exact V.apart_congr hca hdb (h.2 (W.apart_congr hxc hyd hxy))
    · exact V.apart_congr ((same_map_iff W V f h c a).mp hc)
        ((same_map_iff W V f h d b).mp hd) hcd
  · intro hab
    exact .inr ⟨a, b, hab, same_refl W V f _, same_refl W V f _⟩

end Extension

open Extension

def extend (W : World M) (V : World N) (f : N → M)
    (h : (W.pullback f).Refines V) : World M where
  same := Same W V f
  equivalence := ⟨same_refl W V f, same_symm W V f, same_trans W V f h⟩
  apart := Apart W V f
  apart_symm := Extension.apart_symm W V f
  apart_irrefl := Extension.apart_irrefl W V f h
  apart_congr := Extension.apart_congr W V f h

theorem refines_extend (W : World M) (V : World N) (f : N → M)
    (h : (W.pullback f).Refines V) : W.Refines (W.extend V f h) := by
  refine ⟨fun _ _ hab => Or.inl hab, ?_⟩
  intro a b hab
  exact .inl ⟨a, b, hab, same_refl W V f a, same_refl W V f b⟩

theorem pullback_extend (W : World M) (V : World N) (f : N → M)
    (h : (W.pullback f).Refines V) : (W.extend V f h).pullback f = V :=
  ext (same_map_iff W V f h) (apart_map_iff W V f h)

/-- The lift adds only facts required by the old world and retained refinement. -/
theorem extend_refines {W U : World M} {V : World N} {f : N → M}
    (h : (W.pullback f).Refines V) (old : W.Refines U)
    (retained : V.Refines (U.pullback f)) : (W.extend V f h).Refines U := by
  have same : ∀ {x y}, Same W V f x y → U.same x y := by
    rintro x y (hxy | ⟨a, b, hx, hab, hy⟩)
    · exact old.1 hxy
    · exact U.equivalence.trans (old.1 hx) (U.equivalence.trans (retained.1 hab) (old.1 hy))
  refine ⟨fun _ _ hxy => same hxy, ?_⟩
  rintro x y (⟨a, b, hab, hx, hy⟩ | ⟨a, b, hab, hx, hy⟩)
  · exact U.apart_congr (same hx) (same hy) (old.2 hab)
  · exact U.apart_congr (same hx) (same hy) (retained.2 hab)

theorem exists_refinement_pullback (W : World M) (V : World N) (f : N → M)
    (h : (W.pullback f).Refines V) : ∃ U, W.Refines U ∧ U.pullback f = V :=
  ⟨W.extend V f h, W.refines_extend V f h, W.pullback_extend V f h⟩

end MinervaOrder.NameConstraints.World

/-- info: 'MinervaOrder.NameConstraints.World.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.World.ext

/-- info: 'MinervaOrder.NameConstraints.World.refines_extend' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.World.refines_extend

/-- info: 'MinervaOrder.NameConstraints.World.pullback_extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.World.pullback_extend

/-- info: 'MinervaOrder.NameConstraints.World.extend_refines' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.World.extend_refines

/-- info: 'MinervaOrder.NameConstraints.World.exists_refinement_pullback' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.World.exists_refinement_pullback

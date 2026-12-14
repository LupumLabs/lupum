import Mathlib.Logic.Relation
import Mathlib.Data.List.Basic

/-!
# Positive name constraints

Unidentified names need not be distinct. A world retains both equalities and
explicit distinctions; refinement may add facts but cannot contradict either.
Conjunctions generate least worlds, so positive covers need no totalization.
-/

namespace MinervaOrder.NameConstraints

universe u v

structure World (N : Type u) where
  same : N → N → Prop
  equivalence : Equivalence same
  apart : N → N → Prop
  apart_symm : ∀ {a b}, apart a b → apart b a
  apart_irrefl : ∀ a, ¬apart a a
  apart_congr : ∀ {a a' b b'}, same a a' → same b b' → apart a b → apart a' b'

namespace World

variable {N : Type u} {M : Type v}

def Refines (W V : World N) : Prop :=
  (∀ ⦃a b⦄, W.same a b → V.same a b) ∧ (∀ ⦃a b⦄, W.apart a b → V.apart a b)

theorem refines_refl (W : World N) : W.Refines W := ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem Refines.trans {W V U : World N} (h : W.Refines V) (k : V.Refines U) :
    W.Refines U := ⟨fun _ _ hab => k.1 (h.1 hab), fun _ _ hab => k.2 (h.2 hab)⟩

theorem apart_not_same (W : World N) {a b : N} (h : W.apart a b) : ¬W.same a b := by
  intro hab
  exact W.apart_irrefl a
    (W.apart_congr (W.equivalence.refl a) (W.equivalence.symm hab) h)

def pullback (V : World M) (f : N → M) : World N where
  same a b := V.same (f a) (f b)
  equivalence := ⟨fun a => V.equivalence.refl (f a), V.equivalence.symm,
    V.equivalence.trans⟩
  apart a b := V.apart (f a) (f b)
  apart_symm h := V.apart_symm h
  apart_irrefl a := V.apart_irrefl (f a)
  apart_congr := V.apart_congr

theorem Refines.pullback {W V : World M} (h : W.Refines V) (f : N → M) :
    (W.pullback f).Refines (V.pullback f) :=
  ⟨fun _ _ hab => h.1 hab, fun _ _ hab => h.2 hab⟩

def discrete (N : Type u) : World N where
  same := Eq
  equivalence := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  apart _ _ := False
  apart_symm h := False.elim h
  apart_irrefl _ := id
  apart_congr _ _ := False.elim

def realized (value : N → M) : World N where
  same a b := value a = value b
  equivalence := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  apart a b := value a ≠ value b
  apart_symm h := Ne.symm h
  apart_irrefl _ h := h rfl
  apart_congr ha hb h := by simpa only [← ha, ← hb] using h

def Total (W : World N) : Prop := ∀ a b, W.same a b ∨ W.apart a b

def setoid (W : World N) : Setoid N := ⟨W.same, W.equivalence⟩

theorem realized_total (value : N → M) : (realized value).Total := by
  intro a b
  exact Classical.em (value a = value b)

end World

inductive Atom (N : Type u)
  | equal (left right : N)
  | distinct (left right : N)
  deriving DecidableEq, Repr

namespace Atom

variable {N : Type u} {M : Type v}

def Forces (W : World N) : Atom N → Prop
  | .equal a b => W.same a b
  | .distinct a b => W.apart a b

def map (f : N → M) : Atom N → Atom M
  | .equal a b => .equal (f a) (f b)
  | .distinct a b => .distinct (f a) (f b)

theorem forces_mono {W V : World N} (h : W.Refines V) {a : Atom N}
    (ha : Forces W a) : Forces V a := by
  cases a with
  | equal => exact h.1 ha
  | distinct => exact h.2 ha

theorem forces_map (V : World M) (f : N → M) (a : Atom N) :
    Forces V (a.map f) ↔ Forces (V.pullback f) a := by cases a <;> rfl

end Atom

abbrev Clause (N : Type u) := List (Atom N)
abbrev Guard (N : Type u) := List (Clause N)

namespace Clause

variable {N : Type u} {M : Type v}

def Forces (W : World N) (c : Clause N) : Prop := ∀ a ∈ c, Atom.Forces W a

def Equates (c : Clause N) : N → N → Prop :=
  Relation.EqvGen fun a b => Atom.equal a b ∈ c

def Consistent (c : Clause N) : Prop :=
  ∀ a b, Atom.distinct a b ∈ c → ¬Equates c a b

def Separates (c : Clause N) (a b : N) : Prop :=
  ∃ x y, Atom.distinct x y ∈ c ∧
    ((Equates c x a ∧ Equates c y b) ∨ (Equates c x b ∧ Equates c y a))

theorem equates_sound {W : World N} {c : Clause N} (hc : Forces W c)
    {a b : N} (h : Equates c a b) : W.same a b := by
  induction h with
  | rel a b h => exact hc (.equal a b) h
  | refl a => exact W.equivalence.refl a
  | symm _ _ _ ih => exact W.equivalence.symm ih
  | trans _ _ _ _ _ ih ik => exact W.equivalence.trans ih ik

theorem consistent_of_forces {W : World N} {c : Clause N} (hc : Forces W c) :
    Consistent c := by
  intro a b hab he
  exact W.apart_not_same (hc (.distinct a b) hab) (equates_sound hc he)

def least (c : Clause N) (valid : Consistent c) : World N where
  same := Equates c
  equivalence := Relation.EqvGen.is_equivalence _
  apart := Separates c
  apart_symm := by
    rintro a b ⟨x, y, hxy, h⟩
    exact ⟨x, y, hxy, h.symm⟩
  apart_irrefl := by
    rintro a ⟨x, y, hxy, h | h⟩ <;>
      exact valid x y hxy (.trans _ _ _ h.1 (.symm _ _ h.2))
  apart_congr := by
    rintro a a' b b' ha hb ⟨x, y, hxy, h | h⟩
    · exact ⟨x, y, hxy, Or.inl ⟨.trans _ _ _ h.1 ha, .trans _ _ _ h.2 hb⟩⟩
    · exact ⟨x, y, hxy, Or.inr ⟨.trans _ _ _ h.1 hb, .trans _ _ _ h.2 ha⟩⟩

theorem forces_least (c : Clause N) (valid : Consistent c) : Forces (least c valid) c := by
  intro a ha
  cases a with
  | equal x y => exact Relation.EqvGen.rel _ _ ha
  | distinct x y => exact ⟨x, y, ha, Or.inl ⟨.refl _, .refl _⟩⟩

theorem least_refines {W : World N} {c : Clause N} (valid : Consistent c)
    (hc : Forces W c) : (least c valid).Refines W := by
  refine ⟨fun _ _ h => equates_sound hc h, ?_⟩
  rintro a b ⟨x, y, hxy, h | h⟩
  · exact W.apart_congr (equates_sound hc h.1) (equates_sound hc h.2)
      (hc (.distinct x y) hxy)
  · exact W.apart_symm (W.apart_congr (equates_sound hc h.1)
      (equates_sound hc h.2) (hc (.distinct x y) hxy))

theorem forces_mono {W V : World N} (h : W.Refines V) {c : Clause N}
    (hc : Forces W c) : Forces V c := fun a ha => Atom.forces_mono h (hc a ha)

theorem satisfiable_iff (c : Clause N) : (∃ W, Forces W c) ↔ Consistent c :=
  ⟨fun ⟨_, h⟩ => consistent_of_forces h, fun h => ⟨least c h, forces_least c h⟩⟩

theorem forces_map (V : World M) (f : N → M) (c : Clause N) :
    Forces V (c.map (Atom.map f)) ↔ Forces (V.pullback f) c := by
  simp only [Forces, List.forall_mem_map, Atom.forces_map]

end Clause

namespace Guard

variable {N : Type u} {M : Type v}

def Forces (W : World N) (g : Guard N) : Prop := ∃ c ∈ g, Clause.Forces W c

def Covers (source target : Guard N) : Prop :=
  ∀ W, Forces W source → Forces W target

def map (f : N → M) (g : Guard N) : Guard M := List.map (List.map (Atom.map f)) g

theorem forces_true (W : World N) : Forces W [[]] := by
  exact ⟨[], by simp, by simp [Clause.Forces]⟩

theorem not_forces_false (W : World N) : ¬Forces W [] := by simp [Forces]

theorem forces_mono {W V : World N} (h : W.Refines V) {g : Guard N}
    (hg : Forces W g) : Forces V g := by
  obtain ⟨c, hc, hw⟩ := hg
  exact ⟨c, hc, Clause.forces_mono h hw⟩

theorem covers_iff_least (source target : Guard N) : Covers source target ↔
    ∀ c ∈ source, ∀ valid : Clause.Consistent c, Forces (Clause.least c valid) target := by
  constructor
  · intro h c hc valid
    exact h _ ⟨c, hc, Clause.forces_least c valid⟩
  · rintro h W ⟨c, hc, hw⟩
    exact forces_mono (Clause.least_refines (Clause.consistent_of_forces hw) hw)
      (h c hc (Clause.consistent_of_forces hw))

theorem forces_map (V : World M) (f : N → M) (g : Guard N) :
    Forces V (map f g) ↔ Forces (V.pullback f) g := by
  simp only [Forces, map, List.mem_map, exists_exists_and_eq_and, Clause.forces_map]

theorem Covers.map {source target : Guard N} (h : Covers source target) (f : N → M) :
    Covers (map f source) (map f target) := by
  intro V hv
  exact (forces_map V f target).mpr (h _ ((forces_map V f source).mp hv))

theorem forces_or (W : World N) (g h : Guard N) :
    Forces W (g ++ h) ↔ Forces W g ∨ Forces W h := by
  simp only [Forces, List.mem_append, or_and_right, exists_or]

def and (g h : Guard N) : Guard N := g.flatMap fun c => List.map (fun d => c ++ d) h

theorem forces_and (W : World N) (g h : Guard N) :
    Forces W (and g h) ↔ Forces W g ∧ Forces W h := by
  constructor
  · rintro ⟨cd, hcd, hw⟩
    obtain ⟨c, hc, hcd⟩ := List.mem_flatMap.mp hcd
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hcd
    exact ⟨⟨c, hc, fun a ha => hw a (List.mem_append_left d ha)⟩,
      ⟨d, hd, fun a ha => hw a (List.mem_append_right c ha)⟩⟩
  · rintro ⟨⟨c, hc, hw⟩, ⟨d, hd, hv⟩⟩
    refine ⟨c ++ d, List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d, hd, rfl⟩⟩, ?_⟩
    intro a ha
    exact (List.mem_append.mp ha).elim (hw a) (hv a)

theorem map_and (f : N → M) (g h : Guard N) :
    map f (and g h) = and (map f g) (map f h) := by
  simp [map, and, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

theorem map_flatMap {X : Type*} (f : N → M) (xs : List X) (g : X → Guard N) :
    map f (xs.flatMap g) = xs.flatMap (fun x => map f (g x)) := by
  simp only [map, List.map_flatMap]

end Guard

end MinervaOrder.NameConstraints

/-- info: 'MinervaOrder.NameConstraints.World.refines_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.World.refines_refl

/-- info: 'MinervaOrder.NameConstraints.World.Refines.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.World.Refines.trans

/-- info: 'MinervaOrder.NameConstraints.World.apart_not_same' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.World.apart_not_same

/-- info: 'MinervaOrder.NameConstraints.World.Refines.pullback' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.World.Refines.pullback

/-- info: 'MinervaOrder.NameConstraints.World.realized_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.World.realized_total

/-- info: 'MinervaOrder.NameConstraints.Atom.forces_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Atom.forces_mono

/-- info: 'MinervaOrder.NameConstraints.Atom.forces_map' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Atom.forces_map

/-- info: 'MinervaOrder.NameConstraints.Clause.equates_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Clause.equates_sound

/-- info: 'MinervaOrder.NameConstraints.Clause.consistent_of_forces' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Clause.consistent_of_forces

/-- info: 'MinervaOrder.NameConstraints.Clause.forces_least' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Clause.forces_least

/-- info: 'MinervaOrder.NameConstraints.Clause.least_refines' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Clause.least_refines

/-- info: 'MinervaOrder.NameConstraints.Clause.forces_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Clause.forces_mono

/-- info: 'MinervaOrder.NameConstraints.Clause.satisfiable_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Clause.satisfiable_iff

/-- info: 'MinervaOrder.NameConstraints.Clause.forces_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Clause.forces_map

/-- info: 'MinervaOrder.NameConstraints.Guard.forces_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Guard.forces_true

/-- info: 'MinervaOrder.NameConstraints.Guard.not_forces_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Guard.not_forces_false

/-- info: 'MinervaOrder.NameConstraints.Guard.forces_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Guard.forces_mono

/-- info: 'MinervaOrder.NameConstraints.Guard.covers_iff_least' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Guard.covers_iff_least

/-- info: 'MinervaOrder.NameConstraints.Guard.forces_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Guard.forces_map

/-- info: 'MinervaOrder.NameConstraints.Guard.Covers.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Guard.Covers.map

/-- info: 'MinervaOrder.NameConstraints.Guard.forces_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Guard.forces_or

/-- info: 'MinervaOrder.NameConstraints.Guard.forces_and' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Guard.forces_and

/-- info: 'MinervaOrder.NameConstraints.Guard.map_and' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Guard.map_and

/-- info: 'MinervaOrder.NameConstraints.Guard.map_flatMap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Guard.map_flatMap

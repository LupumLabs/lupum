import Mathlib.Data.List.Sigma
import Mathlib.Data.Set.Finite.Basic

namespace MinervaOrder

universe u v w z

/-- An exhaustive occurrence list. Decoding is a specification, not an executable oracle. -/
structure FinitePresentation (Code : Type u) (α : Type v) where
  occurrences : List Code
  decode : Code → α
  cover : ∀ a, ∃ c ∈ occurrences, decode c = a

namespace FinitePresentation

variable {Code : Type u} {α : Type v} {β : Type w}

def singleton (a : α) : FinitePresentation Unit {b // b = a} where
  occurrences := [()]
  decode _ := ⟨a, rfl⟩
  cover := by
    rintro ⟨b, rfl⟩
    exact ⟨(), by simp, rfl⟩

/-- Mapping retains every occurrence, including distinct codes with equal images. -/
def map (p : FinitePresentation Code α) (f : α → β) (onto : Function.Surjective f) :
    FinitePresentation Code β where
  occurrences := p.occurrences
  decode c := f (p.decode c)
  cover b := by
    obtain ⟨a, rfl⟩ := onto b
    obtain ⟨c, hc, rfl⟩ := p.cover a
    exact ⟨c, hc, rfl⟩

def sigma (p : FinitePresentation Code α) {β : α → Type w}
    {NextCode : Code → Type z}
    (next : ∀ c, FinitePresentation (NextCode c) (β (p.decode c))) :
    FinitePresentation (Σ c, NextCode c) (Σ a, β a) where
  occurrences := p.occurrences.flatMap fun c => (next c).occurrences.map (Sigma.mk c)
  decode c := ⟨p.decode c.1, (next c.1).decode c.2⟩
  cover := by
    rintro ⟨a, b⟩
    obtain ⟨c, hc, rfl⟩ := p.cover a
    obtain ⟨d, hd, rfl⟩ := (next c).cover b
    exact ⟨⟨c, d⟩, List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d, hd, rfl⟩⟩, rfl⟩

/-- Matching is required only on the supplied code domain. -/
def filter (p : FinitePresentation Code α) (P : α → Prop) (keep : Code → Bool)
    (correct : ∀ c, keep c = true ↔ P (p.decode c)) :
    FinitePresentation {c // keep c = true} {a // P a} where
  occurrences := p.occurrences.filterMap fun c => if h : keep c = true then some ⟨c, h⟩ else none
  decode c := ⟨p.decode c.1, (correct c.1).1 c.2⟩
  cover := by
    rintro ⟨a, ha⟩
    obtain ⟨c, hc, rfl⟩ := p.cover a
    have hk := (correct c).2 ha
    refine ⟨⟨c, hk⟩, List.mem_filterMap.mpr ⟨c, hc, ?_⟩, rfl⟩
    simp [hk]

theorem finite (p : FinitePresentation Code α) : Finite α := by
  have onto : Function.Surjective (fun c : {c // c ∈ p.occurrences} => p.decode c.1) := by
    intro a
    obtain ⟨c, hc, h⟩ := p.cover a
    exact ⟨⟨c, hc⟩, h⟩
  haveI : Finite {c // c ∈ p.occurrences} := p.occurrences.finite_toSet.to_subtype
  exact Finite.of_surjective _ onto

theorem map_occurrences (p : FinitePresentation Code α) (f : α → β)
    (onto : Function.Surjective f) : (p.map f onto).occurrences = p.occurrences := rfl

theorem sigma_occurrences (p : FinitePresentation Code α) {β : α → Type w}
    {NextCode : Code → Type z}
    (next : ∀ c, FinitePresentation (NextCode c) (β (p.decode c))) :
    (p.sigma next).occurrences =
      p.occurrences.flatMap (fun c => (next c).occurrences.map (Sigma.mk c)) := rfl

end FinitePresentation

end MinervaOrder

/-- info: 'MinervaOrder.FinitePresentation.singleton' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.singleton

/-- info: 'MinervaOrder.FinitePresentation.map' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.map

/-- info: 'MinervaOrder.FinitePresentation.sigma' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.sigma

/-- info: 'MinervaOrder.FinitePresentation.filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.filter

/-- info: 'MinervaOrder.FinitePresentation.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.finite

/-- info: 'MinervaOrder.FinitePresentation.map_occurrences' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.map_occurrences

/-- info: 'MinervaOrder.FinitePresentation.sigma_occurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FinitePresentation.sigma_occurrences

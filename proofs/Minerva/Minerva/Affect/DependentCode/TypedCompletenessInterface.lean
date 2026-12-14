import Minerva.Affect.DependentCode.TypedNormalForm
import Minerva.Affect.DependentCode.TypedWitnessSpecialization

/-! The interface between the normal form and the level realization.

`Realization` is the statement that the level construction must prove: every reified
reduced nonempty loop word is moved by some typed model. It is a hypothesis here, not an
axiom. From it, typed completeness and the tag characterization of structural nonidentity
follow. `realization_iff` shows that the hypothesis is not stronger than typed completeness.

Level data for the construction. A level is an integer `r` and a block is an infinite set of
naturals; both attach to an occurrence of a normal form at a source code. For a reified word
`n` from `x`, with `n.rootEdges = m'`, the block splits into `m' + 1` disjoint blocks, one per
segment (`NF.Segmented`: at most one lift syllable between two root atom letters). Root atom
letters of `n` give rows at level `r`. A lift syllable `lift b l r' u` at the code of kind `b`
with children `x1`, `x2` realizes `l` at `x1` and `r'` at `x2` at level `r - 1`: a `pair`
splits its block in two, an `either` realizes one nonempty child only. A leaf of a value at
depth `d` in its code carries the integer `r - d`. Reducedness supplies the third collision
case: between opposite signs of one key the intervening lift is not an identity.
-/

namespace Minerva.Affect.DependentCode.TypedNormalForm

open Minerva.Affect.DependentCode.FiniteNormalizers
open Minerva.Affect.DependentCode.FiniteNormalizerMaps
open Minerva.Affect.DependentCode.TypedWitness

/-- The realization theorem, as a hypothesis: a typed model moves every reification of a
reduced nonempty loop word. -/
structure Realization : Prop where
  moves : ∀ {x : Code} (n : NF) (m : Map x x), Reifies n m → n.Reduced → n ≠ .nil →
    ∃ (M : Model) (p : Val M.carrier x), M.eval m p ≠ p

/-- Typed completeness from the realization: a structural nonidentity is moved by some typed
model. -/
theorem typed_complete_of (R : Realization) {x : Code} (w : Map x x) (h : ¬ StrEq w (.id x)) :
    ∃ (M : Model) (p : Val M.carrier x), M.eval w p ≠ p := by
  obtain ⟨m, hm, e⟩ := strEq_normalize w
  have hn : normalize w ≠ .nil := fun h0 => h ((normalize_eq_nil_iff w).1 h0)
  obtain ⟨M, p, hp⟩ := R.moves _ m hm (normalize_reduced w) hn
  exact ⟨M, p, by rw [M.respects e]; exact hp⟩

/-- The tag characterization from the realization: a loop is a structural nonidentity if and
only if a tag transcript finishes within `T(w)` atom calls and moves the generic start. -/
theorem not_strEq_iff_of (R : Realization) {x : Code} (w : Map x x) :
    ¬ StrEq w (.id x) ↔
      ∃ tags o, Generic.run w tags w.visits = .ok o ∧ o.start ≠ o.finish := by
  constructor
  · intro h
    obtain ⟨M, p, hp⟩ := typed_complete_of R w h
    exact moves_of_model_moves M w p hp
  · rintro ⟨tags, o, h1, h2⟩
    exact tagWitness_sound w tags w.visits o h1 h2

/-- The realization hypothesis is equivalent to typed completeness. -/
theorem realization_iff :
    Realization ↔ ∀ {x : Code} (w : Map x x), ¬ StrEq w (.id x) →
      ∃ (M : Model) (p : Val M.carrier x), M.eval w p ≠ p := by
  constructor
  · intro R x w h
    exact typed_complete_of R w h
  · intro h
    exact ⟨fun n m hm hn hne => h m (not_strEq_of_reifies hm hn hne)⟩

end Minerva.Affect.DependentCode.TypedNormalForm

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Realization' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Realization

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.typed_complete_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.typed_complete_of

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.not_strEq_iff_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.not_strEq_iff_of

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.realization_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.realization_iff

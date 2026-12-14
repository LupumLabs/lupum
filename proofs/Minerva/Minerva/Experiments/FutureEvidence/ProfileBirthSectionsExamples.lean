import Minerva.Experiments.FutureEvidence.ProfileBirthSections

/-!
# Three bounds on the birth translation

* `diamond_no_section`: on the diamond of subsets of `Fin 2`, the epi births `false` at `{0}`
  and `true` at `{1}` meet at `{0, 1}`. The tuple is not compatible, the union of the delayed
  singletons is not thin, and no partial value extends both births.
* `empty_support_unique`: the empty birth family has exactly one section. So no predicate on
  sections separates the two values of an unresolved Boolean prophecy, and neither
  `· = false` nor `· = true` factors through any observation into sections.
* `marginals_not_injective`: on the walking span, the two births have no common future. The
  joint predicates `p = q` and `p ≠ q` on sections differ, but their per-birth marginals agree.
-/

namespace Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples

open CategoryTheory CategoryTheory.Limits
open MinervaOrder.FutureEvidence
open ProfilePartialElements ProfileBirthSections

/-! ## The diamond -/

/-- The constant Boolean diagram on the subsets of `Fin 2`. -/
abbrev bits : Finset (Fin 2) ⥤ Type := (Functor.const _).obj Bool

/-- The two branches `{0}` and `{1}`. -/
def branch (i : Bool) : Finset (Fin 2) := if i then {1} else {0}

/-- The birth arrow from the root `∅` into a branch. -/
def birth (i : Bool) : (∅ : Finset (Fin 2)) ⟶ branch i := homOfLE (Finset.empty_subset _)

instance birth_epi (i : Bool) : Epi (birth i) := ⟨fun g h _ => Subsingleton.elim g h⟩

/-- `false` is born on the branch `{0}` and `true` on the branch `{1}`. -/
def seeds (i : Bool) : bits.obj (branch i) := i

/-- The arrow from a branch to the merge. -/
def merge (i : Bool) : branch i ⟶ Finset.univ := homOfLE (Finset.subset_univ _)

/-- The diamond: the seeds are not compatible, their union is not thin, and no partial value
extends both. -/
theorem diamond_no_section :
    ¬ BirthsCompatible birth seeds ∧ ¬ (unionDelayed birth seeds).Sub ∧
      ¬ ∃ (p : PartialValue bits ∅) (left : p.domain.arrows (birth false))
        (right : p.domain.arrows (birth true)),
        p.value (birth false) left = false ∧ p.value (birth true) right = true := by
  have incompatible : ¬ BirthsCompatible birth seeds := fun compatible =>
    Bool.false_ne_true
      (compatible false true Finset.univ (merge false) (merge true) (Subsingleton.elim _ _))
  refine ⟨incompatible, fun sub => incompatible ((unionDelayed_sub_iff birth seeds).mp sub), ?_⟩
  rintro ⟨p, left, right, atLeft, atRight⟩
  have viaLeft := p.naturality (birth false) (merge false) left
  have viaRight := p.naturality (birth true) (merge true) right
  rw [atLeft] at viaLeft
  rw [atRight] at viaRight
  have same := value_congr (p := p)
    (Subsingleton.elim (birth false ≫ merge false) (birth true ≫ merge true))
    (p.domain.closed _ left) (p.domain.closed _ right)
  rw [← viaLeft, ← viaRight] at same
  exact Bool.false_ne_true same

/-! ## The empty support -/

/-- The empty birth family at the root. -/
def noBirth (i : Empty) : (∅ : Finset (Fin 2)) ⟶ i.elim := i.elim

/-- The empty family has exactly one section, so an unresolved Boolean prophecy cannot be
separated by any predicate on sections. -/
theorem empty_support_unique :
    Nonempty (BirthSection bits noBirth) ∧ (∀ s t : BirthSection bits noBirth, s = t) ∧
      ∀ q : Bool → BirthSection bits noBirth,
        ¬ Function.FactorsThrough (fun x : Bool => x = false) q ∧
          ¬ Function.FactorsThrough (fun x : Bool => x = true) q := by
  have compatible : BirthsCompatible (B := bits) noBirth (fun i => i.elim) := fun i => i.elim
  have unique : ∀ s t : BirthSection bits noBirth, s = t := by
    intro s t
    rw [← (birthEquiv noBirth).apply_symm_apply s, ← (birthEquiv noBirth).apply_symm_apply t]
    congr 1
    apply Subtype.ext
    funext i
    exact i.elim
  refine ⟨⟨birthEquiv noBirth ⟨_, compatible⟩⟩, unique, fun q => ⟨?_, ?_⟩⟩
  · intro factors
    exact absurd (factors (unique (q false) (q true))) (by decide)
  · intro factors
    exact absurd (factors (unique (q false) (q true))) (by decide)

/-! ## Marginals on the walking span -/

/-- The constant Boolean diagram on the walking span. -/
abbrev spanBits : WalkingSpan ⥤ Type := (Functor.const _).obj Bool

/-- The two births of the walking span. -/
def forkBirth (i : WalkingPair) : WalkingSpan.zero ⟶ (some i : WalkingSpan) :=
  WidePushoutShape.Hom.init i

instance forkBirth_epi (i : WalkingPair) : Epi (forkBirth i) :=
  ⟨fun g h _ => Subsingleton.elim g h⟩

/-- The two births have no common future, so every tuple is compatible. -/
theorem fork_compatible (v : ∀ i : WalkingPair, spanBits.obj (some i)) :
    BirthsCompatible forkBirth v := by
  intro i j e k₁ k₂ _
  cases k₁
  cases k₂
  rfl

/-- The section of a tuple of Boolean values. -/
noncomputable def pair (a b : Bool) : BirthSection spanBits forkBirth :=
  birthEquiv forkBirth ⟨fun i => WalkingPair.casesOn i a b, fork_compatible _⟩

/-- The values one birth takes over the sections that satisfy a predicate. -/
def marginal (i : WalkingPair) (Φ : BirthSection spanBits forkBirth → Prop) (a : Bool) : Prop :=
  ∃ s, Φ s ∧ s.eval i = a

/-- The joint predicate `p = q`. -/
def sameSpec (s : BirthSection spanBits forkBirth) : Prop :=
  s.eval WalkingPair.left = s.eval WalkingPair.right

/-- The joint predicate `p ≠ q`. -/
def differentSpec (s : BirthSection spanBits forkBirth) : Prop :=
  s.eval WalkingPair.left ≠ s.eval WalkingPair.right

theorem pair_eval (a b : Bool) (i : WalkingPair) :
    (pair a b).eval i = WalkingPair.casesOn (motive := fun _ => Bool) i a b :=
  birthEquiv_eval forkBirth _ i

/-- Per-birth marginals do not determine a joint predicate: `p = q` and `p ≠ q` have the same
marginals. -/
theorem marginals_not_injective :
    sameSpec ≠ differentSpec ∧ ∀ i, marginal i sameSpec = marginal i differentSpec := by
  refine ⟨fun same => ?_, fun i => ?_⟩
  · have holds : sameSpec (pair false false) := by
      unfold sameSpec
      rw [pair_eval, pair_eval]
    rw [same] at holds
    exact holds (by rw [pair_eval, pair_eval])
  · have every (Φ : BirthSection spanBits forkBirth → Prop)
        (witness : ∀ a, ∃ b, Φ (pair a b) ∧ Φ (pair b a)) : marginal i Φ = fun _ => True := by
      funext a
      apply propext
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      obtain ⟨b, first, second⟩ := witness a
      cases i
      · exact ⟨pair a b, first, pair_eval _ _ _⟩
      · exact ⟨pair b a, second, pair_eval _ _ _⟩
    rw [every sameSpec (fun a => ⟨a, by unfold sameSpec; rw [pair_eval, pair_eval],
        by unfold sameSpec; rw [pair_eval, pair_eval]⟩),
      every differentSpec (fun a => ⟨!a, by unfold differentSpec; rw [pair_eval, pair_eval]; cases a <;> exact Bool.noConfusion,
        by unfold differentSpec; rw [pair_eval, pair_eval]; cases a <;> exact Bool.noConfusion⟩)]

end Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.bits

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.branch

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.birth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.birth

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.birth_epi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.birth_epi

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.seeds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.seeds

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.merge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.merge

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.diamond_no_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.diamond_no_section

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.noBirth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.noBirth

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.empty_support_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.empty_support_unique

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.spanBits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.spanBits

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.forkBirth' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.forkBirth

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.forkBirth_epi' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.forkBirth_epi

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.fork_compatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.fork_compatible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.pair

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.marginal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.marginal

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.sameSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.sameSpec

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.differentSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.differentSpec

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.pair_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.pair_eval

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.marginals_not_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSectionsExamples.marginals_not_injective

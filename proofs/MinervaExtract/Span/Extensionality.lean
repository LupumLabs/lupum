import Span.Normalize
import ListChain

/-!
Canonical faithfulness for compact rows (S646, ruling R-188).

The report fixes the proof architecture for the canonical
have-set representation: an executable normal-form equivalence whose
public law set is completeness plus faithfulness. This module lands
the faithfulness half at the row carrier, together with the two
generic facts that justify the architecture:

* `section_iff_injective`: under completeness, the section law and
  denotation injectivity are one theorem, so faithfulness is the
  single hard obligation and every retraction, reflection, or
  Galois-insertion view is derived packaging;
* `retraction_laws_do_not_force_uniqueness`: the four bare retraction
  laws admit a two-element countermodel, so they are never a
  uniqueness basis.

The representation-specific results are the unique maximal-interval
decomposition (`Row.exceptionDots_inj`: separated run chains with one
denotation are equal) and canonical row faithfulness
(`Row.eq_of_dots_eq`). The normalizer of `Span/Normalize.lean`
supplies completeness (`toRow_dots`); faithfulness makes its output
the unique canonical row of its denotation
(`OrderedExceptions.eq_toRow_of_dots_eq`).
-/
namespace MinervaExtract.CanonicalRows

/-! ## The minimal law set -/

/-- The decisive minimal-law equivalence: with completeness in hand,
the section law is denotation injectivity. Either one, never both,
belongs in a public uniqueness API. -/
theorem section_iff_injective {α β : Type*} (repr : α → β) (den : β → α)
    (complete : ∀ value, den (repr value) = value) :
    (∀ canon, repr (den canon) = canon) ↔ Function.Injective den := by
  constructor
  · intro sect left right h
    rw [← sect left, ← sect right, h]
  · intro injective canon
    exact injective (complete (den canon))

/-- The retraction laws alone never force uniqueness: over a one-point
semantics with a two-element canonical syntax, the identity normalizer
preserves denotation, returns canonical output, is idempotent, and
fixes every canonical value, while denotation stays non-injective.
Faithfulness is an independent obligation. -/
theorem retraction_laws_do_not_force_uniqueness :
    ∃ (den : Bool → Unit) (normalize : Bool → Bool),
      (∀ raw, den (normalize raw) = den raw) ∧
        (∀ raw, normalize (normalize raw) = normalize raw) ∧
        (∀ raw, normalize raw = raw) ∧
        ¬Function.Injective den :=
  ⟨fun _ => (), id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun injective => by
    have collapsed : (true : Bool) = false :=
      injective (a₁ := true) (a₂ := false) rfl
    exact Bool.noConfusion collapsed⟩

/-! ## Unique maximal-interval decomposition

A separated run chain is determined by its denotation: the first run
is forced endpoint by endpoint, and the strict gap isolates its dots
from the tail. This is the discrete unique decomposition into maximal
successor-connected components, proved by induction on the least
element. -/

namespace Row

private theorem head_lo_mem_exceptionDots {ceiling : ℕ}
    (run : Run ceiling) (runs : List (Run ceiling)) :
    run.val.lo ∈ exceptionDots (run :: runs) := by
  rw [mem_exceptionDots]
  exact ⟨run, by simp, Nat.le_refl _, run.property.2.1⟩

private theorem head_lo_le_of_mem {ceiling : ℕ}
    {run : Run ceiling} {runs : List (Run ceiling)}
    (chain : (run :: runs).IsChain Run.Separated) {dot : ℕ}
    (member : dot ∈ exceptionDots (run :: runs)) : run.val.lo ≤ dot := by
  rw [mem_exceptionDots] at member
  obtain ⟨other, otherMember, otherLo, _⟩ := member
  rw [List.mem_cons] at otherMember
  rcases otherMember with rfl | tailMember
  · exact otherLo
  · have separated := (List.pairwise_cons.mp
      (pairwise_separated chain)).1 other tailMember
    have ordered := run.property.2.1
    unfold Run.Separated at separated
    omega

private theorem head_disjoint_tail {ceiling : ℕ}
    {run : Run ceiling} {runs : List (Run ceiling)}
    (chain : (run :: runs).IsChain Run.Separated) :
    Disjoint run.val.dots (exceptionDots runs) := by
  rw [Finset.disjoint_left]
  intro dot headMember tailMember
  rw [mem_exceptionDots] at tailMember
  obtain ⟨other, otherMember, otherLo, _⟩ := tailMember
  have separated := (List.pairwise_cons.mp
    (pairwise_separated chain)).1 other otherMember
  rw [ClosedRun.dots, Finset.mem_Icc] at headMember
  unfold Run.Separated at separated
  omega

/-- With equal least elements, the first run of one chain cannot end
before the first run of the other: the missing successor would be
denoted by the second chain but by neither run of the first. -/
private theorem head_hi_le {ceiling : ℕ}
    {left right : Run ceiling}
    {lefts rights : List (Run ceiling)}
    (_leftChain : (left :: lefts).IsChain Run.Separated)
    (rightChain : (right :: rights).IsChain Run.Separated)
    (dotsEq : exceptionDots (left :: lefts) = exceptionDots (right :: rights))
    (loEq : left.val.lo = right.val.lo) :
    left.val.hi ≤ right.val.hi := by
  by_contra beyond
  have boundary : right.val.hi + 1 ∈ exceptionDots (left :: lefts) := by
    rw [mem_exceptionDots]
    refine ⟨left, by simp, ?_, ?_⟩
    · have ordered := right.property.2.1
      omega
    · omega
  rw [dotsEq, mem_exceptionDots] at boundary
  obtain ⟨other, otherMember, otherLo, otherHi⟩ := boundary
  rw [List.mem_cons] at otherMember
  rcases otherMember with rfl | tailMember
  · omega
  · have separated := (List.pairwise_cons.mp
      (pairwise_separated rightChain)).1 other tailMember
    unfold Run.Separated at separated
    omega

private theorem head_eq_of_dots_eq {ceiling : ℕ}
    {left right : Run ceiling} {lefts rights : List (Run ceiling)}
    (leftChain : (left :: lefts).IsChain Run.Separated)
    (rightChain : (right :: rights).IsChain Run.Separated)
    (dotsEq : exceptionDots (left :: lefts) =
      exceptionDots (right :: rights)) :
    left = right := by
  have loLe : left.val.lo ≤ right.val.lo :=
    head_lo_le_of_mem leftChain
      (dotsEq ▸ head_lo_mem_exceptionDots right rights)
  have loGe : right.val.lo ≤ left.val.lo :=
    head_lo_le_of_mem rightChain
      (dotsEq ▸ head_lo_mem_exceptionDots left lefts)
  have loEq : left.val.lo = right.val.lo := Nat.le_antisymm loLe loGe
  have hiLe := head_hi_le leftChain rightChain dotsEq loEq
  have hiGe := head_hi_le rightChain leftChain dotsEq.symm loEq.symm
  rcases left with ⟨⟨leftLo, leftHi⟩, leftValid⟩
  rcases right with ⟨⟨rightLo, rightHi⟩, rightValid⟩
  simp only at loEq hiLe hiGe
  apply Subtype.ext
  show ClosedRun.mk leftLo leftHi = ClosedRun.mk rightLo rightHi
  simp only [ClosedRun.mk.injEq]
  omega

/-- Unique maximal-interval decomposition: two separated run chains
with the same denotation are the same chain. Together with the
normalizer's `exceptionDots_runs`, every finite exceptional set has
exactly one canonical run list. -/
theorem exceptionDots_inj {ceiling : ℕ} :
    ∀ {lefts rights : List (Run ceiling)},
      lefts.IsChain Run.Separated → rights.IsChain Run.Separated →
      exceptionDots lefts = exceptionDots rights → lefts = rights := by
  intro lefts
  induction lefts with
  | nil =>
      intro rights _ _ dotsEq
      cases rights with
      | nil => rfl
      | cons right rests =>
          exact absurd (dotsEq ▸ head_lo_mem_exceptionDots right rests)
            (by simp [exceptionDots])
  | cons left lefts ih =>
      intro rights leftChain rightChain dotsEq
      cases rights with
      | nil =>
          exact absurd (dotsEq ▸ head_lo_mem_exceptionDots left lefts)
            (by simp [exceptionDots])
      | cons right rests =>
          have headEq := head_eq_of_dots_eq leftChain rightChain dotsEq
          subst headEq
          have tailEq : exceptionDots lefts = exceptionDots rests := by
            have leftSplit : exceptionDots lefts =
                exceptionDots (left :: lefts) \ left.val.dots := by
              rw [exceptionDots, Finset.union_sdiff_cancel_left
                (head_disjoint_tail leftChain)]
            have rightSplit : exceptionDots rests =
                exceptionDots (left :: rests) \ left.val.dots := by
              rw [exceptionDots, Finset.union_sdiff_cancel_left
                (head_disjoint_tail rightChain)]
            rw [leftSplit, rightSplit, dotsEq]
          have tailsEq : lefts = rests :=
            ih (rights := rests)
              (MinervaExtract.ListChain.tail leftChain)
              (MinervaExtract.ListChain.tail rightChain) tailEq
          rw [tailsEq]

/-! ## Canonical row faithfulness -/

private theorem prefix_subset_dots {ceiling : ℕ} (row : Row ceiling) :
    Finset.Icc 1 row.floor.val ⊆ row.dots := by
  intro dot member
  rw [Finset.mem_Icc] at member
  rw [mem_dots_iff]
  exact ⟨member.1, Or.inl member.2⟩

/-- The canonical floor is determined by the denotation: it is the
one value whose prefix is present and whose successor is absent. -/
theorem floor_eq_of_dots_eq {ceiling : ℕ} {left right : Row ceiling}
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical)
    (dotsEq : left.dots = right.dots) :
    left.floor.val = right.floor.val := by
  rcases Nat.lt_trichotomy left.floor.val right.floor.val with
    less | equal | more
  · exact absurd
      (dotsEq ▸ prefix_subset_dots right (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (floor_succ_not_mem_dots leftCanonical)
  · exact equal
  · exact absurd
      (dotsEq ▸ prefix_subset_dots left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (floor_succ_not_mem_dots rightCanonical)

private theorem exceptionDots_eq_sdiff {ceiling : ℕ} {row : Row ceiling}
    (canonical : row.Canonical) :
    exceptionDots row.runs = row.dots \ Finset.Icc 1 row.floor.val := by
  ext dot
  simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le]
  constructor
  · intro member
    obtain ⟨run, runMember, runLo, runHi⟩ := mem_exceptionDots.mp member
    have above := run_lo_above_floor canonical runMember
    refine ⟨?_, fun _ => by omega⟩
    rw [mem_dots_iff]
    exact ⟨by omega, Or.inr ⟨run, runMember, runLo, runHi⟩⟩
  · rintro ⟨member, beyond⟩
    rw [mem_dots_iff] at member
    obtain ⟨positive, inPrefix | inException⟩ := member
    · exact absurd (beyond positive) (by omega)
    · exact mem_exceptionDots.mpr inException

/-- Canonical row faithfulness: the denotation determines the row.
This is the section law for the `Span/Normalize.lean` reifier, and it
makes denotational inclusion on canonical rows a partial order. -/
theorem eq_of_dots_eq {ceiling : ℕ} {left right : Row ceiling}
    (leftCanonical : left.Canonical) (rightCanonical : right.Canonical)
    (dotsEq : left.dots = right.dots) : left = right := by
  have floorEq := floor_eq_of_dots_eq leftCanonical rightCanonical dotsEq
  have runsEq : left.runs = right.runs := by
    refine exceptionDots_inj leftCanonical.2 rightCanonical.2 ?_
    rw [exceptionDots_eq_sdiff leftCanonical,
      exceptionDots_eq_sdiff rightCanonical, dotsEq, floorEq]
  rcases left with ⟨⟨leftFloor, leftBound⟩, leftRuns⟩
  rcases right with ⟨⟨rightFloor, rightBound⟩, rightRuns⟩
  simp only at floorEq runsEq
  subst floorEq
  subst runsEq
  rfl

end Row

/-- The normalizer's output is the unique canonical row of its
denotation: completeness (`toRow_dots`) plus faithfulness. -/
theorem OrderedExceptions.eq_toRow_of_dots_eq {ceiling : ℕ}
    (exceptions : OrderedExceptions ceiling) {row : Row ceiling}
    (canonical : row.Canonical)
    (dotsEq : row.dots = exceptions.toRow.dots) : row = exceptions.toRow :=
  Row.eq_of_dots_eq canonical exceptions.toRow_canonical dotsEq

end MinervaExtract.CanonicalRows

/-! Faithfulness is theorem-only and adds no project axioms. -/

/-- info: 'MinervaExtract.CanonicalRows.section_iff_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.section_iff_injective

/-- info: 'MinervaExtract.CanonicalRows.retraction_laws_do_not_force_uniqueness' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.retraction_laws_do_not_force_uniqueness

/-- info: 'MinervaExtract.CanonicalRows.Row.exceptionDots_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.exceptionDots_inj

/-- info: 'MinervaExtract.CanonicalRows.Row.floor_eq_of_dots_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.floor_eq_of_dots_eq

/-- info: 'MinervaExtract.CanonicalRows.Row.eq_of_dots_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.Row.eq_of_dots_eq

/--
info: 'MinervaExtract.CanonicalRows.OrderedExceptions.eq_toRow_of_dots_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinervaExtract.CanonicalRows.OrderedExceptions.eq_toRow_of_dots_eq

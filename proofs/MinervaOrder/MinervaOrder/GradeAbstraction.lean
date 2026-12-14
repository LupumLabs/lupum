/-
The scalar grade abstraction, mechanized (S478 intake).

Layer-1 statements for the support-grade layer under the version-vector
wire predicate: the grade is `mu(v) = |supp v|`, admissibility is a
downward-closed predicate on the grade, and each operation carries a
classifier majorant. This file replaces the
prompt's lemma inventory (P1 through P3, capped finite checks in a
discarded scratchpad) with kernel-checked statements at arbitrary size,
and it settles the exactness questions the verdict answered or
left open.

The carrier is the support shadow `Supp := Finset Nat`. Multiplicities
are grade-invisible for every audited operation: join has support
union, meet has support intersection, co-Heyting difference has a
support between `supp a \ supp b` and `supp a` (so its grade range at
a fixed grade pair equals set difference's), and restriction
intersects the support with the roster. The Rust suite pins the
shipped operations; these declarations are the authority on
quantifier scope at arbitrary size.

Contents, by section:
* P1 - least majorants with tightness witnesses: merge `m + n`, meet
  `min m n`, difference `m` with the exact output interval
  `[m - n, m]` (sharper than the prompt's fixed-right-grade claim),
  insert `m + 1`. Leastness follows from tightness alone.
* P3 - modularity, incompleteness of the grade pair for merge, and
  the meet-defect repair.
* H1 - the powerset-to-downset Galois connection, and the least-
  majorant table as the best abstract transformer on principal
  downsets. The bare grade is refuted as a join morphism, so the
  downset correction is load-bearing.
* H2 - backward completeness for the merge/meet pair. The defect
  partition is complete, but it is NOT the complete shell: the shell
  is the strictly coarser grade-profile closure, and the defect
  partition is exactly its restriction to singletons. The
  countermodel refutes the brief's proposed
  `binary_defect_is_complete_shell`.
* H3 - least majorants do not compose: the absorption composite
  `merge (meet a b) a` has least majorant `m`, while the composition
  of least majorants is `m + min m n`.
* H4 - the transport polarity: downward-closed predicates are exactly
  the predicates transported by every sound classified operation. The
  reverse direction rides the difference interval witnesses.
* ContractMin - the statement shapes the classifier split owes
  (either-input meet, roster-side restrict) and the refusal pin for
  right-side difference inheritance.
* P4 - the ternary profile via Venn regions: the region witness,
  realizability iff feasibility at the top triple grade, ternary
  inclusion-exclusion, validity and attainment of the pairwise
  majorant, and the
  triangle/star pin.
* F1/F2 - typed forward completeness: merge and meet fiber
  surjectivity; the defect and cardinality closures are forward
  complete, so the forward shell is the identity refinement while
  the backward shell strictly refines.
* The generic Cartesian layer: independent-attribute versus
  joint-kernel closures with singleton collapse, the profile and
  defect closures as instances, and the equivariance engine (orbit
  saturation commutes with equivariant images).
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.UpperLower.Closure
import Mathlib.Tactic.SetNotationForOrder

namespace MinervaOrder

namespace GradeAbstraction

/-- The support shadow of a canonical-positive vector. -/
abbrev Supp := Finset ℕ

/-- The grade pair of a binary input. -/
def gradePair (x : Supp × Supp) : ℕ × ℕ := (x.1.card, x.2.card)

/-- The merge operation on supports: join has support union. -/
def mergeOp (x : Supp × Supp) : Supp := x.1 ∪ x.2

/-- The meet operation on supports: meet has support intersection. -/
def meetOp (x : Supp × Supp) : Supp := x.1 ∩ x.2

/-- The difference operation on supports. Co-Heyting difference has
support `{s ∈ supp a | a s > b s}`, which sweeps every set between
`supp a \ supp b` and `supp a` as multiplicities vary; the set shadow
realizes the same grade range at every grade pair. -/
def diffOp (x : Supp × Supp) : Supp := x.1 \ x.2

/-- Merge grade of a binary input. -/
def mergeGrade (x : Supp × Supp) : ℕ := (mergeOp x).card

/-- Meet grade of a binary input: the defect coordinate. -/
def meetGrade (x : Supp × Supp) : ℕ := (meetOp x).card

/-! ## Witness constructors

Tightness witnesses need arbitrarily many stations. The even and odd
embeddings give disjoint supports of every requested size; ranges give
nested supports. -/

/-- `m` stations on even indices. -/
def evens (m : ℕ) : Supp :=
  (Finset.range m).map ⟨fun i => 2 * i, fun _ _ h => by dsimp only at h; omega⟩

/-- `n` stations on odd indices. -/
def odds (n : ℕ) : Supp :=
  (Finset.range n).map ⟨fun i => 2 * i + 1, fun _ _ h => by dsimp only at h; omega⟩

@[simp] theorem evens_card (m : ℕ) : (evens m).card = m := by
  simp [evens]

@[simp] theorem odds_card (n : ℕ) : (odds n).card = n := by
  simp [odds]

theorem evens_disjoint_odds (m n : ℕ) : Disjoint (evens m) (odds n) := by
  simp only [Finset.disjoint_left, evens, odds, Finset.mem_map,
    Finset.mem_range, Function.Embedding.coeFn_mk]
  rintro a ⟨i, _, rfl⟩ ⟨j, _, h⟩
  omega

theorem evens_inter_evens (a b : ℕ) :
    evens a ∩ evens b = evens (min a b) := by
  simp only [evens, ← Finset.map_inter]
  congr 1
  ext x
  simp

theorem range_inter (m n : ℕ) :
    Finset.range m ∩ Finset.range n = Finset.range (min m n) := by
  ext x
  simp

/-! ## P1: least majorants with tightness witnesses

`Sound2 F op` is the classifier obligation: the operation's grade
never exceeds the classifier applied to the input grades. `Tight2`
supplies, at every grade pair, an input that attains the classifier
exactly. Leastness follows from tightness alone: every sound
classifier dominates a tight one pointwise, with no monotonicity
spent. -/

/-- A sound binary classifier: a grade majorant for the operation. -/
def Sound2 (F : ℕ × ℕ → ℕ) (op : Supp × Supp → Supp) : Prop :=
  ∀ x, (op x).card ≤ F (gradePair x)

/-- A tight binary classifier: attained at every grade pair. -/
def Tight2 (F : ℕ × ℕ → ℕ) (op : Supp × Supp → Supp) : Prop :=
  ∀ g, ∃ x, gradePair x = g ∧ (op x).card = F g

/-- Leastness from tightness: every sound classifier dominates a
tight one pointwise. -/
theorem tight_le_sound {F G : ℕ × ℕ → ℕ} {op : Supp × Supp → Supp}
    (htight : Tight2 F op) (hG : Sound2 G op) : ∀ g, F g ≤ G g := by
  intro g
  obtain ⟨x, hx, hcard⟩ := htight g
  calc F g = (op x).card := hcard.symm
    _ ≤ G (gradePair x) := hG x
    _ = G g := by rw [hx]

theorem merge_sound : Sound2 (fun g => g.1 + g.2) mergeOp :=
  fun x => Finset.card_union_le x.1 x.2

theorem merge_tight : Tight2 (fun g => g.1 + g.2) mergeOp := by
  intro g
  refine ⟨(evens g.1, odds g.2), by simp [gradePair], ?_⟩
  simp [mergeOp,
    Finset.card_union_of_disjoint (evens_disjoint_odds g.1 g.2)]

theorem meet_sound : Sound2 (fun g => min g.1 g.2) meetOp :=
  fun _ => le_min
    (Finset.card_le_card Finset.inter_subset_left)
    (Finset.card_le_card Finset.inter_subset_right)

theorem meet_tight : Tight2 (fun g => min g.1 g.2) meetOp := by
  intro g
  refine ⟨(Finset.range g.1, Finset.range g.2), by simp [gradePair], ?_⟩
  simp [meetOp]

theorem diff_sound : Sound2 (fun g => g.1) diffOp :=
  fun _ => Finset.card_le_card (Finset.sdiff_subset)

theorem diff_tight : Tight2 (fun g => g.1) diffOp := by
  intro g
  refine ⟨(evens g.1, odds g.2), by simp [gradePair], ?_⟩
  simp [diffOp,
    Finset.sdiff_eq_self_of_disjoint (evens_disjoint_odds g.1 g.2)]

/-- The difference output interval, upper half: for every
`r ∈ [m - n, m]` there is an input at grade `(m, n)` whose difference
grade is exactly `r`. The least majorant `m` ignores the right grade;
this witness family carries the H4 reverse direction and the refusal
of any right-side difference contract. -/
theorem diff_interval (m n r : ℕ) (hr : r ≤ m) (hnr : m - n ≤ r) :
    ∃ x, gradePair x = (m, n) ∧ (diffOp x).card = r := by
  refine ⟨(evens m, evens (m - r) ∪ odds (n - (m - r))), ?_, ?_⟩
  · have hcard : (evens (m - r) ∪ odds (n - (m - r))).card = n := by
      rw [Finset.card_union_of_disjoint (evens_disjoint_odds _ _),
        evens_card, odds_card]
      omega
    simp [gradePair, hcard]
  · have hinter :
        evens m ∩ (evens (m - r) ∪ odds (n - (m - r))) = evens (m - r) := by
      rw [Finset.inter_union_distrib_left, evens_inter_evens,
        min_eq_right (by omega : m - r ≤ m),
        Finset.disjoint_iff_inter_eq_empty.mp
          (evens_disjoint_odds m (n - (m - r))),
        Finset.union_empty]
    have hsplit :=
      Finset.card_sdiff_add_card_inter (evens m)
        (evens (m - r) ∪ odds (n - (m - r)))
    rw [hinter, evens_card, evens_card] at hsplit
    simp only [diffOp]
    omega

/-- The difference output interval, lower half: the grade of a
difference never drops below `m - n`, so the interval `[m - n, m]` is
exact. Sharper than the prompt's fixed-right-grade claim. -/
theorem diff_lower (x : Supp × Supp) :
    x.1.card - x.2.card ≤ (diffOp x).card := by
  have h := Finset.card_sdiff_add_card_inter x.1 x.2
  have hle : (x.1 ∩ x.2).card ≤ x.2.card :=
    Finset.card_le_card Finset.inter_subset_right
  simp only [diffOp] at *
  omega

/-- A sound unary classifier. -/
def Sound1 (F : ℕ → ℕ) (op : Supp → Supp) : Prop :=
  ∀ A, (op A).card ≤ F A.card

/-- A tight unary classifier: attained at every grade. -/
def Tight1 (F : ℕ → ℕ) (op : Supp → Supp) : Prop :=
  ∀ m, ∃ A, A.card = m ∧ (op A).card = F m

/-- Unary leastness from tightness. -/
theorem tight1_le_sound {F G : ℕ → ℕ} {op : Supp → Supp}
    (htight : Tight1 F op) (hG : Sound1 G op) : ∀ m, F m ≤ G m := by
  intro m
  obtain ⟨A, hA, hcard⟩ := htight m
  calc F m = (op A).card := hcard.symm
    _ ≤ G A.card := hG A
    _ = G m := by rw [hA]

/-- Insert grows the grade by at most one, at every station. -/
theorem insert_sound (s : ℕ) : Sound1 (· + 1) (insert s) :=
  fun A => Finset.card_insert_le s A

/-- Insert attains the headroom bound at every grade; the fresh
witness station is odd, so it misses every even support. -/
theorem insert_tight : Tight1 (· + 1) (insert 1) := by
  intro m
  refine ⟨evens m, evens_card m, ?_⟩
  rw [Finset.card_insert_of_notMem (by simp [evens]), evens_card]

/-! ## P3: modularity, incompleteness, and the meet-defect repair -/

/-- The grade is a modular valuation on supports. -/
theorem grade_modular (A B : Supp) :
    (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
  Finset.card_union_add_card_inter A B

/-- The grade pair does not determine the merge grade: the scalar
abstraction is backward-incomplete for merge. -/
theorem gradePair_incomplete_for_merge :
    ∃ x y : Supp × Supp, gradePair x = gradePair y ∧
      mergeGrade x ≠ mergeGrade y :=
  ⟨({0}, {0}), ({0}, {1}), by decide, by decide⟩

/-- The meet-defect repair: the grade pair plus the meet grade
determines the merge grade exactly, for every input. -/
theorem defect_determines_merge (x y : Supp × Supp)
    (hg : gradePair x = gradePair y) (hd : meetGrade x = meetGrade y) :
    mergeGrade x = mergeGrade y := by
  have hx := grade_modular x.1 x.2
  have hy := grade_modular y.1 y.2
  have h1 : x.1.card = y.1.card := congrArg Prod.fst hg
  have h2 : x.2.card = y.2.card := congrArg Prod.snd hg
  simp only [mergeGrade, meetGrade, mergeOp, meetOp] at *
  omega

/-! ## H1: the downset Galois connection and best transformers

The bare grade is not an abstraction map into the natural-number
chain: it does not preserve joins. The corrected abstraction sends a
set of concrete inputs to the down-closure of its grade pairs; the
concretization takes a downset to its grade preimage. Under that
connection, the least-majorant table is the best abstract transformer
on principal downsets. -/

/-- The bare grade does not preserve joins: `|A ∪ B|` can exceed
`|A| ⊔ |B|`. The downset correction is load-bearing, not cosmetic. -/
theorem grade_not_join_hom :
    ∃ A B : Supp, (A ∪ B).card ≠ A.card ⊔ B.card :=
  ⟨{0}, {1}, by decide⟩

/-- Abstraction: the down-closure of the grade pairs. -/
def abstractPairs (X : Set (Supp × Supp)) : LowerSet (ℕ × ℕ) :=
  lowerClosure (gradePair '' X)

/-- Concretization: the grade preimage of a downset. -/
def concretizePairs (D : LowerSet (ℕ × ℕ)) : Set (Supp × Supp) :=
  gradePair ⁻¹' ↑D

/-- The grade Galois connection between powersets of concrete pairs
and downsets of grade pairs. -/
theorem grade_galois : GaloisConnection abstractPairs concretizePairs := by
  intro X D
  constructor
  · intro h x hx
    exact h (subset_lowerClosure (Set.mem_image_of_mem _ hx))
  · intro h g hg
    obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := mem_lowerClosure.mp hg
    exact D.lower hle (h hx)

/-- The best abstract transformer of an operation: abstraction after
direct image after concretization. -/
def bestTransformer (op : Supp × Supp → Supp) (D : LowerSet (ℕ × ℕ)) :
    LowerSet ℕ :=
  lowerClosure ((fun x => (op x).card) '' concretizePairs D)

/-- On principal downsets, a monotone, sound, tight classifier is the
best abstract transformer: the least-majorant table is the Cousot
table on the principal basis. -/
theorem bestTransformer_principal (op : Supp × Supp → Supp)
    (F : ℕ × ℕ → ℕ) (hmono : Monotone F) (hsound : Sound2 F op)
    (htight : Tight2 F op) (g : ℕ × ℕ) :
    bestTransformer op (LowerSet.Iic g) = LowerSet.Iic (F g) := by
  ext n
  simp only [bestTransformer, mem_lowerClosure, LowerSet.mem_Iic_iff,
    SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hn⟩
    have hxg : gradePair x ≤ g := hx
    exact hn.trans ((hsound x).trans (hmono hxg))
  · intro hn
    obtain ⟨x, hxg, hcard⟩ := htight g
    exact ⟨(op x).card, ⟨x, by simp [concretizePairs, hxg], rfl⟩,
      hcard ▸ hn⟩

theorem merge_bestTransformer (g : ℕ × ℕ) :
    bestTransformer mergeOp (LowerSet.Iic g) = LowerSet.Iic (g.1 + g.2) :=
  bestTransformer_principal mergeOp _
    (fun _ _ h => Nat.add_le_add h.1 h.2) merge_sound merge_tight g

theorem meet_bestTransformer (g : ℕ × ℕ) :
    bestTransformer meetOp (LowerSet.Iic g) = LowerSet.Iic (min g.1 g.2) :=
  bestTransformer_principal meetOp _
    (fun _ _ h => min_le_min h.1 h.2) meet_sound meet_tight g

theorem diff_bestTransformer (g : ℕ × ℕ) :
    bestTransformer diffOp (LowerSet.Iic g) = LowerSet.Iic g.1 :=
  bestTransformer_principal diffOp _
    (fun _ _ h => h.1) diff_sound diff_tight g

/-- Unary abstraction: the down-closure of the grades. -/
def abstractVals (X : Set Supp) : LowerSet ℕ :=
  lowerClosure (Finset.card '' X)

/-- Unary concretization: the grade preimage of a downset. -/
def concretizeVals (D : LowerSet ℕ) : Set Supp :=
  Finset.card ⁻¹' ↑D

/-- The unary grade Galois connection. -/
theorem grade_galois_unary :
    GaloisConnection abstractVals concretizeVals := by
  intro X D
  constructor
  · intro h A hA
    exact h (subset_lowerClosure (Set.mem_image_of_mem _ hA))
  · intro h g hg
    obtain ⟨_, ⟨A, hA, rfl⟩, hle⟩ := mem_lowerClosure.mp hg
    exact D.lower hle (h hA)

/-- The best abstract transformer of a unary operation. -/
def bestTransformer1 (op : Supp → Supp) (D : LowerSet ℕ) : LowerSet ℕ :=
  lowerClosure ((fun A => (op A).card) '' concretizeVals D)

/-- The unary principal-downset best-transformer theorem. -/
theorem bestTransformer1_principal (op : Supp → Supp) (F : ℕ → ℕ)
    (hmono : Monotone F) (hsound : Sound1 F op) (htight : Tight1 F op)
    (m : ℕ) :
    bestTransformer1 op (LowerSet.Iic m) = LowerSet.Iic (F m) := by
  ext n
  simp only [bestTransformer1, mem_lowerClosure, LowerSet.mem_Iic_iff,
    SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hn⟩
    have hAm : A.card ≤ m := hA
    exact hn.trans ((hsound A).trans (hmono hAm))
  · intro hn
    obtain ⟨A, hAm, hcard⟩ := htight m
    exact ⟨(op A).card, ⟨A, by simp [concretizeVals, hAm], rfl⟩,
      hcard ▸ hn⟩

/-- Insert's classifier `m + 1` is the best transformer on principal
downsets, at the fresh witness station; soundness holds at every
station. -/
theorem insert_bestTransformer (m : ℕ) :
    bestTransformer1 (insert 1) (LowerSet.Iic m) = LowerSet.Iic (m + 1) :=
  bestTransformer1_principal _ _ (fun _ _ h => Nat.succ_le_succ h)
    (insert_sound 1) insert_tight m

/-! ## H2: backward completeness and the true complete shell

Completeness is typed: outputs are abstracted by grade, and an input
refinement `η` is complete for an operation when refining the input
through `η` adds no output grades (`ρ ∘ f ∘ η = ρ ∘ f`; output sets
with equal grade images have equal grade saturations).

The defect partition is complete for merge and meet. But it is not
the complete shell. The shell is the strictly coarser grade-profile
closure: a pair enters when its grade pair, its merge grade, and its
meet grade each match SOME element of the set - not necessarily the
same element. On singletons the two closures agree, so the defect
coordinate is exactly the shell's principal restriction, the same
principal-basis caveat H1 proves for the best transformers. -/

/-- The output grades of an operation over a set of inputs. -/
def gradesUnder (f : Supp × Supp → Supp) (X : Set (Supp × Supp)) :
    Set ℕ :=
  (fun x => (f x).card) '' X

/-- Typed backward completeness of an input refinement for one
operation, outputs abstracted by grade. -/
def CompleteFor (f : Supp × Supp → Supp)
    (η : Set (Supp × Supp) → Set (Supp × Supp)) : Prop :=
  ∀ X, gradesUnder f (η X) = gradesUnder f X

/-- Completeness for the merge/meet operation pair. -/
def MergeMeetComplete (η : Set (Supp × Supp) → Set (Supp × Supp)) :
    Prop :=
  CompleteFor mergeOp η ∧ CompleteFor meetOp η

/-- The cardinality closure: saturate by grade pair. -/
def cardClosure (X : Set (Supp × Supp)) : Set (Supp × Supp) :=
  {y | ∃ x ∈ X, gradePair y = gradePair x}

/-- The defect closure: saturate by grade pair plus meet defect. The
 brief's conjectured shell. -/
def defectClosure (X : Set (Supp × Supp)) : Set (Supp × Supp) :=
  {y | ∃ x ∈ X, gradePair y = gradePair x ∧ meetGrade y = meetGrade x}

/-- The grade-profile closure: the true complete shell. Each of the
three observables may be matched by a different element. -/
def profileClosure (X : Set (Supp × Supp)) : Set (Supp × Supp) :=
  {y | (∃ x ∈ X, gradePair y = gradePair x) ∧
    (∃ x ∈ X, mergeGrade y = mergeGrade x) ∧
    (∃ x ∈ X, meetGrade y = meetGrade x)}

theorem defectClosure_le_cardClosure (X : Set (Supp × Supp)) :
    defectClosure X ⊆ cardClosure X :=
  fun _ ⟨x, hx, hg, _⟩ => ⟨x, hx, hg⟩

theorem profileClosure_le_cardClosure (X : Set (Supp × Supp)) :
    profileClosure X ⊆ cardClosure X :=
  fun _ ⟨⟨x, hx, hg⟩, _, _⟩ => ⟨x, hx, hg⟩

/-- The cardinality closure is incomplete for merge (P3 restated at
the closure level). -/
theorem cardClosure_incomplete : ¬ CompleteFor mergeOp cardClosure := by
  intro h
  have h2 : (2 : ℕ) ∈ gradesUnder mergeOp (cardClosure {({0}, {0})}) :=
    ⟨({0}, {1}), ⟨({0}, {0}), rfl, by decide⟩, by decide⟩
  rw [h {({0}, {0})}] at h2
  obtain ⟨x, hx, hcard⟩ := h2
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact absurd hcard (by decide)

/-- The defect closure is complete for merge and meet. -/
theorem defectClosure_complete : MergeMeetComplete defectClosure := by
  constructor <;> intro X <;> apply Set.Subset.antisymm
  · rintro _ ⟨y, ⟨x, hx, hg, hd⟩, rfl⟩
    exact ⟨x, hx, (defect_determines_merge y x hg hd).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨x, hx, rfl, rfl⟩, rfl⟩
  · rintro _ ⟨y, ⟨x, hx, _, hd⟩, rfl⟩
    exact ⟨x, hx, hd.symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨x, hx, rfl, rfl⟩, rfl⟩

/-- The profile closure is complete for merge and meet. -/
theorem profileClosure_complete : MergeMeetComplete profileClosure := by
  constructor <;> intro X <;> apply Set.Subset.antisymm
  · rintro _ ⟨y, ⟨_, ⟨x, hx, hm⟩, _⟩, rfl⟩
    exact ⟨x, hx, hm.symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩, rfl⟩
  · rintro _ ⟨y, ⟨_, _, ⟨x, hx, hd⟩⟩, rfl⟩
    exact ⟨x, hx, hd.symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩, rfl⟩

/-- Shell maximality: every refinement of the cardinality closure that
is complete for merge and meet sits inside the profile closure. No
closure axioms are spent - the statement quantifies over arbitrary
set maps. -/
theorem complete_le_profileClosure
    (η : Set (Supp × Supp) → Set (Supp × Supp))
    (hcard : ∀ X, η X ⊆ cardClosure X) (hc : MergeMeetComplete η) :
    ∀ X, η X ⊆ profileClosure X := by
  intro X y hy
  refine ⟨hcard X hy, ?_, ?_⟩
  · have : mergeGrade y ∈ gradesUnder mergeOp (η X) := ⟨y, hy, rfl⟩
    rw [hc.1 X] at this
    obtain ⟨x, hx, hm⟩ := this
    exact ⟨x, hx, hm.symm⟩
  · have : meetGrade y ∈ gradesUnder meetOp (η X) := ⟨y, hy, rfl⟩
    rw [hc.2 X] at this
    obtain ⟨x, hx, hd⟩ := this
    exact ⟨x, hx, hd.symm⟩

/-- The profile closure is extensive. -/
theorem profileClosure_extensive (X : Set (Supp × Supp)) :
    X ⊆ profileClosure X :=
  fun y hy => ⟨⟨y, hy, rfl⟩, ⟨y, hy, rfl⟩, ⟨y, hy, rfl⟩⟩

/-- The profile closure is monotone. -/
theorem profileClosure_mono {X Y : Set (Supp × Supp)} (h : X ⊆ Y) :
    profileClosure X ⊆ profileClosure Y := by
  rintro y ⟨⟨a, ha, hg⟩, ⟨b, hb, hm⟩, ⟨c, hc, hd⟩⟩
  exact ⟨⟨a, h ha, hg⟩, ⟨b, h hb, hm⟩, ⟨c, h hc, hd⟩⟩

/-- The profile closure is idempotent: with extensivity and
monotonicity it is a closure operator, so the shell claim is a claim
about a genuine abstract domain. -/
theorem profileClosure_idem (X : Set (Supp × Supp)) :
    profileClosure (profileClosure X) = profileClosure X := by
  apply Set.Subset.antisymm
  · rintro y ⟨⟨a, ⟨⟨a', ha', hg'⟩, -, -⟩, hg⟩,
      ⟨b, ⟨-, ⟨b', hb', hm'⟩, -⟩, hm⟩, ⟨c, ⟨-, -, ⟨c', hc', hd'⟩⟩, hd⟩⟩
    exact ⟨⟨a', ha', hg.trans hg'⟩, ⟨b', hb', hm.trans hm'⟩,
      ⟨c', hc', hd.trans hd'⟩⟩
  · exact profileClosure_extensive (profileClosure X)

/-- The defect closure refines into the profile closure: the
conjectured shell sits inside the true one. -/
theorem defectClosure_le_profileClosure (X : Set (Supp × Supp)) :
    defectClosure X ⊆ profileClosure X := by
  rintro y ⟨x, hx, hg, hd⟩
  exact ⟨⟨x, hx, hg⟩, ⟨x, hx, defect_determines_merge y x hg hd⟩,
    ⟨x, hx, hd⟩⟩

/-- On singletons the shell and the defect closure agree: the defect
coordinate is exactly the shell's principal restriction. -/
theorem profileClosure_singleton (x : Supp × Supp) :
    profileClosure {x} = defectClosure {x} := by
  ext y
  simp only [profileClosure, defectClosure, Set.mem_singleton_iff,
    Set.mem_setOf_eq, exists_eq_left]
  exact ⟨fun ⟨hg, _, hd⟩ => ⟨hg, hd⟩,
    fun ⟨hg, hd⟩ => ⟨hg, defect_determines_merge y x hg hd, hd⟩⟩

/-- Every complete refinement of the cardinality closure keeps
singletons inside their defect class: on the principal basis the
defect coordinate is forced. -/
theorem complete_singleton_le_defect
    (η : Set (Supp × Supp) → Set (Supp × Supp))
    (hcard : ∀ X, η X ⊆ cardClosure X) (hc : MergeMeetComplete η)
    (x : Supp × Supp) : η {x} ⊆ defectClosure {x} :=
  profileClosure_singleton x ▸ complete_le_profileClosure η hcard hc {x}

/-- The countermodel pair with equal supports: grades `(2, 2)`, merge
grade `2`, meet grade `2`. -/
def pairA : Supp × Supp := ({0, 1}, {0, 1})

/-- The countermodel pair with nested supports: grades `(3, 1)`, merge
grade `3`, meet grade `1`. -/
def pairB : Supp × Supp := ({0, 1, 2}, {0})

/-- The mixed pair: grades `(2, 2)` from `pairA`, merge grade `3` and
meet grade `1` from `pairB`, defect triple `(2, 2, 1)` matching
neither. -/
def mixed : Supp × Supp := ({0, 1}, {1, 2})

theorem mixed_mem_profileClosure :
    mixed ∈ profileClosure {pairA, pairB} :=
  ⟨⟨pairA, Set.mem_insert _ _, by decide⟩,
    ⟨pairB, Set.mem_insert_of_mem _ rfl, by decide⟩,
    ⟨pairB, Set.mem_insert_of_mem _ rfl, by decide⟩⟩

theorem mixed_not_mem_defectClosure :
    mixed ∉ defectClosure {pairA, pairB} := by
  rintro ⟨x, hx, hg, hd⟩
  rcases hx with rfl | hx
  · exact absurd hd (by decide)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact absurd hg (by decide)

/-- The defect closure is NOT the complete shell: the profile closure
is a complete refinement of the cardinality closure that escapes it on
a two-element set. This refutes the brief's proposed
`binary_defect_is_complete_shell` (its shell-minimality clause);
`complete_le_profileClosure` supplies the corrected shell. -/
theorem defectClosure_not_shell :
    ¬ (∀ η, (∀ X, η X ⊆ cardClosure X) → MergeMeetComplete η →
      ∀ X, η X ⊆ defectClosure X) := by
  intro h
  exact mixed_not_mem_defectClosure
    (h profileClosure profileClosure_le_cardClosure
      profileClosure_complete _ mixed_mem_profileClosure)

/-! ## H3: least majorants do not compose -/

/-- The absorption composite: merge after meet against the left
input. -/
def absorbOp (x : Supp × Supp) : Supp := (x.1 ∩ x.2) ∪ x.1

theorem absorb_eq_left (x : Supp × Supp) : absorbOp x = x.1 := by
  ext s
  simp only [absorbOp, Finset.mem_union, Finset.mem_inter]
  tauto

/-- The left projection is the least majorant of the absorption
composite. -/
theorem absorb_tight : Tight2 (fun g => g.1) absorbOp := by
  intro g
  exact ⟨(evens g.1, odds g.2), by simp [gradePair],
    by rw [absorb_eq_left]; simp⟩

/-- Composing the least majorants of meet and merge yields
`m + min m n`: sound for the absorption composite, but strictly above
its least majorant `m` at grade `(1, 1)`. Leastness is not
compositional; a composite classifier obtained by substitution stays
sound and loses leastness. -/
theorem composed_majorants_not_least :
    Sound2 (fun g => g.1 + min g.1 g.2) absorbOp ∧
      ∃ x, (absorbOp x).card + 1 ≤ x.1.card + min x.1.card x.2.card := by
  refine ⟨fun x => ?_, ⟨({0}, {0}), by decide⟩⟩
  rw [absorb_eq_left]
  exact Nat.le_add_right _ _

/-! ## H4: the transport polarity

`Transports F op p` is the program's transport relation: the
classifier premise at the input grades yields the predicate at the
actual output grade. Downward-closed predicates are transported by
every sound classifier; conversely, a predicate transported by every
classified difference instance is downward closed, so the universally
transported predicates are exactly the downward-closed ones. Ordinary
Pol-Inv preservation is a different relation: insert is isotone and
does not preserve downsets. -/

/-- A downward-closed predicate on the grade. The wire predicate's
grade half is the shipped instance. -/
def Downward (p : ℕ → Prop) : Prop := ∀ ⦃r s⦄, r ≤ s → p s → p r

/-- The transport relation: the classifier premise entails the
predicate at the actual output grade. -/
def Transports (F : ℕ × ℕ → ℕ) (op : Supp × Supp → Supp)
    (p : ℕ → Prop) : Prop :=
  ∀ x, p (F (gradePair x)) → p ((op x).card)

theorem downward_transports {p : ℕ → Prop} (hp : Downward p)
    {F : ℕ × ℕ → ℕ} {op : Supp × Supp → Supp} (hF : Sound2 F op) :
    Transports F op p :=
  fun x h => hp (hF x) h

/-- The reverse direction rides the difference interval witnesses: a
predicate transported by every classified difference instance is
downward closed. -/
theorem downward_of_transports_diff {p : ℕ → Prop}
    (h : Transports (fun g => g.1) diffOp p) : Downward p := by
  intro r s hrs hps
  obtain ⟨x, hx, hcard⟩ := diff_interval s (s - r) r hrs (by omega)
  have hgrade : p ((gradePair x).1) := by rw [hx]; exact hps
  have := h x hgrade
  rwa [hcard] at this

/-- The polarity collapsed at the universal class: the predicates
transported by every sound classified operation are exactly the
downward-closed predicates. -/
theorem transports_all_iff_downward (p : ℕ → Prop) :
    (∀ F op, Sound2 F op → Transports F op p) ↔ Downward p :=
  ⟨fun h => downward_of_transports_diff (h _ _ diff_sound),
    fun hp _ _ hF => downward_transports hp hF⟩

/-- Ordinary Pol-Inv preservation is a different relation: `n = 0` is
downward closed, insert's grade action `n + 1` is isotone, and plain
preservation fails. -/
theorem plain_preservation_differs :
    ∃ p : ℕ → Prop, Downward p ∧ Monotone (· + 1) ∧
      ¬ ∀ n, p n → p (n + 1) :=
  ⟨(· = 0), fun _ _ hrs hs => by omega, fun _ _ h => Nat.succ_le_succ h,
    fun h => by simpa using h 0 rfl⟩

/-! ## ContractMin: the classifier split's statement shapes

The shipped inheritance theorems contract from the left only. The
least majorants license two new shapes: either-input inheritance for
meet and roster-side inheritance for restrict (restriction intersects
the support with the roster, so both are instances of the minimum
contract). Difference keeps the left contract; the right-side pin
refuses the fourth shape. -/

theorem meet_grade_le_left (A B : Supp) : (A ∩ B).card ≤ A.card :=
  Finset.card_le_card Finset.inter_subset_left

theorem meet_grade_le_right (A B : Supp) : (A ∩ B).card ≤ B.card :=
  Finset.card_le_card Finset.inter_subset_right

/-- Either-input inheritance for meet: the ContractMin shape. New
relative to the shipped left-only theorem. -/
theorem meet_ok_of_either {p : ℕ → Prop} (hp : Downward p)
    (A B : Supp) (h : p A.card ∨ p B.card) : p ((A ∩ B).card) :=
  h.elim (hp (meet_grade_le_left A B)) (hp (meet_grade_le_right A B))

/-- Roster-side inheritance for restrict: a small roster creates
admissibility with no premise on the source grade. -/
theorem restrict_ok_of_roster {p : ℕ → Prop} (hp : Downward p)
    (A roster : Supp) (h : p roster.card) : p ((A ∩ roster).card) :=
  hp (meet_grade_le_right A roster) h

/-- The refusal pin: no right-side inheritance for difference. -/
theorem difference_no_right_inheritance :
    ∃ p : ℕ → Prop, Downward p ∧
      ∃ A B : Supp, p B.card ∧ ¬ p ((A \ B).card) :=
  ⟨(· ≤ 0), fun _ _ hrs hs => le_trans hrs hs, {0}, ∅, by decide,
    by decide⟩

/-! ## The ternary profile: regions, realizability, the sharp bound

The prompt's P4 left the pairwise-profile ternary majorant's
leastness as a bounded conjecture, checked only at capped universes.
The Venn-region parametrization retires it: the seven region sizes
determine everything, every nonnegative region assignment is
realizable over an unbounded station space, and the union grade is
increasing in the triple-intersection coordinate, so the sharp bound
`s1 + s2 + s3 - p12 - p13 - p23 + min(p12, p13, p23)` is attained at
the top of the feasible interval for every realizable profile. -/

/-- The k-th residue block: `n` stations congruent to `k` mod 7. -/
def block (k n : ℕ) : Supp :=
  (Finset.range n).map
    ⟨fun i => 7 * i + k, fun _ _ h => by dsimp only at h; omega⟩

@[simp] theorem mem_block {k n x : ℕ} :
    x ∈ block k n ↔ ∃ i < n, 7 * i + k = x := by
  simp [block]

/-- Region blocks over an index set: the union of the blocks named by
`s`, with sizes given by `r`. Distinct indices give disjoint blocks,
so index algebra computes every intersection, union, and
cardinality. -/
def blocksOf (r : Fin 7 → ℕ) (s : Finset (Fin 7)) : Supp :=
  s.biUnion fun k => block k.1 (r k)

theorem mem_blocksOf {r : Fin 7 → ℕ} {s : Finset (Fin 7)} {x : ℕ} :
    x ∈ blocksOf r s ↔ ∃ k ∈ s, x % 7 = k.1 ∧ x / 7 < r k := by
  simp only [blocksOf, Finset.mem_biUnion, mem_block]
  constructor
  · rintro ⟨k, hk, i, hi, rfl⟩
    have := k.isLt
    exact ⟨k, hk, by omega, by omega⟩
  · rintro ⟨k, hk, h1, h2⟩
    exact ⟨k, hk, x / 7, h2, by omega⟩

theorem blocksOf_inter (r : Fin 7 → ℕ) (s t : Finset (Fin 7)) :
    blocksOf r s ∩ blocksOf r t = blocksOf r (s ∩ t) := by
  ext x
  simp only [Finset.mem_inter, mem_blocksOf]
  constructor
  · rintro ⟨⟨k, hk, h1, h2⟩, ⟨k', hk', h1', h2'⟩⟩
    have hkk : k = k' := Fin.val_injective (by omega)
    subst hkk
    exact ⟨k, ⟨hk, hk'⟩, h1, h2⟩
  · rintro ⟨k, ⟨hks, hkt⟩, h1, h2⟩
    exact ⟨⟨k, hks, h1, h2⟩, ⟨k, hkt, h1, h2⟩⟩

theorem blocksOf_union (r : Fin 7 → ℕ) (s t : Finset (Fin 7)) :
    blocksOf r s ∪ blocksOf r t = blocksOf r (s ∪ t) := by
  ext x
  simp only [Finset.mem_union, mem_blocksOf]
  constructor
  · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    exacts [⟨k, Or.inl hk, h⟩, ⟨k, Or.inr hk, h⟩]
  · rintro ⟨k, hk | hk, h⟩
    exacts [Or.inl ⟨k, hk, h⟩, Or.inr ⟨k, hk, h⟩]

theorem blocksOf_card (r : Fin 7 → ℕ) (s : Finset (Fin 7)) :
    (blocksOf r s).card = ∑ k ∈ s, r k := by
  rw [blocksOf, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun k _ => by simp [block]
  · intro k _ k' _ hkk'
    simp only [Finset.disjoint_left, mem_block]
    rintro a ⟨i, hi, rfl⟩ ⟨j, hj, h⟩
    have := k.isLt
    have := k'.isLt
    exact hkk' (Fin.val_injective (by omega))

set_option maxHeartbeats 800000 in
-- The region witness threads seven decide-checked index-set rewrites
-- through one elaboration; the default budget is tight.
/-- The Venn-region witness: any seven region sizes are realized by
three finite supports, exactly. Stated additively, with no
hypotheses; every profile statement below is a corollary. -/
theorem triple_regions (ra rb rc rab rac rbc t : ℕ) :
    ∃ A B C : Supp,
      A.card = ra + rab + rac + t ∧
      B.card = rb + rab + rbc + t ∧
      C.card = rc + rac + rbc + t ∧
      (A ∩ B).card = rab + t ∧
      (A ∩ C).card = rac + t ∧
      (B ∩ C).card = rbc + t ∧
      (A ∩ B ∩ C).card = t ∧
      (A ∪ B ∪ C).card = ra + rb + rc + rab + rac + rbc + t := by
  set r : Fin 7 → ℕ := fun k => match k.1 with
    | 0 => t | 1 => ra | 2 => rb | 3 => rc | 4 => rab | 5 => rac
    | _ => rbc with hr
  have e0 : r 0 = t := rfl
  have e1 : r 1 = ra := rfl
  have e2 : r 2 = rb := rfl
  have e3 : r 3 = rc := rfl
  have e4 : r 4 = rab := rfl
  have e5 : r 5 = rac := rfl
  have e6 : r 6 = rbc := rfl
  refine ⟨blocksOf r {0, 1, 4, 5}, blocksOf r {0, 2, 4, 6},
    blocksOf r {0, 3, 5, 6}, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [blocksOf_card,
      show ({0, 1, 4, 5} : Finset (Fin 7))
        = insert 0 (insert 1 (insert 4 {5})) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      e0, e1, e4, e5]
    omega
  · rw [blocksOf_card,
      show ({0, 2, 4, 6} : Finset (Fin 7))
        = insert 0 (insert 2 (insert 4 {6})) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      e0, e2, e4, e6]
    omega
  · rw [blocksOf_card,
      show ({0, 3, 5, 6} : Finset (Fin 7))
        = insert 0 (insert 3 (insert 5 {6})) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      e0, e3, e5, e6]
    omega
  · rw [blocksOf_inter,
      show ({0, 1, 4, 5} : Finset (Fin 7)) ∩ {0, 2, 4, 6}
        = insert 0 {4} from by decide,
      blocksOf_card, Finset.sum_insert (by decide),
      Finset.sum_singleton, e0, e4]
    omega
  · rw [blocksOf_inter,
      show ({0, 1, 4, 5} : Finset (Fin 7)) ∩ {0, 3, 5, 6}
        = insert 0 {5} from by decide,
      blocksOf_card, Finset.sum_insert (by decide),
      Finset.sum_singleton, e0, e5]
    omega
  · rw [blocksOf_inter,
      show ({0, 2, 4, 6} : Finset (Fin 7)) ∩ {0, 3, 5, 6}
        = insert 0 {6} from by decide,
      blocksOf_card, Finset.sum_insert (by decide),
      Finset.sum_singleton, e0, e6]
    omega
  · rw [blocksOf_inter, blocksOf_inter,
      show (({0, 1, 4, 5} : Finset (Fin 7)) ∩ {0, 2, 4, 6}) ∩ {0, 3, 5, 6}
        = {0} from by decide,
      blocksOf_card, Finset.sum_singleton, e0]
  · rw [blocksOf_union, blocksOf_union,
      show (({0, 1, 4, 5} : Finset (Fin 7)) ∪ {0, 2, 4, 6}) ∪ {0, 3, 5, 6}
        = insert 0 (insert 1 (insert 2 (insert 3 (insert 4
            (insert 5 {6}))))) from by decide,
      blocksOf_card, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      e0, e1, e2, e3, e4, e5, e6]
    omega

/-- Ternary inclusion-exclusion, additive form. -/
theorem triple_modular (A B C : Supp) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card
      = A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (A ∪ B) C
  have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have e1 : (A ∪ B) ∩ C = A ∩ C ∪ B ∩ C :=
    Finset.union_inter_distrib_right A B C
  have e2 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [e1] at h2
  rw [e2] at h3
  omega

/-- Validity of the pairwise-profile majorant, additive form: no
triple of supports exceeds it. -/
theorem triple_union_le (A B C : Supp) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card
      ≤ A.card + B.card + C.card
        + min ((A ∩ B).card) (min ((A ∩ C).card) ((B ∩ C).card)) := by
  have hmod := triple_modular A B C
  have h12 : (A ∩ B ∩ C).card ≤ (A ∩ B).card :=
    Finset.card_le_card Finset.inter_subset_left
  have h13 : (A ∩ B ∩ C).card ≤ (A ∩ C).card :=
    Finset.card_le_card
      (Finset.inter_subset_inter Finset.inter_subset_left Finset.Subset.rfl)
  have h23 : (A ∩ B ∩ C).card ≤ (B ∩ C).card :=
    Finset.card_le_card
      (Finset.inter_subset_inter Finset.inter_subset_right Finset.Subset.rfl)
  omega

set_option maxHeartbeats 1600000 in
-- Seven omega discharges over min- and subtraction-heavy region
-- arithmetic share this declaration's budget.
/-- Attainment: every realizable pairwise profile attains the
majorant, with the triple grade at the smallest pairwise grade. -/
theorem triple_attained (s1 s2 s3 p12 p13 p23 : ℕ)
    (h1 : p12 + p13 ≤ s1 + min p12 (min p13 p23))
    (h2 : p12 + p23 ≤ s2 + min p12 (min p13 p23))
    (h3 : p13 + p23 ≤ s3 + min p12 (min p13 p23)) :
    ∃ A B C : Supp,
      A.card = s1 ∧ B.card = s2 ∧ C.card = s3 ∧
      (A ∩ B).card = p12 ∧ (A ∩ C).card = p13 ∧ (B ∩ C).card = p23 ∧
      (A ∩ B ∩ C).card = min p12 (min p13 p23) := by
  obtain ⟨A, B, C, c1, c2, c3, c12, c13, c23, ct, -⟩ :=
    triple_regions
      (s1 + min p12 (min p13 p23) - p12 - p13)
      (s2 + min p12 (min p13 p23) - p12 - p23)
      (s3 + min p12 (min p13 p23) - p13 - p23)
      (p12 - min p12 (min p13 p23))
      (p13 - min p12 (min p13 p23))
      (p23 - min p12 (min p13 p23))
      (min p12 (min p13 p23))
  exact ⟨A, B, C, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-- Realizability of a pairwise profile is exactly feasibility at the
top triple grade. -/
theorem tripleRealizable_iff (s1 s2 s3 p12 p13 p23 : ℕ) :
    (∃ A B C : Supp,
      A.card = s1 ∧ B.card = s2 ∧ C.card = s3 ∧
      (A ∩ B).card = p12 ∧ (A ∩ C).card = p13 ∧ (B ∩ C).card = p23)
    ↔ p12 + p13 ≤ s1 + min p12 (min p13 p23) ∧
      p12 + p23 ≤ s2 + min p12 (min p13 p23) ∧
      p13 + p23 ≤ s3 + min p12 (min p13 p23) := by
  constructor
  · rintro ⟨A, B, C, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have key : ∀ S T U : Supp,
        (S ∩ T).card + (S ∩ U).card ≤ S.card + (S ∩ T ∩ U).card := by
      intro S T U
      have h := Finset.card_union_add_card_inter (S ∩ T) (S ∩ U)
      have hsub : (S ∩ T) ∪ (S ∩ U) ⊆ S := by
        intro x hx
        rcases Finset.mem_union.mp hx with h' | h' <;>
          exact (Finset.mem_inter.mp h').1
      have hint : (S ∩ T) ∩ (S ∩ U) = S ∩ T ∩ U := by
        ext x
        simp only [Finset.mem_inter]
        tauto
      rw [hint] at h
      have := Finset.card_le_card hsub
      omega
    have k1 := key A B C
    have k2 := key B A C
    have k3 := key C A B
    have eb : B ∩ A ∩ C = A ∩ B ∩ C := by
      ext x; simp only [Finset.mem_inter]; tauto
    have ec : C ∩ A ∩ B = A ∩ B ∩ C := by
      ext x; simp only [Finset.mem_inter]; tauto
    have eba : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
    have eca : (C ∩ A).card = (A ∩ C).card := by rw [Finset.inter_comm]
    have ecb : (C ∩ B).card = (B ∩ C).card := by rw [Finset.inter_comm]
    rw [eb] at k2
    rw [ec] at k3
    rw [eba] at k2
    rw [eca, ecb] at k3
    have h12 : (A ∩ B ∩ C).card ≤ (A ∩ B).card :=
      Finset.card_le_card Finset.inter_subset_left
    have h13 : (A ∩ B ∩ C).card ≤ (A ∩ C).card :=
      Finset.card_le_card
        (Finset.inter_subset_inter Finset.inter_subset_left Finset.Subset.rfl)
    have h23 : (A ∩ B ∩ C).card ≤ (B ∩ C).card :=
      Finset.card_le_card
        (Finset.inter_subset_inter Finset.inter_subset_right Finset.Subset.rfl)
    omega
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨A, B, C, c1, c2, c3, c12, c13, c23, -⟩ :=
      triple_attained s1 s2 s3 p12 p13 p23 h1 h2 h3
    exact ⟨A, B, C, c1, c2, c3, c12, c13, c23⟩

/-- The pairwise profile does not determine the union grade: the
triangle and the star share all six pairwise data and differ at the
union. Kernel-checked replacement prompt's P4
witnesses. -/
theorem pairwiseProfile_incomplete :
    ∃ A B C A' B' C' : Supp,
      A.card = A'.card ∧ B.card = B'.card ∧ C.card = C'.card ∧
      (A ∩ B).card = (A' ∩ B').card ∧
      (A ∩ C).card = (A' ∩ C').card ∧
      (B ∩ C).card = (B' ∩ C').card ∧
      (A ∪ B ∪ C).card ≠ (A' ∪ B' ∪ C').card :=
  ⟨{0, 1}, {0, 2}, {1, 2}, {0, 1}, {0, 2}, {0, 3}, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-! ## Forward completeness: the fibers are full, the shell is the identity

Typed forward completeness asks that the image of every refined input
set be closed under the output grade saturation. Both the cardinality
closure and the defect closure are forward complete for merge and
meet, because every grade fiber is fully reachable from every block:
no forward refinement is needed at all, while the backward shell
strictly refines (`cardClosure_incomplete`, `defectClosure_not_shell`).
This upgrades the intake's hand-verified F1/F2 to kernel-checked
statements. -/

/-- Output saturation by grade. -/
def gradeSat (Y : Set Supp) : Set Supp := {v | ∃ w ∈ Y, v.card = w.card}

/-- Typed forward completeness of an input refinement for one
operation: the image of every refined input set is grade-closed. -/
def ForwardCompleteFor (f : Supp × Supp → Supp)
    (η : Set (Supp × Supp) → Set (Supp × Supp)) : Prop :=
  ∀ X, gradeSat (f '' η X) ⊆ f '' η X

/-- Merge fiber surjectivity: every support of the right grade is a
merge of a pair with prescribed grade pair and meet grade. -/
theorem exists_pair_merge (a b d : ℕ) (hda : d ≤ a) (hdb : d ≤ b)
    (v : Supp) (hv : v.card + d = a + b) :
    ∃ x : Supp × Supp,
      gradePair x = (a, b) ∧ meetGrade x = d ∧ mergeOp x = v := by
  have hav : a ≤ v.card := by omega
  obtain ⟨A, hAv, hA⟩ := Finset.exists_subset_card_eq hav
  have hdA : d ≤ A.card := by omega
  obtain ⟨D, hDA, hD⟩ := Finset.exists_subset_card_eq hdA
  have hdisj : Disjoint (v \ A) D :=
    Finset.disjoint_of_subset_right hDA Finset.sdiff_disjoint
  have hcards : (v \ A).card + A.card = v.card :=
    Finset.card_sdiff_add_card_eq_card hAv
  have hB : (v \ A ∪ D).card = b := by
    rw [Finset.card_union_of_disjoint hdisj]
    omega
  refine ⟨(A, v \ A ∪ D), ?_, ?_, ?_⟩
  · simp [gradePair, hA, hB]
  · have hmeet : A ∩ (v \ A ∪ D) = D := by
      rw [Finset.inter_union_distrib_left, Finset.inter_sdiff_self,
        Finset.empty_union, Finset.inter_eq_right.mpr hDA]
    simp [meetGrade, meetOp, hmeet, hD]
  · change A ∪ (v \ A ∪ D) = v
    rw [← Finset.union_assoc, Finset.union_sdiff_of_subset hAv,
      Finset.union_eq_left.mpr (hDA.trans hAv)]

/-- `n` fresh stations above every member of `v`, left parity. -/
def freshLeft (v : Supp) (n : ℕ) : Supp :=
  (Finset.range n).map
    ⟨fun i => v.sup id + 1 + 2 * i, fun _ _ h => by dsimp only at h; omega⟩

/-- `n` fresh stations above every member of `v`, right parity. -/
def freshRight (v : Supp) (n : ℕ) : Supp :=
  (Finset.range n).map
    ⟨fun i => v.sup id + 2 + 2 * i, fun _ _ h => by dsimp only at h; omega⟩

theorem freshLeft_disjoint (v : Supp) (n : ℕ) :
    Disjoint v (freshLeft v n) := by
  simp only [Finset.disjoint_left, freshLeft, Finset.mem_map,
    Finset.mem_range, Function.Embedding.coeFn_mk]
  rintro a ha ⟨i, _, h⟩
  have := Finset.le_sup (f := id) ha
  simp only [id] at this
  omega

theorem freshRight_disjoint (v : Supp) (n : ℕ) :
    Disjoint v (freshRight v n) := by
  simp only [Finset.disjoint_left, freshRight, Finset.mem_map,
    Finset.mem_range, Function.Embedding.coeFn_mk]
  rintro a ha ⟨i, _, h⟩
  have := Finset.le_sup (f := id) ha
  simp only [id] at this
  omega

/-- Meet fiber surjectivity: every support small enough is the meet
of a pair with prescribed grade pair. -/
theorem exists_pair_meet (a b : ℕ) (v : Supp) (hva : v.card ≤ a)
    (hvb : v.card ≤ b) :
    ∃ x : Supp × Supp, gradePair x = (a, b) ∧ meetOp x = v := by
  refine ⟨(v ∪ freshLeft v (a - v.card), v ∪ freshRight v (b - v.card)),
    ?_, ?_⟩
  · have hA : (v ∪ freshLeft v (a - v.card)).card = a := by
      rw [Finset.card_union_of_disjoint (freshLeft_disjoint v _)]
      simp [freshLeft]
      omega
    have hB : (v ∪ freshRight v (b - v.card)).card = b := by
      rw [Finset.card_union_of_disjoint (freshRight_disjoint v _)]
      simp [freshRight]
      omega
    simp [gradePair, hA, hB]
  · change (v ∪ freshLeft v (a - v.card)) ∩ (v ∪ freshRight v (b - v.card))
      = v
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hL | hL, hR | hR⟩
      · exact hL
      · exact hL
      · exact hR
      · exfalso
        simp only [freshLeft, freshRight, Finset.mem_map,
          Finset.mem_range, Function.Embedding.coeFn_mk] at hL hR
        obtain ⟨i, _, rfl⟩ := hL
        obtain ⟨j, _, hj⟩ := hR
        omega
    · intro hv
      exact ⟨Or.inl hv, Or.inl hv⟩

/-- The defect closure is forward complete for merge and meet: every
block's image is a full grade fiber. -/
theorem defectClosure_forwardComplete :
    ForwardCompleteFor mergeOp defectClosure ∧
      ForwardCompleteFor meetOp defectClosure := by
  constructor
  · rintro X v ⟨_, ⟨y, ⟨x, hx, hg, hd⟩, rfl⟩, hcard⟩
    have hmody := grade_modular y.1 y.2
    have hmodx := grade_modular x.1 x.2
    have hg1 : y.1.card = x.1.card := congrArg Prod.fst hg
    have hg2 : y.2.card = x.2.card := congrArg Prod.snd hg
    have hda : meetGrade x ≤ x.1.card := meet_grade_le_left x.1 x.2
    have hdb : meetGrade x ≤ x.2.card := meet_grade_le_right x.1 x.2
    have hv : v.card + meetGrade x = x.1.card + x.2.card := by
      simp only [meetGrade, meetOp, mergeOp] at *
      omega
    obtain ⟨z, hz1, hz2, hz3⟩ :=
      exists_pair_merge x.1.card x.2.card (meetGrade x) hda hdb v hv
    exact ⟨z, ⟨x, hx, hz1, hz2⟩, hz3⟩
  · rintro X v ⟨_, ⟨y, ⟨x, hx, hg, hd⟩, rfl⟩, hcard⟩
    have hg1 : y.1.card = x.1.card := congrArg Prod.fst hg
    have hg2 : y.2.card = x.2.card := congrArg Prod.snd hg
    have hva : v.card ≤ x.1.card := by
      have := meet_grade_le_left y.1 y.2
      simp only [meetGrade, meetOp] at *
      omega
    have hvb : v.card ≤ x.2.card := by
      have := meet_grade_le_right y.1 y.2
      simp only [meetGrade, meetOp] at *
      omega
    obtain ⟨z, hz1, hz2⟩ := exists_pair_meet x.1.card x.2.card v hva hvb
    have hzd : meetGrade z = meetGrade x := by
      have : meetGrade z = v.card := by simp [meetGrade, hz2]
      simp only [meetGrade, meetOp] at *
      omega
    exact ⟨z, ⟨x, hx, hz1, hzd⟩, hz2⟩

/-- The cardinality closure is already forward complete for merge and
meet: the forward shell is the identity refinement, while the
backward shell strictly refines. -/
theorem cardClosure_forwardComplete :
    ForwardCompleteFor mergeOp cardClosure ∧
      ForwardCompleteFor meetOp cardClosure := by
  constructor
  · rintro X v ⟨_, ⟨y, ⟨x, hx, hg⟩, rfl⟩, hcard⟩
    have hmody := grade_modular y.1 y.2
    have hg1 : y.1.card = x.1.card := congrArg Prod.fst hg
    have hg2 : y.2.card = x.2.card := congrArg Prod.snd hg
    have hda : (y.1 ∩ y.2).card ≤ x.1.card := by
      have := meet_grade_le_left y.1 y.2
      omega
    have hdb : (y.1 ∩ y.2).card ≤ x.2.card := by
      have := meet_grade_le_right y.1 y.2
      omega
    have hv : v.card + (y.1 ∩ y.2).card = x.1.card + x.2.card := by
      simp only [mergeOp] at *
      omega
    obtain ⟨z, hz1, _, hz3⟩ :=
      exists_pair_merge x.1.card x.2.card ((y.1 ∩ y.2).card) hda hdb v hv
    exact ⟨z, ⟨x, hx, hz1⟩, hz3⟩
  · rintro X v ⟨_, ⟨y, ⟨x, hx, hg⟩, rfl⟩, hcard⟩
    have hg1 : y.1.card = x.1.card := congrArg Prod.fst hg
    have hg2 : y.2.card = x.2.card := congrArg Prod.snd hg
    have hva : v.card ≤ x.1.card := by
      have := meet_grade_le_left y.1 y.2
      simp only [meetOp] at *
      omega
    have hvb : v.card ≤ x.2.card := by
      have := meet_grade_le_right y.1 y.2
      simp only [meetOp] at *
      omega
    obtain ⟨z, hz1, hz2⟩ := exists_pair_meet x.1.card x.2.card v hva hvb
    exact ⟨z, ⟨x, hx, hz1⟩, hz2⟩

/-- The forward/backward asymmetry, in one statement: the grade-pair
abstraction needs no forward refinement, and it is backward
incomplete. -/
theorem forward_backward_asymmetry :
    (ForwardCompleteFor mergeOp cardClosure ∧
      ForwardCompleteFor meetOp cardClosure) ∧
      ¬ CompleteFor mergeOp cardClosure :=
  ⟨cardClosure_forwardComplete, cardClosure_incomplete⟩

/-! ## The generic Cartesian layer and the equivariance engine

The profile closure is an instance of a generic construction: the
Cartesian (independent-attribute) closure of an observable family,
the reduced product of the observable kernels. Independent witnesses
collapse to a joint witness on singletons, generically. The
equivariance lemma is the reusable engine the intake asked to
mechanize directly: images of orbit-saturated sets under equivariant
maps are orbit-saturated, with only a monoid action spent. -/

section Cart

variable {α : Type*} {ι : Type*} {β : ι → Type*}

/-- The Cartesian closure of an observable family: each observable
matched by some element, witnesses free to differ. -/
def cartClosure (o : ∀ i, α → β i) (X : Set α) : Set α :=
  {y | ∀ i, ∃ x ∈ X, o i y = o i x}

/-- The joint-kernel closure: one witness for the whole tuple. -/
def jointClosure (o : ∀ i, α → β i) (X : Set α) : Set α :=
  {y | ∃ x ∈ X, ∀ i, o i y = o i x}

theorem jointClosure_subset_cartClosure (o : ∀ i, α → β i) (X : Set α) :
    jointClosure o X ⊆ cartClosure o X :=
  fun _ ⟨x, hx, h⟩ i => ⟨x, hx, h i⟩

/-- On singletons the independent witnesses collapse to a joint
witness. -/
theorem cartClosure_singleton (o : ∀ i, α → β i) (x : α) :
    cartClosure o {x} = jointClosure o {x} := by
  ext y
  simp [cartClosure, jointClosure]

theorem jointClosure_extensive (o : ∀ i, α → β i) (X : Set α) :
    X ⊆ jointClosure o X :=
  fun y hy => ⟨y, hy, fun _ => rfl⟩

theorem jointClosure_mono (o : ∀ i, α → β i) {X Y : Set α}
    (h : X ⊆ Y) : jointClosure o X ⊆ jointClosure o Y := by
  rintro y ⟨x, hx, hxy⟩
  exact ⟨x, h hx, hxy⟩

theorem jointClosure_idem (o : ∀ i, α → β i) (X : Set α) :
    jointClosure o (jointClosure o X) = jointClosure o X := by
  apply Set.Subset.antisymm
  · rintro y ⟨z, ⟨x, hx, hzx⟩, hyz⟩
    exact ⟨x, hx, fun i => (hyz i).trans (hzx i)⟩
  · exact jointClosure_extensive o (jointClosure o X)

theorem cartClosure_extensive (o : ∀ i, α → β i) (X : Set α) :
    X ⊆ cartClosure o X :=
  fun y hy _ => ⟨y, hy, rfl⟩

theorem cartClosure_mono (o : ∀ i, α → β i) {X Y : Set α} (h : X ⊆ Y) :
    cartClosure o X ⊆ cartClosure o Y := by
  intro y hy i
  obtain ⟨x, hx, hxy⟩ := hy i
  exact ⟨x, h hx, hxy⟩

theorem cartClosure_idem (o : ∀ i, α → β i) (X : Set α) :
    cartClosure o (cartClosure o X) = cartClosure o X := by
  apply Set.Subset.antisymm
  · intro y hy i
    obtain ⟨z, hz, hyz⟩ := hy i
    obtain ⟨x, hx, hzx⟩ := hz i
    exact ⟨x, hx, hyz.trans hzx⟩
  · exact cartClosure_extensive o (cartClosure o X)

end Cart

/-- The three observables of the binary support model, as an indexed
family. -/
inductive BinObs : Type
  | pair
  | mrg
  | mt

/-- Codomains of the three observables. -/
def binCod : BinObs → Type
  | .pair => ℕ × ℕ
  | .mrg => ℕ
  | .mt => ℕ

/-- The observable family itself. -/
def binObs : ∀ i, Supp × Supp → binCod i
  | .pair => gradePair
  | .mrg => mergeGrade
  | .mt => meetGrade

/-- The profile closure is the Cartesian closure of the observable
family: the shell is an instance of the generic layer. -/
theorem profileClosure_eq_cartClosure (X : Set (Supp × Supp)) :
    profileClosure X = cartClosure binObs X := by
  ext y
  constructor
  · rintro ⟨h1, h2, h3⟩ i
    cases i
    exacts [h1, h2, h3]
  · intro h
    exact ⟨h .pair, h .mrg, h .mt⟩

/-- The defect closure is the joint-kernel closure of the same
family. -/
theorem defectClosure_eq_jointClosure (X : Set (Supp × Supp)) :
    defectClosure X = jointClosure binObs X := by
  ext y
  constructor
  · rintro ⟨x, hx, hg, hd⟩
    refine ⟨x, hx, fun i => ?_⟩
    cases i
    exacts [hg, defect_determines_merge y x hg hd, hd]
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, h .pair, h .mt⟩

section Equivariant

variable {G α β : Type*} [Monoid G] [MulAction G α] [MulAction G β]

/-- Orbit saturation under a monoid action. -/
def orbitSat (G : Type*) [Monoid G] {α : Type*} [MulAction G α]
    (X : Set α) : Set α :=
  {y | ∃ g : G, ∃ x ∈ X, g • x = y}

/-- Images of orbit-saturated sets under equivariant maps are
orbit-saturated: the generic engine behind the fiber lemmas, at the
cost of a monoid action only. The orbit classifications that would
specialize it to the support model remain the residue; the
fiber lemmas above discharge the instances directly. -/
theorem image_orbitSat (f : α → β)
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (X : Set α) :
    f '' orbitSat G X = orbitSat G (f '' X) := by
  ext y
  constructor
  · rintro ⟨_, ⟨g, x, hx, rfl⟩, rfl⟩
    exact ⟨g, f x, ⟨x, hx, rfl⟩, (hf g x).symm⟩
  · rintro ⟨g, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨g • x, ⟨g, x, hx, rfl⟩, hf g x⟩

end Equivariant

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.GradeAbstraction.jointClosure_extensive' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.jointClosure_extensive

/-- info: 'MinervaOrder.GradeAbstraction.jointClosure_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.jointClosure_mono

/-- info: 'MinervaOrder.GradeAbstraction.jointClosure_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.jointClosure_idem

/-- info: 'MinervaOrder.GradeAbstraction.evens_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.evens_card

/-- info: 'MinervaOrder.GradeAbstraction.odds_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.odds_card

/-- info: 'MinervaOrder.GradeAbstraction.evens_disjoint_odds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.evens_disjoint_odds

/-- info: 'MinervaOrder.GradeAbstraction.evens_inter_evens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.evens_inter_evens

/-- info: 'MinervaOrder.GradeAbstraction.range_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.range_inter

/-- info: 'MinervaOrder.GradeAbstraction.tight_le_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.tight_le_sound

/-- info: 'MinervaOrder.GradeAbstraction.merge_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.merge_sound

/-- info: 'MinervaOrder.GradeAbstraction.merge_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.merge_tight

/-- info: 'MinervaOrder.GradeAbstraction.meet_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.meet_sound

/-- info: 'MinervaOrder.GradeAbstraction.meet_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.meet_tight

/-- info: 'MinervaOrder.GradeAbstraction.diff_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.diff_sound

/-- info: 'MinervaOrder.GradeAbstraction.diff_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.diff_tight

/-- info: 'MinervaOrder.GradeAbstraction.diff_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.diff_interval

/-- info: 'MinervaOrder.GradeAbstraction.diff_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.diff_lower

/-- info: 'MinervaOrder.GradeAbstraction.tight1_le_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.tight1_le_sound

/-- info: 'MinervaOrder.GradeAbstraction.insert_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.insert_sound

/-- info: 'MinervaOrder.GradeAbstraction.insert_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.insert_tight

/-- info: 'MinervaOrder.GradeAbstraction.grade_modular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.grade_modular

/--
info: 'MinervaOrder.GradeAbstraction.gradePair_incomplete_for_merge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.gradePair_incomplete_for_merge

/-- info: 'MinervaOrder.GradeAbstraction.defect_determines_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.defect_determines_merge

/-- info: 'MinervaOrder.GradeAbstraction.grade_not_join_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.grade_not_join_hom

/-- info: 'MinervaOrder.GradeAbstraction.grade_galois' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.grade_galois

/-- info: 'MinervaOrder.GradeAbstraction.bestTransformer_principal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.bestTransformer_principal

/-- info: 'MinervaOrder.GradeAbstraction.merge_bestTransformer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.merge_bestTransformer

/-- info: 'MinervaOrder.GradeAbstraction.meet_bestTransformer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.meet_bestTransformer

/-- info: 'MinervaOrder.GradeAbstraction.diff_bestTransformer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.diff_bestTransformer

/-- info: 'MinervaOrder.GradeAbstraction.grade_galois_unary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.grade_galois_unary

/-- info: 'MinervaOrder.GradeAbstraction.bestTransformer1_principal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.bestTransformer1_principal

/-- info: 'MinervaOrder.GradeAbstraction.insert_bestTransformer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.insert_bestTransformer

/-- info: 'MinervaOrder.GradeAbstraction.defectClosure_le_cardClosure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.defectClosure_le_cardClosure

/-- info: 'MinervaOrder.GradeAbstraction.profileClosure_le_cardClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.profileClosure_le_cardClosure

/-- info: 'MinervaOrder.GradeAbstraction.cardClosure_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.cardClosure_incomplete

/-- info: 'MinervaOrder.GradeAbstraction.defectClosure_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.defectClosure_complete

/-- info: 'MinervaOrder.GradeAbstraction.profileClosure_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.profileClosure_complete

/-- info: 'MinervaOrder.GradeAbstraction.complete_le_profileClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.complete_le_profileClosure

/-- info: 'MinervaOrder.GradeAbstraction.profileClosure_extensive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.profileClosure_extensive

/-- info: 'MinervaOrder.GradeAbstraction.profileClosure_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.profileClosure_mono

/-- info: 'MinervaOrder.GradeAbstraction.profileClosure_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.profileClosure_idem

/--
info: 'MinervaOrder.GradeAbstraction.defectClosure_le_profileClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.defectClosure_le_profileClosure

/-- info: 'MinervaOrder.GradeAbstraction.profileClosure_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.profileClosure_singleton

/-- info: 'MinervaOrder.GradeAbstraction.complete_singleton_le_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.complete_singleton_le_defect

/-- info: 'MinervaOrder.GradeAbstraction.mixed_mem_profileClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.mixed_mem_profileClosure

/-- info: 'MinervaOrder.GradeAbstraction.mixed_not_mem_defectClosure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.mixed_not_mem_defectClosure

/-- info: 'MinervaOrder.GradeAbstraction.defectClosure_not_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.defectClosure_not_shell

/-- info: 'MinervaOrder.GradeAbstraction.absorb_eq_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.absorb_eq_left

/-- info: 'MinervaOrder.GradeAbstraction.absorb_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.absorb_tight

/-- info: 'MinervaOrder.GradeAbstraction.composed_majorants_not_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.composed_majorants_not_least

/-- info: 'MinervaOrder.GradeAbstraction.downward_transports' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.downward_transports

/-- info: 'MinervaOrder.GradeAbstraction.downward_of_transports_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.downward_of_transports_diff

/-- info: 'MinervaOrder.GradeAbstraction.transports_all_iff_downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.transports_all_iff_downward

/-- info: 'MinervaOrder.GradeAbstraction.plain_preservation_differs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.plain_preservation_differs

/-- info: 'MinervaOrder.GradeAbstraction.meet_grade_le_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.meet_grade_le_left

/-- info: 'MinervaOrder.GradeAbstraction.meet_grade_le_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.meet_grade_le_right

/-- info: 'MinervaOrder.GradeAbstraction.meet_ok_of_either' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.meet_ok_of_either

/-- info: 'MinervaOrder.GradeAbstraction.restrict_ok_of_roster' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.restrict_ok_of_roster

/--
info: 'MinervaOrder.GradeAbstraction.difference_no_right_inheritance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.difference_no_right_inheritance

/-- info: 'MinervaOrder.GradeAbstraction.mem_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.mem_block

/-- info: 'MinervaOrder.GradeAbstraction.mem_blocksOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.mem_blocksOf

/-- info: 'MinervaOrder.GradeAbstraction.blocksOf_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.blocksOf_inter

/-- info: 'MinervaOrder.GradeAbstraction.blocksOf_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.blocksOf_union

/-- info: 'MinervaOrder.GradeAbstraction.blocksOf_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.blocksOf_card

/-- info: 'MinervaOrder.GradeAbstraction.triple_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.triple_regions

/-- info: 'MinervaOrder.GradeAbstraction.triple_modular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.triple_modular

/-- info: 'MinervaOrder.GradeAbstraction.triple_union_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.triple_union_le

/-- info: 'MinervaOrder.GradeAbstraction.triple_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.triple_attained

/-- info: 'MinervaOrder.GradeAbstraction.tripleRealizable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.tripleRealizable_iff

/-- info: 'MinervaOrder.GradeAbstraction.pairwiseProfile_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.pairwiseProfile_incomplete

/-- info: 'MinervaOrder.GradeAbstraction.exists_pair_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.exists_pair_merge

/-- info: 'MinervaOrder.GradeAbstraction.freshLeft_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.freshLeft_disjoint

/-- info: 'MinervaOrder.GradeAbstraction.freshRight_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.freshRight_disjoint

/-- info: 'MinervaOrder.GradeAbstraction.exists_pair_meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.exists_pair_meet

/-- info: 'MinervaOrder.GradeAbstraction.defectClosure_forwardComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.defectClosure_forwardComplete

/-- info: 'MinervaOrder.GradeAbstraction.cardClosure_forwardComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.cardClosure_forwardComplete

/-- info: 'MinervaOrder.GradeAbstraction.forward_backward_asymmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.forward_backward_asymmetry

/-- info: 'MinervaOrder.GradeAbstraction.jointClosure_subset_cartClosure' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.jointClosure_subset_cartClosure

/-- info: 'MinervaOrder.GradeAbstraction.cartClosure_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.cartClosure_singleton

/-- info: 'MinervaOrder.GradeAbstraction.cartClosure_extensive' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.cartClosure_extensive

/-- info: 'MinervaOrder.GradeAbstraction.cartClosure_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.cartClosure_mono

/-- info: 'MinervaOrder.GradeAbstraction.cartClosure_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.cartClosure_idem

/-- info: 'MinervaOrder.GradeAbstraction.profileClosure_eq_cartClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.profileClosure_eq_cartClosure

/-- info: 'MinervaOrder.GradeAbstraction.defectClosure_eq_jointClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.defectClosure_eq_jointClosure

/-- info: 'MinervaOrder.GradeAbstraction.image_orbitSat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.GradeAbstraction.image_orbitSat

end GradeAbstraction

end MinervaOrder

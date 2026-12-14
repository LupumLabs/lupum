/-
Dependent evidence over quotient effects (S448).

This file separates three claims which must not be conflated.

* `KernelDescent.Data` is the coherent kernel-pair action required before
  an occurrence-indexed family can be regarded as a family on a quotient.
  In ordinary Lean equality all loops act trivially.  This is family
  descent data, not a dependent Kleisli extension.
* `OccurrenceProduct` proves the equationwise finite-Set theorem: equal
  multiplicity of every variable gives a label-preserving occurrence
  equivalence, hence an equivalence of dependent occurrence products.
* `CollisionCompression` proves the exact laws recovered after the caller
  supplies a commutative idempotent associative merge in every result
  fiber.  The merge is lawful compression, not an inverse to provenance
  loss; a Boolean witness makes the latter refusal explicit.

The quotient-family effectivity theorem and displayed equation laws live
one layer above these elementary statements.  A monad lifting additionally
needs lifted unit, multiplication, and reindexing laws.
-/
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Defs

namespace MinervaOrder

namespace KernelDescent

/-- Coherent transport along the kernel pair of `q`.  This is the Set-level
descent datum carried by a representative-indexed family. -/
structure Data {A Q : Type*} (q : A → Q) where
  fiber : A → Type*
  transport : ∀ {a b : A}, q a = q b → fiber a → fiber b
  transport_refl : ∀ (a : A) (x : fiber a), transport rfl x = x
  transport_trans : ∀ {a b c : A} (h : q a = q b) (k : q b = q c)
    (x : fiber a), transport k (transport h x) = transport (h.trans k) x

/-- Ordinary Set-valued descent has no nontrivial monodromy over a loop.
This is the coherence condition that a raw permutation action can violate. -/
theorem transport_loop {A Q : Type*} {q : A → Q} (D : Data q)
    (a : A) (h : q a = q a) (x : D.fiber a) :
    D.transport h x = x := by
  rw [show h = rfl from Subsingleton.elim _ _]
  exact D.transport_refl a x

/-- Kernel transport is invertible; the inverse is transport along symmetry. -/
theorem transport_symm {A Q : Type*} {q : A → Q} (D : Data q)
    {a b : A} (h : q a = q b) (x : D.fiber a) :
  D.transport h.symm (D.transport h x) = x := by
  rw [D.transport_trans]
  exact transport_loop D a _ x

end KernelDescent

namespace OccurrenceProduct

/-- A finite set of labelled occurrences.  The labels are variables or
final outcomes; the occurrence type retains provenance and multiplicity. -/
structure Data (V : Type u) where
  Occ : Type v
  instFintypeOcc : Fintype Occ
  instDecidableEqOcc : DecidableEq Occ
  label : Occ → V

attribute [instance] Data.instFintypeOcc Data.instDecidableEqOcc

/-- The occurrences of one label. -/
abbrev Fiber {V : Type u} (t : Data.{u, v} V) (x : V) :=
  { o : t.Occ // t.label o = x }

/-- Multiplicity of a label in finite occurrence data. -/
def mult {V : Type u} [DecidableEq V] (t : Data.{u, v} V) (x : V) : Nat :=
  Fintype.card (Fiber t x)

/-- Independent Type-valued evidence at every occurrence. -/
def AggPi {V : Type u} (C : V → Type w) (t : Data.{u, v} V) : Type (max v w) :=
  (o : t.Occ) → C (t.label o)

instance aggPiFintype {V : Type u} (C : V → Type w) (t : Data.{u, v} V)
    [∀ o, Fintype (C (t.label o))] : Fintype (AggPi C t) :=
  inferInstanceAs (Fintype ((o : t.Occ) → C (t.label o)))

/-- The finite Boolean probe for one label; all other labels carry only
unit evidence. -/
def probe {V : Type u} [DecidableEq V] (x y : V) : Type :=
  if y = x then Bool else PUnit

instance probeFintype {V : Type u} [DecidableEq V] (x y : V) :
    Fintype (probe x y) := by
  unfold probe
  split <;> infer_instance

theorem card_aggPi_probe {V : Type u} [DecidableEq V]
    (t : Data.{u, v} V) (x : V) :
    Fintype.card (AggPi (probe x) t) = 2 ^ mult t x := by
  classical
  change Fintype.card ((o : t.Occ) → probe x (t.label o)) = _
  rw [Fintype.card_pi]
  have hcard (y : V) : Fintype.card (probe x y) = if y = x then 2 else 1 := by
    by_cases h : y = x <;> simp [probe, h]
  simp_rw [hcard]
  simp [Finset.prod_ite]
  simpa [mult, Fiber] using
    (Fintype.card_subtype (fun o : t.Occ => t.label o = x)).symm

/-- Equal multiplicities produce a label-preserving equivalence of all
occurrences.  Classical choice is isolated in the finite-cardinality
equivalences between each pair of label fibers. -/
noncomputable def occEquivOfMultEq {V : Type u} [DecidableEq V]
    (l r : Data.{u, v} V)
    (h : ∀ x, mult l x = mult r x) : l.Occ ≃ r.Occ := by
  classical
  exact Equiv.ofFiberEquiv (f := l.label) (g := r.label) fun x =>
    Fintype.equivOfCardEq (h x)

theorem occEquivOfMultEq_label {V : Type u} [DecidableEq V]
    (l r : Data.{u, v} V)
    (h : ∀ x, mult l x = mult r x) (o : l.Occ) :
    r.label (occEquivOfMultEq l r h o) = l.label o :=
  Equiv.ofFiberEquiv_map (f := l.label) (g := r.label) _ _

/-- A label-preserving occurrence equivalence reindexes arbitrary dependent
products. -/
noncomputable def piEquivOfOccEquiv {V : Type u} (C : V → Type w)
    (l r : Data.{u, v} V) (e : l.Occ ≃ r.Occ)
    (he : ∀ o, r.label (e o) = l.label o) : AggPi C l ≃ AggPi C r :=
  e.piCongr fun o => Equiv.cast (congrArg C (he o).symm)

/-- **Multiplicity sufficiency, equation by equation.**  Equal multiplicity
of every label is sufficient for an equivalence of occurrence products for
every dependent certificate family.  This theorem does not choose coherent
equivalences for a quotient congruence. -/
noncomputable def piEquivOfMultEq {V : Type u} [DecidableEq V] (C : V → Type w)
    (l r : Data.{u, v} V) (h : ∀ x, mult l x = mult r x) :
    AggPi C l ≃ AggPi C r :=
  piEquivOfOccEquiv C l r (occEquivOfMultEq l r h)
    (occEquivOfMultEq_label l r h)

/-- A label-preserving occurrence equivalence forces equal multiplicities. -/
theorem multEqOfOccEquiv {V : Type u} [DecidableEq V] (l r : Data.{u, v} V)
    (e : l.Occ ≃ r.Occ) (he : ∀ o, r.label (e o) = l.label o) :
    ∀ x, mult l x = mult r x := by
  classical
  intro x
  exact Fintype.card_congr {
    toFun := fun o => ⟨e o.1, (he o.1).trans o.2⟩
    invFun := fun o => ⟨e.symm o.1, by
      rw [← he (e.symm o.1), e.apply_symm_apply]
      exact o.2⟩
    left_inv := fun o => Subtype.ext (e.symm_apply_apply o.1)
    right_inv := fun o => Subtype.ext (e.apply_symm_apply o.1) }

/-- **Multiplicity necessity.**  If every small dependent certificate
assignment gives equivalent occurrence products, the Boolean probe forces
the multiplicity of every label to agree. -/
theorem multEqOfAllPiEquiv {V : Type u} [DecidableEq V]
    (l r : Data.{u, v} V)
    (h : ∀ C : V → Type, Nonempty (AggPi C l ≃ AggPi C r)) :
    ∀ x, mult l x = mult r x := by
  intro x
  obtain ⟨e⟩ := h (probe x)
  have hcard := Fintype.card_congr e
  rw [card_aggPi_probe, card_aggPi_probe] at hcard
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hcard

/-- The elementary equationwise characterization.  The right side asks
only for small certificate types; the forward construction itself works in
every universe by `piEquivOfMultEq`. -/
theorem multEq_iff_allPiEquiv {V : Type u} [DecidableEq V]
    (l r : Data.{u, v} V) :
    (∀ x, mult l x = mult r x) ↔
      (∀ C : V → Type, Nonempty (AggPi C l ≃ AggPi C r)) := by
  constructor
  · intro h C
    exact ⟨piEquivOfMultEq C l r h⟩
  · exact multEqOfAllPiEquiv l r

end OccurrenceProduct

namespace CollisionCompression

/-- A nonempty dependent sum from a nonempty base and nonempty fibers. -/
instance sigmaNonempty {Q : Type u} {P : Q → Type v} [Nonempty Q]
    [∀ q, Nonempty (P q)] : Nonempty (Sigma P) :=
  let q : Q := Classical.choice (inferInstance : Nonempty Q)
  ⟨⟨q, Classical.choice (inferInstance : Nonempty (P q))⟩⟩

/-- The join of a nonempty finite family.  `SemilatticeSup` supplies exactly
associativity, commutativity, and idempotence; no bottom is used. -/
def joinAll {ι X : Type*} [Fintype ι] [Nonempty ι] [SemilatticeSup X]
    (f : ι → X) : X :=
  Finset.univ.sup' Finset.univ_nonempty f

theorem joinAll_const {ι X : Type*} [Fintype ι] [Nonempty ι]
    [SemilatticeSup X] (x : X) : joinAll (ι := ι) (fun _ => x) = x := by
  exact Finset.sup'_const Finset.univ_nonempty x

/-- Finite joins flatten over a dependent provenance tree.  This is the
algebraic core of exact compressed bind composition. -/
theorem joinAll_sigma {Q : Type u} {P : Q → Type v} {X : Type w}
    [Fintype Q] [Nonempty Q] [∀ q, Fintype (P q)] [∀ q, Nonempty (P q)]
    [SemilatticeSup X] (f : (q : Q) → P q → X) :
    joinAll (fun qp : Sigma P => f qp.1 qp.2) =
      joinAll (fun q => joinAll (f q)) := by
  apply le_antisymm
  · apply Finset.sup'_le Finset.univ_nonempty
    intro qp _
    exact (Finset.le_sup' (f qp.1) (Finset.mem_univ qp.2)).trans
      (Finset.le_sup' (fun q => joinAll (f q)) (Finset.mem_univ qp.1))
  · apply Finset.sup'_le Finset.univ_nonempty
    intro q _
    apply Finset.sup'_le Finset.univ_nonempty
    intro p _
    exact Finset.le_sup' (fun qp : Sigma P => f qp.1 qp.2)
      (Finset.mem_univ ⟨q, p⟩)

/-- Evidence over unique outcomes. -/
abbrev QuotientEvidence {U : Type u} (C : U → Type v) :=
  (u : U) → C u

/-- Evidence over every provenance occurrence above each unique outcome. -/
abbrev ProvenanceEvidence {U : Type u} (C : U → Type v)
    (P : U → Type w) :=
  (u : U) → P u → C u

/-- Canonical one-way evidence map: copy the quotient certificate to every
provenance occurrence.  This is reindexing/precomposition. -/
def duplicate {U : Type u} {C : U → Type v} {P : U → Type w}
    (e : QuotientEvidence C) : ProvenanceEvidence C P :=
  fun u _ => e u

/-- Caller-supplied collision compression, pointwise in each result fiber. -/
def compress {U : Type u} {C : U → Type v} {P : U → Type w}
    [∀ u, SemilatticeSup (C u)] [∀ u, Fintype (P u)] [∀ u, Nonempty (P u)]
    (e : ProvenanceEvidence C P) : QuotientEvidence C :=
  fun u => joinAll (e u)

/-- **Exact return/retraction law.**  Duplicating quotient evidence and then
compressing returns the original evidence.  Idempotence is load-bearing. -/
theorem compress_duplicate {U : Type u} {C : U → Type v} {P : U → Type w}
    [∀ u, SemilatticeSup (C u)] [∀ u, Fintype (P u)] [∀ u, Nonempty (P u)]
    (e : QuotientEvidence C) : compress (P := P) (duplicate (P := P) e) = e := by
  funext u
  exact joinAll_const (ι := P u) (e u)

/-- **Exact composition law.**  Compressing a two-stage provenance tree is
the same as compressing its inner fibers and then its outer fibers. -/
theorem compress_sigma {U : Type u} {C : U → Type v} {Q : U → Type w}
    {P : (u : U) → Q u → Type x}
    [∀ u, SemilatticeSup (C u)] [∀ u, Fintype (Q u)] [∀ u, Nonempty (Q u)]
    [∀ u q, Fintype (P u q)] [∀ u q, Nonempty (P u q)]
    (e : (u : U) → (q : Q u) → P u q → C u) :
    compress (P := fun u => Sigma (P u))
        (fun u qp => e u qp.1 qp.2) =
      compress (P := Q) (fun u q => joinAll (e u q)) := by
  funext u
  exact joinAll_sigma (fun q p => e u q p)

/-- A merge-preserving evidence transformation commutes with finite
compression.  Such homomorphism laws are needed only when the evidence API
allows transformations between aggregation stages. -/
theorem map_joinAll {ι X Y : Type*} [Fintype ι] [Nonempty ι]
    [SemilatticeSup X] [SemilatticeSup Y] (g : X → Y)
    (g_sup : ∀ x y, g (x ⊔ y) = g x ⊔ g y) (f : ι → X) :
    g (joinAll f) = joinAll (g ∘ f) := by
  exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty g g_sup

/-- Compression is not provenance reconstruction.  Boolean disjunction
compresses `(false,true)` to `true`; duplicating that summary changes the
first occurrence. -/
theorem duplicate_compress_not_id :
    let e : Fin 2 → Bool := fun i => i = 1
    (fun _ : Fin 2 => joinAll e) ≠ e := by
  dsimp
  intro h
  have h0 := congrFun h 0
  norm_num at h0
  have h1 : (true : Bool) ≤ joinAll (fun i : Fin 2 => decide (i = 1)) := by
    exact Finset.le_sup' (fun i : Fin 2 => decide (i = 1))
      (Finset.mem_univ (1 : Fin 2))
  rw [h0] at h1
  exact (by decide : ¬ ((true : Bool) ≤ false)) h1

end CollisionCompression

end MinervaOrder

/-! The new theorem layer stays within the established Mathlib footprint. -/

/-- info: 'MinervaOrder.KernelDescent.transport_loop' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.KernelDescent.transport_loop

/-- info: 'MinervaOrder.KernelDescent.transport_symm' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.KernelDescent.transport_symm

/-- info: 'MinervaOrder.OccurrenceProduct.card_aggPi_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceProduct.card_aggPi_probe

/-- info: 'MinervaOrder.OccurrenceProduct.occEquivOfMultEq_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceProduct.occEquivOfMultEq_label

/-- info: 'MinervaOrder.OccurrenceProduct.piEquivOfMultEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceProduct.piEquivOfMultEq

/-- info: 'MinervaOrder.OccurrenceProduct.multEqOfOccEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceProduct.multEqOfOccEquiv

/-- info: 'MinervaOrder.OccurrenceProduct.multEqOfAllPiEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceProduct.multEqOfAllPiEquiv

/-- info: 'MinervaOrder.OccurrenceProduct.multEq_iff_allPiEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceProduct.multEq_iff_allPiEquiv

/-- info: 'MinervaOrder.CollisionCompression.joinAll_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CollisionCompression.joinAll_const

/-- info: 'MinervaOrder.CollisionCompression.joinAll_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CollisionCompression.joinAll_sigma

/-- info: 'MinervaOrder.CollisionCompression.compress_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CollisionCompression.compress_duplicate

/-- info: 'MinervaOrder.CollisionCompression.compress_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CollisionCompression.compress_sigma

/-- info: 'MinervaOrder.CollisionCompression.map_joinAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CollisionCompression.map_joinAll

/-- info: 'MinervaOrder.CollisionCompression.duplicate_compress_not_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CollisionCompression.duplicate_compress_not_id

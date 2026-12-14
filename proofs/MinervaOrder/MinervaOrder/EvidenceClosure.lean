/-
The evidence-closure calculus (S811 intake).

The report answers whether the S809 extractor-completeness
question is a chapter of abstract-interpretation completeness. Its
verdicts, mechanized here in their direct finite forms:

* The report's verdict places extractor completeness in Horn
  least-model theory, not shell theory. This module proves the
  generic Horn kernel that verdict rests on: the least Horn model
  over a finite fact universe exists by meet-closure of models, is
  reached by layered iteration within the fact count, and equals a
  sound target exactly when the target is derivable (the H1-A kernel
  form). Identifying the S809 closure pass with such a rule system is
  an owed instantiation, not a theorem of this module.
* Repairs compose: monotone inflationary families have a least common
  fixed point above every seed bounded by one (the meet of common
  fixed points); commuting closure operators compose to their join;
  a three-element chain refutes automatic commutation.
* Citation propagation is layered reachability: the synchronous layer
  at round `j` is the union of the first `j` relational images, and
  one round suffices uniformly over all seeds exactly when the square
  of the relation lies in its reflexive closure. A shortcut witness
  separates the exact round count from the longest simple path.
* Meet reflection is not backward completeness: backward completeness
  for a constant transformer always holds. Over all sound candidate
  rows, reflection is exactly diagonality of the optimum, equivalently
  forward completeness of the meet interior for the constant
  transformer at the optimum. The witnesses separating reflection from
  completeness for general transformers are kernel `decide`s.
* The fiber bridge: for the S809 `EvidenceFiber` layer, meet
  reflection holds for every sound extractor-row assignment exactly
  when the forced cuts are diagonal over the roster; diagonality is a
  sufficient condition for the shipped `MeetReflecting` hypothesis.

Statement discipline: every theorem is stated over the weakest
structure that carries it. The Horn kernel takes one finite fact type;
the repair calculus takes natural-valued rows for the least common
fixed point and a bare preorder for the commutation theorem; the meet
interior takes finite nonempty peer indices over natural-valued
vectors, where the frontier minimum is attained.

The module does not formalize an evidence language: the
evidence-monotonicity and bounded-support counterexamples, the AGRHF
audit criterion, and the dualized under-approximation shell theorems
remain with the report. Domain facts here never manufacture runs; the
fiber-realizability boundary of R-190 stands.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import MinervaOrder.FrontierRealizability

namespace MinervaOrder
namespace EvidenceClosure

/-! ## The Horn least-model kernel

Ground positive rules over one finite fact universe. Models are
meet-closed, so the least model exists as the meet of all models; the
layered iteration reaches it within the fact count. This is the exact
algebra behind any local repair pass: its completeness against a sound
semantic target is one inclusion, stated at the end of the section. -/

section Horn

variable {φ : Type*} [Fintype φ] [DecidableEq φ]

/-- A ground positive Horn rule: finitely many fact premises, one fact
head. Evidence premises are already grounded away. -/
structure HornRule (φ : Type*) where
  /-- The fact premises. -/
  body : Finset φ
  /-- The concluded fact. -/
  head : φ

variable (Γ : Finset (HornRule φ)) (X₀ : Finset φ)

/-- A Horn model above the seed: contains the seed and is closed under
every rule. -/
def IsHornModel (X : Finset φ) : Prop :=
  X₀ ⊆ X ∧ ∀ r ∈ Γ, r.body ⊆ X → r.head ∈ X

instance {X : Finset φ} : Decidable (IsHornModel Γ X₀ X) :=
  decidable_of_iff
    (X₀ ⊆ X ∧ ∀ r ∈ Γ, r.body ⊆ X → r.head ∈ X) Iff.rfl

omit [DecidableEq φ] in
theorem isHornModel_univ : IsHornModel Γ X₀ Finset.univ :=
  ⟨Finset.subset_univ _, fun r _ _ => Finset.mem_univ r.head⟩

omit [Fintype φ] in
/-- Models are meet-closed: the intersection of two models is a model.
The Horn shape is load-bearing; a disjunctive head breaks this. -/
theorem IsHornModel.inter {X Y : Finset φ} (hX : IsHornModel Γ X₀ X)
    (hY : IsHornModel Γ X₀ Y) : IsHornModel Γ X₀ (X ∩ Y) := by
  refine ⟨Finset.subset_inter hX.1 hY.1, fun r hr hbody => ?_⟩
  rw [Finset.subset_inter_iff] at hbody
  exact Finset.mem_inter.mpr
    ⟨hX.2 r hr hbody.1, hY.2 r hr hbody.2⟩

/-- The least Horn model: the meet of all models. -/
def hornClosure : Finset φ :=
  Finset.univ.filter fun f => ∀ X : Finset φ, IsHornModel Γ X₀ X → f ∈ X

theorem mem_hornClosure_iff {f : φ} :
    f ∈ hornClosure Γ X₀ ↔ ∀ X : Finset φ, IsHornModel Γ X₀ X → f ∈ X := by
  simp [hornClosure]

theorem hornClosure_subset {X : Finset φ} (hX : IsHornModel Γ X₀ X) :
    hornClosure Γ X₀ ⊆ X :=
  fun _ hf => (mem_hornClosure_iff Γ X₀).mp hf X hX

/-- **The least-model lemma.** The meet of all models is itself a
model, hence the least one. -/
theorem isHornModel_hornClosure : IsHornModel Γ X₀ (hornClosure Γ X₀) := by
  constructor
  · exact fun f hf => (mem_hornClosure_iff Γ X₀).mpr fun X hX => hX.1 hf
  · intro r hr hbody
    refine (mem_hornClosure_iff Γ X₀).mpr fun X hX => ?_
    exact hX.2 r hr (hbody.trans (hornClosure_subset Γ X₀ hX))

/-- One synchronous round: keep everything, add every applicable head. -/
def hornStep (X : Finset φ) : Finset φ :=
  X ∪ (Γ.filter fun r => r.body ⊆ X).image HornRule.head

omit [Fintype φ] in
theorem subset_hornStep {X : Finset φ} : X ⊆ hornStep Γ X :=
  Finset.subset_union_left

omit [Fintype φ] in
/-- The round recurrence: a fact enters the next round exactly when it
is already present or some rule with satisfied body concludes it. The
executable form of the Horn-rank recurrence. -/
theorem mem_hornStep_iff {X : Finset φ} {f : φ} :
    f ∈ hornStep Γ X ↔ f ∈ X ∨ ∃ r ∈ Γ, r.head = f ∧ r.body ⊆ X := by
  simp only [hornStep, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro (h | ⟨r, ⟨hr, hbody⟩, hhead⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r, hr, hhead, hbody⟩
  · rintro (h | ⟨r, hr, hhead, hbody⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r, ⟨hr, hbody⟩, hhead⟩

omit [Fintype φ] in
theorem hornStep_mono {X Y : Finset φ} (h : X ⊆ Y) :
    hornStep Γ X ⊆ hornStep Γ Y := by
  intro f hf
  rw [mem_hornStep_iff] at hf ⊢
  rcases hf with hf | ⟨r, hr, hhead, hbody⟩
  · exact Or.inl (h hf)
  · exact Or.inr ⟨r, hr, hhead, hbody.trans h⟩

/-- The synchronous layers. -/
def hornLayer : ℕ → Finset φ
  | 0 => X₀
  | n + 1 => hornStep Γ (hornLayer n)

omit [Fintype φ] in
theorem hornLayer_subset_succ (n : ℕ) :
    hornLayer Γ X₀ n ⊆ hornLayer Γ X₀ (n + 1) :=
  subset_hornStep Γ

omit [Fintype φ] in
theorem hornLayer_subset_of_le {m n : ℕ} (h : m ≤ n) :
    hornLayer Γ X₀ m ⊆ hornLayer Γ X₀ n := by
  induction n with
  | zero => exact Nat.le_zero.mp h ▸ subset_rfl
  | succ n ih =>
    rcases (by omega : m = n + 1 ∨ m ≤ n) with h' | h'
    · exact h' ▸ subset_rfl
    · exact (ih h').trans (hornLayer_subset_succ Γ X₀ n)

omit [Fintype φ] in
/-- Every layer sits inside every model: soundness of the iteration. -/
theorem hornLayer_subset_of_isHornModel {X : Finset φ}
    (hX : IsHornModel Γ X₀ X) (n : ℕ) : hornLayer Γ X₀ n ⊆ X := by
  induction n with
  | zero => exact hX.1
  | succ n ih =>
    intro f hf
    rcases (mem_hornStep_iff Γ).mp hf with hf | ⟨r, hr, hhead, hbody⟩
    · exact ih hf
    · exact hhead ▸ hX.2 r hr (hbody.trans ih)

theorem hornLayer_subset_hornClosure (n : ℕ) :
    hornLayer Γ X₀ n ⊆ hornClosure Γ X₀ :=
  hornLayer_subset_of_isHornModel Γ X₀ (isHornModel_hornClosure Γ X₀) n

omit [Fintype φ] in
/-- A stable layer is a model. -/
theorem isHornModel_of_stab {n : ℕ}
    (h : hornLayer Γ X₀ n = hornLayer Γ X₀ (n + 1)) :
    IsHornModel Γ X₀ (hornLayer Γ X₀ n) := by
  refine ⟨hornLayer_subset_of_le Γ X₀ (Nat.zero_le n), fun r hr hbody => ?_⟩
  rw [h]
  exact (mem_hornStep_iff Γ).mpr (Or.inr ⟨r, hr, rfl, hbody⟩)

omit [Fintype φ] in
theorem hornLayer_eq_of_stab_of_le {n m : ℕ}
    (h : hornLayer Γ X₀ n = hornLayer Γ X₀ (n + 1)) (hnm : n ≤ m) :
    hornLayer Γ X₀ m = hornLayer Γ X₀ n := by
  induction m with
  | zero =>
    have h0 : n = 0 := by omega
    rw [h0]
  | succ m ih =>
    rcases (by omega : n = m + 1 ∨ n ≤ m) with h' | h'
    · rw [h']
    · show hornStep Γ (hornLayer Γ X₀ m) = hornLayer Γ X₀ n
      rw [ih h']
      exact h.symm

omit [Fintype φ] in
private theorem le_card_hornLayer {n : ℕ}
    (h : ∀ k < n, hornLayer Γ X₀ k ≠ hornLayer Γ X₀ (k + 1)) :
    n ≤ (hornLayer Γ X₀ n).card := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr
        ⟨hornLayer_subset_succ Γ X₀ n, h n (Nat.lt_succ_self n)⟩)
    have := ih fun k hk => h k (hk.trans (Nat.lt_succ_self n))
    omega

/-- Stabilization within the fact count: the coarse sharp bound for
general Horn systems (strict growth spends one fact per round). -/
theorem exists_hornLayer_stab :
    ∃ n ≤ Fintype.card φ,
      hornLayer Γ X₀ n = hornLayer Γ X₀ (n + 1) := by
  by_contra hall
  have hall' : ∀ k ≤ Fintype.card φ,
      hornLayer Γ X₀ k ≠ hornLayer Γ X₀ (k + 1) :=
    fun k hk h => hall ⟨k, hk, h⟩
  have hcard := le_card_hornLayer Γ X₀
    (n := Fintype.card φ + 1) fun k hk => hall' k (by omega)
  have := Finset.card_le_univ (hornLayer Γ X₀ (Fintype.card φ + 1))
  omega

/-- **The iteration theorem.** The layered closure reaches the least
model within the fact count. -/
theorem hornClosure_eq_hornLayer_card :
    hornClosure Γ X₀ = hornLayer Γ X₀ (Fintype.card φ) := by
  obtain ⟨n, hn, hstab⟩ := exists_hornLayer_stab Γ X₀
  rw [hornLayer_eq_of_stab_of_le Γ X₀ hstab hn]
  refine le_antisymm
    (hornClosure_subset Γ X₀ (isHornModel_of_stab Γ X₀ hstab))
    (hornLayer_subset_hornClosure Γ X₀ n)

/-- **The H1-A kernel form.** Against a sound target (a model), the
closure computes the target exactly when the target is derivable:
soundness gives one inclusion for free, completeness is the other. -/
theorem hornClosure_eq_iff {T : Finset φ} (hT : IsHornModel Γ X₀ T) :
    hornClosure Γ X₀ = T ↔ T ⊆ hornClosure Γ X₀ := by
  constructor
  · exact fun h => h ▸ subset_rfl
  · exact fun h => le_antisymm (hornClosure_subset Γ X₀ hT) h

end Horn

/-! ## Repairs and the least common fixed point

Monotone inflationary repair families over natural-valued rows: the
common fixed points above a bounded seed are meet-closed, so the least
common repair exists. Commuting closure operators compose to their
join; the three-element chain refutes automatic commutation, so the
meet construction is the general modular form. -/

section Repairs

variable {ι κ : Type*} (c : κ → (ι → ℕ) → (ι → ℕ))

/-- A common fixed point of the repair family. -/
def IsCommonFix (z : ι → ℕ) : Prop := ∀ j, c j z = z

/-- The least common repair: the pointwise meet of the common fixed
points above the seed. Meaningful only when the seed admits a common
fixed-point upper bound; every theorem below carries that witness. A
family with no fixed point at all (pointwise successor) leaves the
defining set empty, where `sInf` degenerates and no guarantee is
stated. -/
noncomputable def commonClose (x : ι → ℕ) : ι → ℕ :=
  fun i => sInf {v | ∃ z, x ≤ z ∧ IsCommonFix c z ∧ z i = v}

variable {c}

theorem le_commonClose {x K : ι → ℕ} (hK : x ≤ K)
    (hKfix : IsCommonFix c K) : x ≤ commonClose c x := by
  intro i
  refine le_csInf ⟨K i, K, hK, hKfix, rfl⟩ ?_
  rintro v ⟨z, hz, -, rfl⟩
  exact hz i

theorem commonClose_le {x z : ι → ℕ} (hz : x ≤ z)
    (hzfix : IsCommonFix c z) : commonClose c x ≤ z :=
  fun _ => Nat.sInf_le ⟨z, hz, hzfix, rfl⟩

/-- The least common repair is itself a common fixed point: the
meet-closure of common fixed points, at the least element. -/
theorem isCommonFix_commonClose (hmono : ∀ j, Monotone (c j))
    (hinfl : ∀ j y, y ≤ c j y) {x K : ι → ℕ} (hK : x ≤ K)
    (hKfix : IsCommonFix c K) : IsCommonFix c (commonClose c x) := by
  intro j
  refine le_antisymm (fun i => ?_) (hinfl j _)
  refine le_csInf ⟨K i, K, hK, hKfix, rfl⟩ ?_
  rintro v ⟨z, hz, hzfix, rfl⟩
  calc c j (commonClose c x) i
      ≤ c j z i := hmono j (commonClose_le hz hzfix) i
    _ = z i := by rw [hzfix j]

/-- **The modular exactness criterion.** The least common repair
computes a bounded target exactly when the target is below every
common fixed point above the seed: sound repairs alone give only the
lower half. -/
theorem commonClose_eq_iff (hmono : ∀ j, Monotone (c j))
    (hinfl : ∀ j y, y ≤ c j y) {x K : ι → ℕ} (hK : x ≤ K)
    (hKfix : IsCommonFix c K) :
    commonClose c x = K ↔
      ∀ z, x ≤ z → IsCommonFix c z → K ≤ z := by
  constructor
  · rintro rfl z hz hzfix
    exact commonClose_le hz hzfix
  · intro h
    refine le_antisymm (commonClose_le hK hKfix) ?_
    exact h (commonClose c x) (le_commonClose hK hKfix)
      (isCommonFix_commonClose hmono hinfl hK hKfix)

end Repairs

section ClosureOps

variable {α : Type*} [Preorder α]

/-- A closure operator: monotone, inflationary, idempotent. Repairs
with these laws compose predictably; plane projections are interiors
and deliberately do not fit this structure. -/
structure ClosureOp (α : Type*) [Preorder α] where
  /-- The underlying map. -/
  toFun : α → α
  /-- Monotone. -/
  mono : Monotone toFun
  /-- Inflationary. -/
  le_apply : ∀ x, x ≤ toFun x
  /-- Idempotent. -/
  idem : ∀ x, toFun (toFun x) = toFun x

instance : CoeFun (ClosureOp α) fun _ => α → α := ⟨ClosureOp.toFun⟩

/-- **Commuting closures compose to a closure.** -/
theorem comp_idem_of_commute (c d : ClosureOp α)
    (h : ∀ x, c (d x) = d (c x)) (x : α) :
    c (d (c (d x))) = c (d x) := by
  rw [h (c (d x)), c.idem, h x, d.idem, ← h x]

/-- **A composition of closures sits below every closure dominating
both factors**; with `comp_idem_of_commute`, a commuting composition
is therefore the join of its factors. -/
theorem comp_le_closure (c d e : ClosureOp α)
    (hce : ∀ y, c y ≤ e y) (hde : ∀ y, d y ≤ e y) (x : α) :
    c (d x) ≤ e x :=
  le_of_le_of_eq ((c.mono (hde x)).trans (hce (e x))) (e.idem x)

theorem le_comp_left (c d : ClosureOp α) (x : α) : c x ≤ c (d x) :=
  c.mono (d.le_apply x)

theorem le_comp_right (c d : ClosureOp α) (x : α) : d x ≤ c (d x) :=
  c.le_apply (d x)

/-- The first refutation chain: `0 ↦ 1`, fixing `1` and `2`. -/
def chainC : ClosureOp (Fin 3) where
  toFun := ![1, 1, 2]
  mono := by
    have h : ∀ a b : Fin 3, a ≤ b →
        (![1, 1, 2] : Fin 3 → Fin 3) a ≤ ![1, 1, 2] b := by decide
    exact fun {a b} hab => h a b hab
  le_apply := by decide
  idem := by decide

/-- The second refutation chain: `1 ↦ 2`, fixing `0` and `2`. -/
def chainD : ClosureOp (Fin 3) where
  toFun := ![0, 2, 2]
  mono := by
    have h : ∀ a b : Fin 3, a ≤ b →
        (![0, 2, 2] : Fin 3 → Fin 3) a ≤ ![0, 2, 2] b := by decide
    exact fun {a b} hab => h a b hab
  le_apply := by decide
  idem := by decide

/-- **Closures need not commute**: the three-element chain separates
the two composition orders, so the modular join must be the least
common fixed point, not a composition. -/
theorem chain_not_commute : chainC (chainD 0) ≠ chainD (chainC 0) := by
  decide

/-- The composition of noncommuting closures can fail idempotence. -/
theorem chain_comp_not_idem :
    chainC (chainD (chainC (chainD 0))) ≠ chainC (chainD 0) := by
  decide

end ClosureOps

/-! ## Citation propagation

The unary repair instance: one synchronous round adds the relational
image. The layer identity makes the exact round count the maximum
shortest-path distance from the seed, and the uniform one-round
criterion is the square of the relation inside its reflexive
closure. A shortcut witness separates the exact count from the longest
simple path. -/

section Citation

variable {V : Type*} [Fintype V] [DecidableEq V]
  (R : V → V → Prop) [DecidableRel R]

/-- The relational image of a seed set. -/
def citePost (X : Finset V) : Finset V :=
  Finset.univ.filter fun v => ∃ u ∈ X, R u v

omit [DecidableEq V] in
theorem mem_citePost {X : Finset V} {v : V} :
    v ∈ citePost R X ↔ ∃ u ∈ X, R u v := by
  simp [citePost]

/-- One synchronous propagation round. -/
def citeStep (X : Finset V) : Finset V := X ∪ citePost R X

/-- The synchronous layers from a seed. -/
def citeLayer (S : Finset V) : ℕ → Finset V
  | 0 => S
  | n + 1 => citeStep R (citeLayer S n)

/-- The iterated relational image `R^ℓ[S]`. -/
def citeIter (S : Finset V) : ℕ → Finset V
  | 0 => S
  | n + 1 => citePost R (citeIter S n)

theorem citePost_union {X Y : Finset V} :
    citePost R (X ∪ Y) = citePost R X ∪ citePost R Y := by
  ext v
  simp only [mem_citePost, Finset.mem_union]
  constructor
  · rintro ⟨u, hu | hu, huv⟩
    · exact Or.inl ⟨u, hu, huv⟩
    · exact Or.inr ⟨u, hu, huv⟩
  · rintro (⟨u, hu, huv⟩ | ⟨u, hu, huv⟩)
    · exact ⟨u, Or.inl hu, huv⟩
    · exact ⟨u, Or.inr hu, huv⟩

private theorem citePost_biUnion {n : ℕ} {S : Finset V} :
    citePost R ((Finset.range (n + 1)).biUnion (citeIter R S)) =
      (Finset.range (n + 1)).biUnion fun ℓ => citeIter R S (ℓ + 1) := by
  ext v
  simp only [mem_citePost, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨u, ⟨ℓ, hℓ, hu⟩, huv⟩
    exact ⟨ℓ, hℓ, (mem_citePost R).mpr ⟨u, hu, huv⟩⟩
  · rintro ⟨ℓ, hℓ, hv⟩
    obtain ⟨u, hu, huv⟩ := (mem_citePost R).mp hv
    exact ⟨u, ⟨ℓ, hℓ, hu⟩, huv⟩

/-- **The layer identity.** The synchronous layer at round `j` is the
union of the first `j` relational images: rounds count shortest
distances from the seed, never chain length. -/
theorem citeLayer_eq_biUnion (S : Finset V) (n : ℕ) :
    citeLayer R S n = (Finset.range (n + 1)).biUnion (citeIter R S) := by
  induction n with
  | zero => simp [citeLayer, citeIter]
  | succ n ih =>
    show citeLayer R S n ∪ citePost R (citeLayer R S n) = _
    rw [ih, citePost_biUnion R]
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro (⟨ℓ, hℓ, hv⟩ | ⟨ℓ, hℓ, hv⟩)
      · exact ⟨ℓ, by omega, hv⟩
      · exact ⟨ℓ + 1, by omega, hv⟩
    · rintro ⟨ℓ, hℓ, hv⟩
      rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
      · exact Or.inl ⟨0, by omega, hv⟩
      · exact Or.inr ⟨ℓ - 1, by omega, by
          have : ℓ - 1 + 1 = ℓ := by omega
          exact this ▸ hv⟩

/-- **The uniform one-round criterion.** One synchronous round
suffices for every seed exactly when the square of the relation lies
inside its reflexive closure. Transitivity is sufficient but not
necessary: a two-cycle satisfies the criterion without being
transitive. -/
theorem citeStep_idem_iff :
    (∀ S : Finset V, citeStep R (citeStep R S) = citeStep R S) ↔
      ∀ u v w, R u v → R v w → u = w ∨ R u w := by
  constructor
  · intro h u v w huv hvw
    have hv : v ∈ citeStep R {u} :=
      Finset.mem_union_right _ ((mem_citePost R).mpr
        ⟨u, Finset.mem_singleton_self u, huv⟩)
    have hw : w ∈ citeStep R (citeStep R {u}) :=
      Finset.mem_union_right _ ((mem_citePost R).mpr ⟨v, hv, hvw⟩)
    rw [h {u}] at hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact Or.inl (Finset.mem_singleton.mp hw).symm
    · obtain ⟨u', hu', hu'w⟩ := (mem_citePost R).mp hw
      exact Or.inr ((Finset.mem_singleton.mp hu') ▸ hu'w)
  · intro h S
    refine le_antisymm (Finset.union_subset subset_rfl ?_)
      (Finset.subset_union_left)
    intro w hw
    obtain ⟨v, hv, hvw⟩ := (mem_citePost R).mp hw
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.mem_union_right _ ((mem_citePost R).mpr ⟨v, hv, hvw⟩)
    · obtain ⟨u, hu, huv⟩ := (mem_citePost R).mp hv
      rcases h u v w huv hvw with rfl | huw
      · exact Finset.mem_union_left _ hu
      · exact Finset.mem_union_right _ ((mem_citePost R).mpr ⟨u, hu, huw⟩)

/-- The shortcut relation on four vertices: a path with a chord. -/
def shortcutRel (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3)

instance : DecidableRel shortcutRel := fun u v =>
  decidable_of_iff
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 0 ∧ v = 3)) Iff.rfl

/-- **Rounds are shortest distances, not chain length**: the chord
stabilizes propagation in two rounds although a simple citation chain
of length three exists. -/
theorem shortcut_two_rounds :
    citeLayer shortcutRel {0} 1 ≠ citeLayer shortcutRel {0} 2 ∧
      citeLayer shortcutRel {0} 2 = citeLayer shortcutRel {0} 3 ∧
      shortcutRel 0 1 ∧ shortcutRel 1 2 ∧ shortcutRel 2 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end Citation

/-! ## The meet interior and reflection

The frontier meet with the diagonal embedding is an
under-approximation insertion; its interior is the diagonal hull.
Reflection over all sound candidates is exactly diagonality of the
optimum, which is exactly forward completeness of the interior for the
constant transformer at the optimum; backward completeness for
constants is trivially universal, so it characterizes nothing. The
`decide` witnesses close both independence directions. -/

section MeetInterior

variable {Q σ : Type*} [Fintype Q] [Nonempty Q]

/-- Peer-indexed vector rows over the frontier. -/
abbrev MRow (Q σ : Type*) := Q → σ → ℕ

instance [Fintype σ] : ∀ x y : MRow Q σ, Decidable (x ≤ y) := fun x y =>
  decidable_of_iff (∀ q s, x q s ≤ y q s)
    (by
      constructor
      · exact fun h q => h q
      · exact fun h q => h q)

/-- The frontier meet of a row. -/
def fmeet (x : MRow Q σ) : σ → ℕ :=
  fun s => Finset.univ.inf' Finset.univ_nonempty fun q => x q s

/-- The meet interior: the diagonal row at the frontier meet. -/
def mInterior (x : MRow Q σ) : MRow Q σ := fun _ => fmeet x

theorem fmeet_le (x : MRow Q σ) (q : Q) : fmeet x ≤ x q :=
  fun _ => Finset.inf'_le _ (Finset.mem_univ q)

theorem mInterior_le (x : MRow Q σ) : mInterior x ≤ x :=
  fun q => fmeet_le x q

theorem fmeet_mono {x y : MRow Q σ} (h : x ≤ y) : fmeet x ≤ fmeet y :=
  fun s => Finset.le_inf' _ _ fun q _ =>
    le_trans (Finset.inf'_le _ (Finset.mem_univ q)) (h q s)

theorem mInterior_mono {x y : MRow Q σ} (h : x ≤ y) :
    mInterior x ≤ mInterior y :=
  fun _ => fmeet_mono h

theorem fmeet_mInterior (x : MRow Q σ) : fmeet (mInterior x) = fmeet x := by
  funext s
  simp [fmeet, mInterior]

theorem mInterior_idem (x : MRow Q σ) :
    mInterior (mInterior x) = mInterior x := by
  show (fun _ => fmeet (mInterior x)) = mInterior x
  rw [fmeet_mInterior]
  rfl

/-- A diagonal row: every peer carries the frontier meet. -/
def Diagonal (x : MRow Q σ) : Prop := ∀ q, x q = fmeet x

theorem diagonal_iff_mInterior_eq {x : MRow Q σ} :
    Diagonal x ↔ mInterior x = x := by
  constructor
  · intro h
    funext q
    exact (h q).symm
  · intro h q
    exact congrFun h q ▸ rfl

/-- Meet reflection at an optimum, over all sound candidates below it. -/
def ReflectsAt (K : MRow Q σ) : Prop :=
  ∀ x ≤ K, fmeet x = fmeet K → x = K

/-- **Reflection is diagonality** (the H2-A theorem): with every sound
candidate admitted, aggregate equality forces peerwise equality
exactly when the optimum is diagonal. Each coordinate of the frontier
meet is attained by some peer, so lowering one above-meet coordinate
to the coordinatewise meet yields a strict sound candidate with the
same aggregate meet. -/
theorem reflectsAt_iff_diagonal [DecidableEq Q] [DecidableEq σ]
    {K : MRow Q σ} : ReflectsAt K ↔ Diagonal K := by
  constructor
  · intro h
    by_contra hdiag
    simp only [Diagonal, not_forall] at hdiag
    obtain ⟨q₀, hq₀⟩ := hdiag
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hq₀
    have hlt : fmeet K s₀ < K q₀ s₀ :=
      lt_of_le_of_ne (fmeet_le K q₀ s₀) (Ne.symm hs₀)
    set x : MRow Q σ :=
      Function.update K q₀ (Function.update (K q₀) s₀ (fmeet K s₀))
      with hx
    have hxval : ∀ q s, x q s =
        if q = q₀ ∧ s = s₀ then fmeet K s₀ else K q s := by
      intro q s
      by_cases hq : q = q₀
      · subst hq
        by_cases hs : s = s₀
        · subst hs
          simp [hx]
        · simp [hx, Function.update, hs]
      · simp [hx, hq]
    have hxle : x ≤ K := by
      intro q s
      rw [hxval]
      split_ifs with hqs
      · rw [hqs.2]
        exact fmeet_le K q s₀
      · exact le_rfl
    have hxmeet : fmeet x = fmeet K := by
      funext s
      refine le_antisymm (fmeet_mono hxle s) ?_
      refine Finset.le_inf' _ _ fun q _ => ?_
      rw [hxval]
      split_ifs with hqs
      · rw [hqs.2]
      · exact fmeet_le K q s
    have := h x hxle hxmeet
    have hcontra := congrFun (congrFun this q₀) s₀
    rw [hxval, if_pos ⟨rfl, rfl⟩] at hcontra
    omega
  · intro h x hxle hxmeet
    funext q s
    have h1 : fmeet x s ≤ x q s := fmeet_le x q s
    have h2 : x q s ≤ K q s := hxle q s
    have h3 : K q s = fmeet K s := congrFun (h q) s
    have h4 : fmeet x s = fmeet K s := congrFun hxmeet s
    omega

/-- Backward completeness of the meet interior for a transformer. -/
def BackwardComplete (f : MRow Q σ → MRow Q σ) : Prop :=
  ∀ x, mInterior (f x) = mInterior (f (mInterior x))

/-- Forward completeness of the meet interior for a transformer. -/
def ForwardComplete (f : MRow Q σ → MRow Q σ) : Prop :=
  ∀ x, f (mInterior x) = mInterior (f (mInterior x))

/-- **Backward completeness for constants is universal**, so it cannot
characterize reflection: the category-error verdict. -/
theorem backwardComplete_const (K : MRow Q σ) :
    BackwardComplete fun _ => K :=
  fun _ => rfl

/-- **Forward completeness for the constant at the optimum is exactly
diagonality**, hence exactly reflection: the one published
completeness notion meet reflection instantiates. -/
theorem forwardComplete_const_iff {K : MRow Q σ} :
    ForwardComplete (Q := Q) (σ := σ) (fun _ => K) ↔ Diagonal K := by
  constructor
  · intro h
    exact diagonal_iff_mInterior_eq.mpr (h (fun _ _ => 0)).symm
  · intro h _
    exact (diagonal_iff_mInterior_eq.mp h).symm

/-- The exact H2 correspondence, assembled. -/
theorem reflectsAt_iff_forwardComplete_const [DecidableEq Q]
    [DecidableEq σ] {K : MRow Q σ} :
    ReflectsAt K ↔ ForwardComplete (Q := Q) (σ := σ) fun _ => K :=
  reflectsAt_iff_diagonal.trans forwardComplete_const_iff.symm

/-- The minimal reflection failure: two peers, one coordinate, values
zero and one. -/
theorem not_reflectsAt_pair :
    ¬ReflectsAt (fun (q : Fin 2) (_ : Fin 1) => if q = 0 then 0 else 1) :=
  fun h => absurd
    (h (fun _ _ => 0) (by decide) (by decide)) (by decide)

/-- Reflection at a diagonal optimum does not give backward
completeness for other transformers: the swap-to-second map fails. -/
theorem diagonal_not_backwardComplete :
    ¬BackwardComplete (fun x : MRow (Fin 2) (Fin 1) => fun _ s => x 1 s) :=
  fun h => absurd
    (h fun q _ => if q = 0 then 0 else 1) (by decide)

/-- Nor forward completeness: the second-coordinate saturation fails. -/
theorem diagonal_not_forwardComplete :
    ¬ForwardComplete (fun x : MRow (Fin 2) (Fin 1) =>
      fun q s => if q = 0 then x 0 s else 1) :=
  fun h => absurd
    (h fun q _ => if q = 0 then 0 else 1) (by decide)

end MeetInterior

end EvidenceClosure

/-! ## The fiber bridge

The S809 `MeetReflecting` hypothesis, made checkable: it is implied by
diagonality of the forced cuts over the roster, and over every sound
extractor-row assignment it is exactly that diagonality. The fiber's
own single row is one restricted candidate, which is why the S809
masking countermodel can satisfy FCR without reflection: the
downward-richness caveat, at the shipped layer. -/

namespace FrontierRealizability

section FiberBridge

variable {P R : Type*} (F : EvidenceFiber P R) (Q : Finset P)
  (hQ : Q.Nonempty)

/-- Replace the extractor's rows, keeping the semantic fiber. -/
def EvidenceFiber.withRow (row : P → Cut P) : EvidenceFiber P R :=
  { F with row := row }

theorem forced_withRow (row : P → Cut P) (q : P) :
    forced (F.withRow row) q = forced F q := rfl

theorem commonForced_withRow (row : P → Cut P) :
    commonForced (F.withRow row) Q hQ = commonForced F Q hQ := rfl

theorem frontier_withRow (row : P → Cut P) :
    frontier (F.withRow row) Q hQ =
      fun x => Q.inf' hQ fun q => row q x := rfl

/-- The forced common cut sits below every roster peer's forced cut. -/
theorem commonForced_le_forced {q : P} (hq : q ∈ Q) :
    commonForced F Q hQ ≤ forced F q :=
  fun _ => Finset.inf'_le _ hq

/-- **Diagonality suffices for meet reflection**: when every roster
peer's forced cut is the forced common cut, aggregate equality forces
every peerwise equality, for any sound rows. The checkable semantic
sufficient condition behind the S809 `MeetReflecting` hypothesis. -/
theorem meetReflecting_of_forced_diagonal (hs : Sound F)
    (hdiag : ∀ q ∈ Q, forced F q = commonForced F Q hQ) :
    MeetReflecting F Q hQ := by
  intro heq q hq
  refine le_antisymm ?_ (row_le_forced F hs q)
  calc forced F q = commonForced F Q hQ := hdiag q hq
    _ = frontier F Q hQ := heq
    _ ≤ F.row q := fun x => Finset.inf'_le _ hq

/-- **Reflection for every sound row assignment forces diagonality**:
a non-diagonal forced family admits a sound lowering with the same
frontier, refuting reflection there. The necessity half; the fiber's
own single row is a restricted candidate, so `MeetReflecting` for it
alone does not imply diagonality. -/
theorem forced_diagonal_of_forall_meetReflecting [DecidableEq P]
    (hall : ∀ row : P → Cut P, Sound (F.withRow row) →
      MeetReflecting (F.withRow row) Q hQ) :
    ∀ q ∈ Q, forced F q = commonForced F Q hQ := by
  intro q₀ hq₀
  by_contra hne
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hne
  have hlt : commonForced F Q hQ s₀ < forced F q₀ s₀ :=
    lt_of_le_of_ne (commonForced_le_forced F Q hQ hq₀ s₀) (Ne.symm hs₀)
  set row : P → Cut P := fun q =>
    if q = q₀ then
      Function.update (forced F q₀) s₀ (commonForced F Q hQ s₀)
    else forced F q
    with hrow
  have hrowval : ∀ q s, row q s =
      if q = q₀ ∧ s = s₀ then commonForced F Q hQ s₀
      else forced F q s := by
    intro q s
    by_cases hq : q = q₀
    · subst hq
      by_cases hs : s = s₀
      · subst hs
        simp [hrow]
      · simp [hrow, Function.update, hs]
    · simp [hrow, hq]
  have hrowle : ∀ q, row q ≤ forced F q := by
    intro q s
    rw [hrowval]
    split_ifs with hqs
    · exact le_of_lt (by rw [hqs.1, hqs.2]; exact hlt)
    · exact le_rfl
  have hsound : Sound (F.withRow row) := fun r hr q =>
    le_trans (hrowle q) (forced_le_final F hr q)
  have hfront : commonForced (F.withRow row) Q hQ =
      frontier (F.withRow row) Q hQ := by
    rw [commonForced_withRow, frontier_withRow]
    funext s
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun q hq => ?_
      rw [hrowval]
      split_ifs with hqs
      · rw [hqs.2]
      · exact commonForced_le_forced F Q hQ hq s
    · show (Q.inf' hQ fun q => row q s) ≤ Q.inf' hQ fun q => forced F q s
      refine Finset.le_inf' _ _ fun q hq => ?_
      exact le_trans (Finset.inf'_le _ hq) (hrowle q s)
  have := hall row hsound hfront q₀ hq₀
  have hcontra := congrFun this s₀
  rw [forced_withRow] at hcontra
  rw [show (F.withRow row).row = row from rfl] at hcontra
  rw [hrowval, if_pos ⟨rfl, rfl⟩] at hcontra
  omega

/-- **The exact characterization**: meet reflection for every sound
extractor-row assignment is diagonality of the forced cuts over the
roster. -/
theorem forall_meetReflecting_iff_forced_diagonal [DecidableEq P] :
    (∀ row : P → Cut P, Sound (F.withRow row) →
      MeetReflecting (F.withRow row) Q hQ) ↔
      ∀ q ∈ Q, forced F q = commonForced F Q hQ := by
  constructor
  · exact forced_diagonal_of_forall_meetReflecting F Q hQ
  · intro hdiag row hsound
    exact meetReflecting_of_forced_diagonal (F.withRow row) Q hQ hsound
      hdiag

end FiberBridge

end FrontierRealizability

end MinervaOrder

/-! Axiom reports. -/

/-- info: 'MinervaOrder.EvidenceClosure.isHornModel_univ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.isHornModel_univ

/-- info: 'MinervaOrder.EvidenceClosure.IsHornModel.inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.IsHornModel.inter

/-- info: 'MinervaOrder.EvidenceClosure.mem_hornClosure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.mem_hornClosure_iff

/-- info: 'MinervaOrder.EvidenceClosure.hornClosure_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.hornClosure_subset

/-- info: 'MinervaOrder.EvidenceClosure.isHornModel_hornClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.isHornModel_hornClosure

/-- info: 'MinervaOrder.EvidenceClosure.subset_hornStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.subset_hornStep

/-- info: 'MinervaOrder.EvidenceClosure.mem_hornStep_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.mem_hornStep_iff

/-- info: 'MinervaOrder.EvidenceClosure.hornStep_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.hornStep_mono

/-- info: 'MinervaOrder.EvidenceClosure.hornLayer_subset_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.hornLayer_subset_succ

/-- info: 'MinervaOrder.EvidenceClosure.hornLayer_subset_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.hornLayer_subset_of_le

/-- info: 'MinervaOrder.EvidenceClosure.hornLayer_subset_of_isHornModel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.hornLayer_subset_of_isHornModel

/-- info: 'MinervaOrder.EvidenceClosure.hornLayer_subset_hornClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.hornLayer_subset_hornClosure

/-- info: 'MinervaOrder.EvidenceClosure.isHornModel_of_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.isHornModel_of_stab

/-- info: 'MinervaOrder.EvidenceClosure.hornLayer_eq_of_stab_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.hornLayer_eq_of_stab_of_le

/-- info: 'MinervaOrder.EvidenceClosure.exists_hornLayer_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.exists_hornLayer_stab

/-- info: 'MinervaOrder.EvidenceClosure.hornClosure_eq_hornLayer_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.hornClosure_eq_hornLayer_card

/-- info: 'MinervaOrder.EvidenceClosure.hornClosure_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.hornClosure_eq_iff

/-- info: 'MinervaOrder.EvidenceClosure.le_commonClose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.le_commonClose

/-- info: 'MinervaOrder.EvidenceClosure.commonClose_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.commonClose_le

/-- info: 'MinervaOrder.EvidenceClosure.isCommonFix_commonClose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.isCommonFix_commonClose

/-- info: 'MinervaOrder.EvidenceClosure.commonClose_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.commonClose_eq_iff

/-- info: 'MinervaOrder.EvidenceClosure.comp_idem_of_commute' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.comp_idem_of_commute

/-- info: 'MinervaOrder.EvidenceClosure.comp_le_closure' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.comp_le_closure

/-- info: 'MinervaOrder.EvidenceClosure.le_comp_left' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.le_comp_left

/-- info: 'MinervaOrder.EvidenceClosure.le_comp_right' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.le_comp_right

/-- info: 'MinervaOrder.EvidenceClosure.chain_not_commute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.chain_not_commute

/-- info: 'MinervaOrder.EvidenceClosure.chain_comp_not_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.chain_comp_not_idem

/-- info: 'MinervaOrder.EvidenceClosure.mem_citePost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.mem_citePost

/-- info: 'MinervaOrder.EvidenceClosure.citePost_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.citePost_union

/-- info: 'MinervaOrder.EvidenceClosure.citeLayer_eq_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.citeLayer_eq_biUnion

/-- info: 'MinervaOrder.EvidenceClosure.citeStep_idem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.citeStep_idem_iff

/-- info: 'MinervaOrder.EvidenceClosure.shortcut_two_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.shortcut_two_rounds

/-- info: 'MinervaOrder.EvidenceClosure.fmeet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.fmeet_le

/-- info: 'MinervaOrder.EvidenceClosure.mInterior_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.mInterior_le

/-- info: 'MinervaOrder.EvidenceClosure.fmeet_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.fmeet_mono

/-- info: 'MinervaOrder.EvidenceClosure.mInterior_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.mInterior_mono

/-- info: 'MinervaOrder.EvidenceClosure.fmeet_mInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.fmeet_mInterior

/-- info: 'MinervaOrder.EvidenceClosure.mInterior_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.mInterior_idem

/-- info: 'MinervaOrder.EvidenceClosure.diagonal_iff_mInterior_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.diagonal_iff_mInterior_eq

/-- info: 'MinervaOrder.EvidenceClosure.reflectsAt_iff_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.reflectsAt_iff_diagonal

/-- info: 'MinervaOrder.EvidenceClosure.backwardComplete_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.backwardComplete_const

/-- info: 'MinervaOrder.EvidenceClosure.forwardComplete_const_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.forwardComplete_const_iff

/-- info: 'MinervaOrder.EvidenceClosure.reflectsAt_iff_forwardComplete_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.reflectsAt_iff_forwardComplete_const

/-- info: 'MinervaOrder.EvidenceClosure.not_reflectsAt_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.not_reflectsAt_pair

/-- info: 'MinervaOrder.EvidenceClosure.diagonal_not_backwardComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.diagonal_not_backwardComplete

/-- info: 'MinervaOrder.EvidenceClosure.diagonal_not_forwardComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.EvidenceClosure.diagonal_not_forwardComplete

/-- info: 'MinervaOrder.FrontierRealizability.forced_withRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.forced_withRow

/-- info: 'MinervaOrder.FrontierRealizability.commonForced_withRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.commonForced_withRow

/-- info: 'MinervaOrder.FrontierRealizability.frontier_withRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.frontier_withRow

/-- info: 'MinervaOrder.FrontierRealizability.commonForced_le_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.commonForced_le_forced

/-- info: 'MinervaOrder.FrontierRealizability.meetReflecting_of_forced_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.meetReflecting_of_forced_diagonal

/-- info: 'MinervaOrder.FrontierRealizability.forced_diagonal_of_forall_meetReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.forced_diagonal_of_forall_meetReflecting

/-- info: 'MinervaOrder.FrontierRealizability.forall_meetReflecting_iff_forced_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.forall_meetReflecting_iff_forced_diagonal

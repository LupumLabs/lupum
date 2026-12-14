import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.NatCard

/-!
A connected support meeting a core can be encoded by its core vertices and one
rooted residual component per occupied boundary slot.
-/

namespace Minerva.Experiments.ChainContraction

universe u

open scoped BigOperators

variable {V : Type u} [LinearOrder V]

/-- Supports lying inside the core and residual region, and touching the core. -/
def CoreSupport (G : SimpleGraph V) (A D : Finset V) (k : ℕ) :=
  { S : Finset V // S ⊆ A ∪ D ∧ (S ∩ A).Nonempty ∧
    (G.induce (↑S : Set V)).Preconnected ∧ S.card ≤ k }

/-- The catalogue on a finite region, including every connected singleton within the cutoff. -/
def ConnectedSupport (G : SimpleGraph V) (W : Finset V) (k : ℕ) :=
  { S : Finset V // S ⊆ W ∧ S.Nonempty ∧
    (G.induce (↑S : Set V)).Preconnected ∧ S.card ≤ k }

/-- Residual vertices adjacent to the core. -/
def Boundary (G : SimpleGraph V) (A D : Finset V) :=
  { b : V // b ∈ D ∧ ∃ a ∈ A, G.Adj b a }

/-- A residual record of a given size, with the empty set available in size zero. -/
def RootedResidual (G : SimpleGraph V) (D : Finset V) (r : V) (n : ℕ) :=
  { T : Finset V // T ⊆ D ∧ T.card = n ∧
    (T = ∅ ∨ r ∈ T ∧ (G.induce (↑T : Set V)).Preconnected) }

noncomputable instance (G : SimpleGraph V) (A D : Finset V) : Fintype (Boundary G A D) := by
  let f (b : Boundary G A D) : D := ⟨b.val, b.prop.1⟩
  letI : Finite (Boundary G A D) := Finite.of_injective f fun _ _ h =>
    Subtype.ext (congrArg (fun x : D => x.val) h)
  exact Fintype.ofFinite _

omit [LinearOrder V] in
private theorem finite_subsets (W : Finset V) (P : Finset V → Prop) :
    Finite { S : Finset V // S ⊆ W ∧ P S } :=
  Finite.of_injective (fun S : { S : Finset V // S ⊆ W ∧ P S } =>
    (⟨S.val, Finset.mem_powerset.mpr S.prop.1⟩ : W.powerset)) fun _ _ h =>
      Subtype.ext (congrArg (fun x : W.powerset => x.val) h)

instance (G : SimpleGraph V) (D : Finset V) (r : V) (n : ℕ) : Finite (RootedResidual G D r n) :=
  finite_subsets D _

instance (G : SimpleGraph V) (A D : Finset V) (k : ℕ) : Finite (CoreSupport G A D k) :=
  finite_subsets (A ∪ D) _

instance (G : SimpleGraph V) (W : Finset V) (k : ℕ) : Finite (ConnectedSupport G W k) :=
  finite_subsets W _

private abbrev residualGraph (G : SimpleGraph V) (S D : Finset V) :=
  G.induce {v : V | v ∈ S ∧ v ∈ D}

private theorem walk_leaves_residual {G : SimpleGraph V} {S D : Finset V}
    {x y : (↑S : Set V)} (p : (G.induce (↑S : Set V)).Walk x y)
    (hx : x.val ∈ D) (hy : y.val ∉ D) :
    ∃ b : {v : V | v ∈ S ∧ v ∈ D},
      ∃ a : (↑S : Set V), a.val ∉ D ∧ G.Adj b.val a.val ∧
        (residualGraph G S D).Reachable ⟨x.val, x.prop, hx⟩ b := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons x z y e p ih =>
      by_cases hz : z.val ∈ D
      · obtain ⟨b, a, ha, hab, reach⟩ := ih hz hy
        have step : (residualGraph G S D).Adj ⟨x.val, x.prop, hx⟩ ⟨z.val, z.prop, hz⟩ := e
        exact ⟨b, a, ha, hab, step.reachable.trans reach⟩
      · exact ⟨⟨x.val, x.prop, hx⟩, z, hz, e, SimpleGraph.Reachable.rfl⟩

private noncomputable def componentVertices {G : SimpleGraph V} {S D : Finset V}
    (c : (residualGraph G S D).ConnectedComponent) : Finset V := by
  classical
  exact (S ∩ D).filter fun b =>
    ∃ (hbS : b ∈ S) (hbD : b ∈ D), (residualGraph G S D).connectedComponentMk ⟨b, hbS, hbD⟩ = c

private theorem mem_componentVertices {G : SimpleGraph V} {S D : Finset V}
    {c : (residualGraph G S D).ConnectedComponent} {b : V} :
    b ∈ componentVertices c ↔
      ∃ (hbS : b ∈ S) (hbD : b ∈ D), (residualGraph G S D).connectedComponentMk ⟨b, hbS, hbD⟩ = c := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨hbS, hbD, hc⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hbS, hbD⟩, hbS, hbD, hc⟩

private theorem componentVertices_preconnected {G : SimpleGraph V} {S D : Finset V}
    (c : (residualGraph G S D).ConnectedComponent) :
    (G.induce (↑(componentVertices c) : Set V)).Preconnected := by
  let φ : c.toSimpleGraph →g G.induce (↑(componentVertices c) : Set V) :=
    { toFun := fun x => ⟨x.val.val, mem_componentVertices.mpr ⟨x.val.prop.1, x.val.prop.2, x.prop⟩⟩
      map_rel' := id }
  apply c.connected_toSimpleGraph.preconnected.map φ
  rintro ⟨v, hv⟩
  obtain ⟨hvS, hvD, hvc⟩ := mem_componentVertices.mp hv
  exact ⟨⟨⟨v, hvS, hvD⟩, hvc⟩, rfl⟩

namespace CoreSupport

variable {G : SimpleGraph V} {A D : Finset V} {k : ℕ}

/-- Every residual component has a boundary vertex adjacent to a core vertex in the support. -/
theorem component_attaches (s : CoreSupport G A D k) (hAD : Disjoint A D)
    (c : (residualGraph G s.val D).ConnectedComponent) :
    ∃ b : {v : V | v ∈ s.val ∧ v ∈ D},
      (residualGraph G s.val D).connectedComponentMk b = c ∧
        ∃ a ∈ s.val ∩ A, G.Adj b.val a := by
  obtain ⟨a, ha⟩ := s.prop.2.1
  obtain ⟨haS, haA⟩ := Finset.mem_inter.mp ha
  have haD : a ∉ D := fun hd => Finset.disjoint_left.mp hAD haA hd
  obtain ⟨x, hx⟩ := c.nonempty_supp
  obtain ⟨p⟩ := s.prop.2.2.1 ⟨x.val, x.prop.1⟩ ⟨a, haS⟩
  obtain ⟨b, a', ha'D, edge, reach⟩ := walk_leaves_residual p x.prop.2 haD
  have ha'A : a'.val ∈ A := by
    rcases Finset.mem_union.mp (s.prop.1 a'.prop) with h | h
    · exact h
    · exact (ha'D h).elim
  exact ⟨b, (SimpleGraph.ConnectedComponent.sound reach).symm.trans hx,
    a'.val, Finset.mem_inter.mpr ⟨a'.prop, ha'A⟩, edge⟩

private noncomputable def candidates (s : CoreSupport G A D k)
    (c : (residualGraph G s.val D).ConnectedComponent) : Finset V := by
  classical
  exact (componentVertices c).filter fun b => ∃ a ∈ A, G.Adj b a

private theorem candidates_nonempty (s : CoreSupport G A D k) (hAD : Disjoint A D)
    (c : (residualGraph G s.val D).ConnectedComponent) : (s.candidates c).Nonempty := by
  classical
  obtain ⟨b, hb, a, ha, edge⟩ := s.component_attaches hAD c
  exact ⟨b.val, Finset.mem_filter.mpr ⟨mem_componentVertices.mpr ⟨b.prop.1, b.prop.2, hb⟩,
    a, (Finset.mem_inter.mp ha).2, edge⟩⟩

/-- Use the least boundary vertex of the component as its canonical slot. -/
noncomputable def anchor (s : CoreSupport G A D k) (hAD : Disjoint A D)
    (c : (residualGraph G s.val D).ConnectedComponent) : Boundary G A D := by
  classical
  let h := Finset.mem_filter.mp (Finset.min'_mem (s.candidates c) (s.candidates_nonempty hAD c))
  exact ⟨(s.candidates c).min' (s.candidates_nonempty hAD c),
    (mem_componentVertices.mp h.1).choose_spec.choose, h.2⟩

private theorem anchor_mem_component (s : CoreSupport G A D k) (hAD : Disjoint A D)
    (c : (residualGraph G s.val D).ConnectedComponent) :
    (s.anchor hAD c).val ∈ componentVertices c := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem (s.candidates c) (s.candidates_nonempty hAD c))).1

/-- Distinct residual components have distinct canonical boundary vertices. -/
theorem anchor_injective (s : CoreSupport G A D k) (hAD : Disjoint A D) :
    Function.Injective (s.anchor hAD) := by
  intro c d heq
  obtain ⟨hbS, hbD, hc⟩ := mem_componentVertices.mp (s.anchor_mem_component hAD c)
  obtain ⟨_, _, hd⟩ := mem_componentVertices.mp
    (show (s.anchor hAD c).val ∈ componentVertices d from heq ▸ s.anchor_mem_component hAD d)
  exact hc.symm.trans hd

/-- A boundary slot contains its anchored component, or is empty. -/
noncomputable def residualAt (s : CoreSupport G A D k) (hAD : Disjoint A D)
    (b : Boundary G A D) : Finset V := by
  classical
  exact if hb : b.val ∈ s.val then
    let c := (residualGraph G s.val D).connectedComponentMk ⟨b.val, hb, b.prop.1⟩
    if s.anchor hAD c = b then componentVertices c else ∅
  else ∅

private theorem residualAt_anchor (s : CoreSupport G A D k) (hAD : Disjoint A D)
    (c : (residualGraph G s.val D).ConnectedComponent) :
    s.residualAt hAD (s.anchor hAD c) = componentVertices c := by
  classical
  obtain ⟨hbS, hbD, hc⟩ := mem_componentVertices.mp (s.anchor_mem_component hAD c)
  unfold residualAt
  rw [dif_pos hbS]
  dsimp only
  rw [show (residualGraph G s.val D).connectedComponentMk
    ⟨(s.anchor hAD c).val, hbS, (s.anchor hAD c).prop.1⟩ = c from hc, if_pos rfl]

private theorem residualAt_cases (s : CoreSupport G A D k) (hAD : Disjoint A D)
    (b : Boundary G A D) :
    s.residualAt hAD b = ∅ ∨
      ∃ c, s.anchor hAD c = b ∧ s.residualAt hAD b = componentVertices c := by
  classical
  unfold residualAt
  split
  · rename_i hb
    dsimp only
    split
    · rename_i h
      exact Or.inr ⟨_, h, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- An occupied boundary record is a connected residual set rooted at its slot. -/
theorem residualAt_rooted (s : CoreSupport G A D k) (hAD : Disjoint A D)
    (b : Boundary G A D) :
    s.residualAt hAD b = ∅ ∨
      b.val ∈ s.residualAt hAD b ∧
        (G.induce (↑(s.residualAt hAD b) : Set V)).Preconnected := by
  rcases s.residualAt_cases hAD b with h | ⟨c, rfl, h⟩
  · exact Or.inl h
  · rw [h]
    exact Or.inr ⟨s.anchor_mem_component hAD c, componentVertices_preconnected c⟩

private theorem residualAt_subset (s : CoreSupport G A D k) (hAD : Disjoint A D)
    (b : Boundary G A D) : s.residualAt hAD b ⊆ s.val ∩ D := by
  intro v hv
  rcases s.residualAt_cases hAD b with h | ⟨c, _, h⟩
  · rw [h] at hv
    exact (Finset.notMem_empty v hv).elim
  · obtain ⟨hvS, hvD, _⟩ := mem_componentVertices.mp (h ▸ hv)
    exact Finset.mem_inter.mpr ⟨hvS, hvD⟩

private theorem residualAt_disjoint (s : CoreSupport G A D k) (hAD : Disjoint A D)
    {b e : Boundary G A D} (hbe : b ≠ e) : Disjoint (s.residualAt hAD b) (s.residualAt hAD e) := by
  rw [Finset.disjoint_left]
  intro v hvb hve
  rcases s.residualAt_cases hAD b with h | ⟨c, hc, h⟩
  · exact Finset.notMem_empty v (h ▸ hvb)
  rcases s.residualAt_cases hAD e with h' | ⟨c', hc', h'⟩
  · exact Finset.notMem_empty v (h' ▸ hve)
  obtain ⟨_, _, hvc⟩ := mem_componentVertices.mp (h ▸ hvb)
  obtain ⟨_, _, hvc'⟩ := mem_componentVertices.mp (h' ▸ hve)
  exact hbe (hc.symm.trans ((congrArg (s.anchor hAD) (hvc.symm.trans hvc')).trans hc'))

/-- The records partition the selected residual vertices, so the budget is shared across slots. -/
theorem sum_residualAt_card (s : CoreSupport G A D k) (hAD : Disjoint A D) :
    ∑ b, (s.residualAt hAD b).card = (s.val ∩ D).card := by
  classical
  have cover : Finset.univ.biUnion (s.residualAt hAD) = s.val ∩ D := by
    ext v
    constructor
    · intro hv
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hv
      exact s.residualAt_subset hAD b hb
    · intro hv
      obtain ⟨hvS, hvD⟩ := Finset.mem_inter.mp hv
      let c := (residualGraph G s.val D).connectedComponentMk ⟨v, hvS, hvD⟩
      exact Finset.mem_biUnion.mpr ⟨s.anchor hAD c, Finset.mem_univ _,
        s.residualAt_anchor hAD c ▸ mem_componentVertices.mpr ⟨hvS, hvD, rfl⟩⟩
  rw [← cover, Finset.card_biUnion]
  exact fun _ _ _ _ h => s.residualAt_disjoint hAD h

/-- Record the selected core vertices using the core itself as carrier. -/
def corePart (s : CoreSupport G A D k) : Finset A :=
  A.attach.filter fun a => a.val ∈ s.val

/-- A support is recovered by union of its core records and all its residual records. -/
theorem mem_iff_core_or_residual (s : CoreSupport G A D k) (hAD : Disjoint A D) (v : V) :
    v ∈ s.val ↔ (∃ a ∈ s.corePart, (a : V) = v) ∨
      ∃ b : Boundary G A D, v ∈ s.residualAt hAD b := by
  constructor
  · intro hv
    rcases Finset.mem_union.mp (s.prop.1 hv) with ha | hd
    · exact Or.inl ⟨⟨v, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩, rfl⟩
    · let c := (residualGraph G s.val D).connectedComponentMk ⟨v, hv, hd⟩
      exact Or.inr ⟨s.anchor hAD c, s.residualAt_anchor hAD c ▸
        mem_componentVertices.mpr ⟨hv, hd, rfl⟩⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb⟩)
    · exact (Finset.mem_filter.mp ha).2
    · rcases s.residualAt_cases hAD b with h | ⟨c, _, h⟩
      · exact (Finset.notMem_empty v (h ▸ hb)).elim
      · exact (mem_componentVertices.mp (h ▸ hb)).choose

/-- No two supports have the same core and boundary records. -/
theorem encoding_injective (hAD : Disjoint A D) :
    Function.Injective (fun s : CoreSupport G A D k => (s.corePart, s.residualAt hAD)) := by
  intro s t h
  have hA : s.corePart = t.corePart := congrArg Prod.fst h
  have hD : s.residualAt hAD = t.residualAt hAD := congrArg Prod.snd h
  apply Subtype.ext
  ext v
  rw [s.mem_iff_core_or_residual hAD, t.mem_iff_core_or_residual hAD, hA, hD]

private def sizeProfile {ι : Type*} [Fintype ι] (sizes : ι → ℕ) {k : ℕ}
    (budget : ∑ i, sizes i ≤ k) : Sym (Option ι) k :=
  ⟨Multiset.replicate (k - ∑ i, sizes i) none +
    ∑ i, Multiset.replicate (sizes i) (some i), by
    simp [Multiset.card_sum, Nat.sub_add_cancel budget]⟩

private theorem sizeProfile_count {ι : Type*} [Fintype ι] [DecidableEq ι] (sizes : ι → ℕ) {k : ℕ}
    (budget : ∑ i, sizes i ≤ k) (i : ι) :
    (sizeProfile sizes budget).val.count (some i) = sizes i := by
  simp [sizeProfile, Multiset.count_add, Multiset.count_sum', Multiset.count_replicate]

private theorem sizeProfile_budget {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (m : Sym (Option ι) k) : ∑ i, m.val.count (some i) ≤ k := by
  have hc := Multiset.sum_count_eq_card (m := m.val) (s := Finset.univ) fun x _ => Finset.mem_univ x
  rw [Fintype.sum_option, m.prop] at hc
  omega

/-- Multiply the per-root size bounds using one shared size budget. The binomial factor
counts allocations of up to `k` residual vertices across all boundary slots. -/
theorem card_le_choose_of_rooted_choices (hAD : Disjoint A D) {c : ℕ} (hc : 0 < c)
    (rooted : ∀ r ∈ D, ∀ n, Nat.card (RootedResidual G D r n) ≤ c ^ n) :
    Nat.card (CoreSupport G A D k) ≤ 2 ^ A.card * (Nat.card (Boundary G A D) + k).choose k * c ^ k := by
  classical
  let B := Boundary G A D
  let Records (m : Sym (Option B) k) := ∀ b : B, RootedResidual G D b.val (m.val.count (some b))
  letI (m : Sym (Option B) k) : Fintype (Records m) := by
    dsimp only [Records]
    exact Fintype.ofFinite _
  let profile (s : CoreSupport G A D k) : Sym (Option B) k := sizeProfile
    (fun b => (s.residualAt hAD b).card) ((s.sum_residualAt_card hAD).le.trans
      ((Finset.card_le_card Finset.inter_subset_left).trans s.prop.2.2.2))
  have size (s : CoreSupport G A D k) (b : B) : (profile s).val.count (some b) = (s.residualAt hAD b).card :=
    sizeProfile_count _ _ _
  let encode (s : CoreSupport G A D k) : Finset A × (Σ m, Records m) :=
    (s.corePart, ⟨profile s, fun b => ⟨s.residualAt hAD b,
      (s.residualAt_subset hAD b).trans Finset.inter_subset_right, (size s b).symm, s.residualAt_rooted hAD b⟩⟩)
  have hinj : Function.Injective encode := by
    intro s t h
    apply encoding_injective hAD
    exact congrArg (fun w : Finset A × (Σ m, Records m) => (w.1, fun b => (w.2.2 b).val)) h
  have fiber (m : Sym (Option B) k) : Nat.card (Records m) ≤ c ^ k := by
    rw [show Nat.card (Records m) = ∏ b : B, Nat.card (RootedResidual G D b.val (m.val.count (some b))) from
      Nat.card_pi]
    calc
      _ ≤ ∏ b : B, c ^ m.val.count (some b) := Finset.prod_le_prod' fun b _ => rooted b.val b.prop.1 _
      _ = c ^ (∑ b : B, m.val.count (some b)) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ c ^ k := Nat.pow_le_pow_right hc (sizeProfile_budget m)
  have profileCard : Nat.card (Sym (Option B) k) = (Nat.card B + k).choose k := by
    rw [Sym.natCard_sym_eq_choose, Nat.card_eq_fintype_card (α := Option B), Fintype.card_option,
      Nat.card_eq_fintype_card (α := B)]
    congr 1
    omega
  calc
    _ ≤ Nat.card (Finset A × (Σ m, Records m)) := Nat.card_le_card_of_injective encode hinj
    _ = 2 ^ A.card * (∑ m, Nat.card (Records m)) := by
      rw [Nat.card_prod, Nat.card_sigma, Nat.card_eq_fintype_card (α := Finset A),
        Fintype.card_finset, Fintype.card_coe]
    _ ≤ 2 ^ A.card * (Nat.card (Sym (Option B) k) * c ^ k) := by
      apply Nat.mul_le_mul_left
      simpa [Finset.sum_const_nat, ← Nat.card_eq_fintype_card] using
        (Finset.sum_le_sum (s := (Finset.univ : Finset (Sym (Option B) k))) fun m _ => fiber m)
    _ = _ := by rw [profileCard, Nat.mul_assoc]

/-- A convenient exponential bound for the portion of the catalogue meeting the core. -/
theorem card_le_of_rooted_choices (hAD : Disjoint A D) {c : ℕ} (hc : 0 < c)
    (rooted : ∀ r ∈ D, ∀ n, Nat.card (RootedResidual G D r n) ≤ c ^ n) :
    Nat.card (CoreSupport G A D k) ≤ 2 ^ (A.card + Nat.card (Boundary G A D) + k) * c ^ k := by
  apply (card_le_choose_of_rooted_choices hAD hc rooted).trans
  rw [show A.card + Nat.card (Boundary G A D) + k = A.card + (Nat.card (Boundary G A D) + k) by omega,
    pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))

end CoreSupport

private theorem eq_singleton_of_isolated {G : SimpleGraph V} {W : Finset V} {k : ℕ}
    (s : ConnectedSupport G W k) {x : V} (hx : x ∈ s.val) (hi : ∀ y ∈ W, ¬ G.Adj x y) :
    s.val = {x} := by
  ext y
  rw [Finset.mem_singleton]
  constructor
  · intro hy
    by_contra hn
    have reach := s.prop.2.2.1 ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨z, hz⟩ := reach.nonempty_neighborSet_left (by
      intro eq
      exact hn (congrArg (fun v : (↑s.val : Set V) => v.val) eq).symm)
    exact hi z.val (s.prop.1 z.prop) hz
  · rintro rfl
    exact hx

private abbrev ResidualRecord (G : SimpleGraph V) (D : Finset V) (k : ℕ) :=
  Σ r : D, Σ n : Fin k, RootedResidual G D r.val (n.val + 1)

omit [LinearOrder V] in
private theorem residualRecord_card_le {G : SimpleGraph V} {D : Finset V} {k c : ℕ} (hc : 0 < c)
    (rooted : ∀ r ∈ D, ∀ n, Nat.card (RootedResidual G D r n) ≤ c ^ (n - 1)) :
    Nat.card (ResidualRecord G D k) ≤ D.card * k * c ^ (k - 1) := by
  classical
  change Nat.card (Σ r : D, Σ n : Fin k, RootedResidual G D r.val (n.val + 1)) ≤ _
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _r : D, k * c ^ (k - 1) := by
      apply Finset.sum_le_sum
      intro r _
      rw [Nat.card_sigma]
      calc
        _ ≤ ∑ _n : Fin k, c ^ (k - 1) := by
          apply Finset.sum_le_sum
          intro n _
          exact (rooted r.val r.prop (n.val + 1)).trans (Nat.pow_le_pow_right hc (by
            have := n.isLt
            omega))
        _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]
    _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_coe, Nat.mul_assoc]

/-- Count the whole catalogue from rooted residual counts and the global attachment boundary. -/
theorem catalogue_card_le_of_rooted_choices {G : SimpleGraph V} {A D I : Finset V} {k c : ℕ}
    (hAD : Disjoint A D) (hc : 0 < c)
    (isolated : ∀ x ∈ I, ∀ y ∈ A ∪ D ∪ I, ¬ G.Adj x y)
    (rooted : ∀ r ∈ D, ∀ n, Nat.card (RootedResidual G D r n) ≤ c ^ (n - 1)) :
    Nat.card (ConnectedSupport G (A ∪ D ∪ I) k) ≤
      I.card + D.card * k * c ^ (k - 1) + 2 ^ (A.card + Nat.card (Boundary G A D) + k) * c ^ k := by
  classical
  let Record := I ⊕ (CoreSupport G A D k ⊕ ResidualRecord G D k)
  have noIsolated (s : ConnectedSupport G (A ∪ D ∪ I) k) (hi : ¬(s.val ∩ I).Nonempty) : s.val ⊆ A ∪ D := by
    intro v hv
    exact (Finset.mem_union.mp (s.prop.1 hv)).resolve_right (fun h => hi ⟨v, Finset.mem_inter.mpr ⟨hv, h⟩⟩)
  have inResidual (s : ConnectedSupport G (A ∪ D ∪ I) k) (hi : ¬(s.val ∩ I).Nonempty)
      (ha : ¬(s.val ∩ A).Nonempty) : s.val ⊆ D := by
    intro v hv
    exact (Finset.mem_union.mp (noIsolated s hi hv)).resolve_left (fun h => ha ⟨v, Finset.mem_inter.mpr ⟨hv, h⟩⟩)
  let encode (s : ConnectedSupport G (A ∪ D ∪ I) k) : Record :=
    if hi : (s.val ∩ I).Nonempty then
      .inl ⟨_, (Finset.mem_inter.mp (Finset.min'_mem _ hi)).2⟩
    else if ha : (s.val ∩ A).Nonempty then
      .inr (.inl ⟨s.val, noIsolated s hi, ha, s.prop.2.2⟩)
    else
      let r : D := ⟨_, inResidual s hi ha (Finset.min'_mem _ s.prop.2.1)⟩
      let n : Fin k := ⟨s.val.card - 1, by have := s.prop.2.1.card_pos; have := s.prop.2.2.2; omega⟩
      .inr (.inr ⟨r, n, ⟨s.val, inResidual s hi ha, by
        have := s.prop.2.1.card_pos
        dsimp [n]
        omega, Or.inr ⟨Finset.min'_mem _ s.prop.2.1, s.prop.2.2.1⟩⟩⟩)
  let decode : Record → Finset V
    | .inl x => {x.val}
    | .inr (.inl s) => s.val
    | .inr (.inr ⟨_, _, t⟩) => t.val
  have recover (s : ConnectedSupport G (A ∪ D ∪ I) k) : decode (encode s) = s.val := by
    dsimp only [encode]
    split
    · rename_i hi
      have hm := Finset.mem_inter.mp (Finset.min'_mem _ hi)
      exact (eq_singleton_of_isolated s hm.1 (isolated _ hm.2)).symm
    · split <;> rfl
  have coreCount := CoreSupport.card_le_of_rooted_choices (G := G) (k := k) hAD hc fun r hr n =>
    (rooted r hr n).trans (Nat.pow_le_pow_right hc (Nat.sub_le _ _))
  calc
    _ ≤ Nat.card Record := Nat.card_le_card_of_injective encode fun s t eq =>
      Subtype.ext ((recover s).symm.trans ((congrArg decode eq).trans (recover t)))
    _ = I.card + Nat.card (ResidualRecord G D k) + Nat.card (CoreSupport G A D k) := by
      change Nat.card (I ⊕ (CoreSupport G A D k ⊕ ResidualRecord G D k)) = _
      rw [Nat.card_sum, Nat.card_sum, Nat.card_eq_finsetCard]
      ac_rfl
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left (residualRecord_card_le hc rooted) _) coreCount

end Minerva.Experiments.ChainContraction

/--
info: 'Minerva.Experiments.ChainContraction.catalogue_card_le_of_rooted_choices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.ChainContraction.catalogue_card_le_of_rooted_choices

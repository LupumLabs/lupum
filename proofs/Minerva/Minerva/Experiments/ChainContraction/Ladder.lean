import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-!
At a ladder checkpoint over a static star, a support can choose a different
leaf at each successive crossing of the center. The graph is the mixed
quotient of the explicit one-direction star at the indicated interval partition.
-/

namespace Minerva.Experiments.ChainContraction.Ladder

abbrev Chain (p : ℕ) := Option (Fin p)

/-- The immutable interaction graph of the original chains. -/
def staticGraph (p : ℕ) : SimpleGraph (Chain p) := SimpleGraph.starGraph none

theorem static_isTree (p : ℕ) : (staticGraph p).IsTree := SimpleGraph.isTree_starGraph none

/-- Center triples on the left and leaf blocks (including both ends) on the right. -/
abbrev Bag (p h : ℕ) := Fin (h + 1) ⊕ (Fin p × Fin (h + 2))

variable {p h : ℕ}

def owner : Bag p h → Chain p
  | .inl _ => none
  | .inr (j, _) => some j

def column : Bag p h → ℕ
  | .inl t => t.val
  | .inr b => b.2.val

private theorem eq_of_owner_column {x y : Bag p h} (ht : owner x = owner y)
    (hc : column x = column y) : x = y := by
  cases x with
  | inl t =>
      cases y with
      | inl u => exact congrArg Sum.inl (Fin.ext hc)
      | inr j => cases j; simp [owner] at ht
  | inr x =>
      obtain ⟨j, b⟩ := x
      cases y with
      | inl t => simp [owner] at ht
      | inr y =>
          obtain ⟨l, c⟩ := y
          exact congrArg Sum.inr (Prod.ext (Option.some.inj ht) (Fin.ext hc))

private def red : Bag p h → Bag p h → Prop
  | .inl t, .inr b | .inr b, .inl t => b.2.val = t.val ∨ b.2.val = t.val + 1
  | _, _ => False

/-- The two red interfaces of a center bag on each leaf are at columns `t` and `t+1`. -/
def graph (p h : ℕ) : SimpleGraph (Bag p h) where
  Adj := red
  symm := ⟨fun x y => by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x => by cases x <;> exact id⟩

private theorem column_eq_of_adj {v w w' : Bag p h} (hw : (graph p h).Adj v w)
    (hw' : (graph p h).Adj v w') (he : (column w = column v) ↔ (column w' = column v)) :
    column w = column w' := by
  cases v <;> cases w <;> cases w' <;> simp_all [graph, red, column] <;> omega

private def interfaceCode (v : Bag p h) (i : Chain p) :
    {w : Bag p h // (graph p h).Adj v w ∧ owner w = i} → Bool :=
  fun w => decide (column w.val = column v)

/-- The red neighbors of one bag in any single original chain number at most two. -/
theorem interface_degree_le_two (v : Bag p h) (i : Chain p) :
    Nat.card {w : Bag p h // (graph p h).Adj v w ∧ owner w = i} ≤ 2 := by
  simpa using Nat.card_le_card_of_injective (interfaceCode v i) (by
    intro w w' he
    apply Subtype.ext
    apply eq_of_owner_column (w.prop.2.trans w'.prop.2.symm)
    exact column_eq_of_adj w.prop.1 w'.prop.1 (by simpa [interfaceCode] using he))

private def centerNeighbors (t : Fin (h + 1)) :
    (graph p h).neighborSet (.inl t) ≃ Fin p × Bool where
  toFun w := match w with
    | ⟨.inr (j, b), _⟩ => (j, decide (b.val = t.val))
    | ⟨.inl u, hu⟩ => (show False from hu).elim
  invFun jb :=
    ⟨.inr (jb.1, if jb.2 then t.castSucc else t.succ), by
      cases jb with
      | mk j b => cases b <;> simp [graph, red]⟩
  left_inv := by
    rintro ⟨w, hw⟩
    cases w with
    | inl u => exact (show False from hw).elim
    | inr w =>
        obtain ⟨j, b⟩ := w
        change b.val = t.val ∨ b.val = t.val + 1 at hw
        rcases hw with hb | hb
        · have e : b = t.castSucc := Fin.ext hb
          subst b
          apply Subtype.ext
          simp
        · have e : b = t.succ := Fin.ext hb
          subst b
          apply Subtype.ext
          simp
  right_inv := by
    rintro ⟨j, b⟩
    cases b <;> simp

/-- The center has exactly twice its static degree. -/
theorem center_degree (t : Fin (h + 1)) :
    Nat.card ((graph p h).neighborSet (.inl t)) = 2 * p := by
  simpa [Nat.card_prod, Nat.mul_comm] using Nat.card_congr (centerNeighbors (p := p) t)

/-- A leaf bag's entire neighborhood is in the center, so its degree is at most two. -/
theorem leaf_degree_le_two (j : Fin p) (b : Fin (h + 2)) :
    Nat.card ((graph p h).neighborSet (.inr (j, b))) ≤ 2 := by
  have hu (w : (graph p h).neighborSet (.inr (j, b))) : owner w.val = none := by
    obtain ⟨w, hw⟩ := w
    cases w with
    | inl _ => rfl
    | inr _ => exact (show False from hw).elim
  exact (Nat.card_le_card_of_injective (fun w : (graph p h).neighborSet (.inr (j, b)) =>
    (⟨w.val, w.prop, hu w⟩ : {w : Bag p h // (graph p h).Adj (.inr (j, b)) w ∧ owner w = none}))
    (fun _ _ eq => Subtype.ext (congrArg (fun x : {w : Bag p h //
      (graph p h).Adj (.inr (j, b)) w ∧ owner w = none} => x.val) eq))).trans (interface_degree_le_two _ _)

/-- The checkpoint degree of every bag is at most twice its chain's static degree. -/
theorem normalized_degree (b : Bag p h) :
    Nat.card ((graph p h).neighborSet b) ≤ 2 * Nat.card ((staticGraph p).neighborSet (owner b)) := by
  cases b with
  | inl t =>
      rw [center_degree, owner, staticGraph, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
        SimpleGraph.degree_starGraph_center, Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel]
  | inr b =>
      obtain ⟨j, t⟩ := b
      have hd : Nat.card ((staticGraph p).neighborSet (some j)) = 1 := by
        rw [staticGraph, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
          SimpleGraph.degree_starGraph_of_ne_center (Option.some_ne_none j)]
      rw [owner, hd, Nat.mul_one]
      exact leaf_degree_le_two j t

private def bridge (choice : Fin h → Fin p) : Fin h ↪ Bag p h where
  toFun t := .inr (choice t, t.succ.castSucc)
  inj' := by
    intro t u eq
    have hcol : t.val + 1 = u.val + 1 := congrArg column eq
    exact Fin.ext (by omega)

/-- All center bags and one leaf bridge at each segment. -/
def support (choice : Fin h → Fin p) : Finset (Bag p h) :=
  Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map (bridge choice)

theorem support_card (choice : Fin h → Fin p) : (support choice).card = 2 * h + 1 := by
  have hd : Disjoint (Finset.univ.map Function.Embedding.inl) (Finset.univ.map (bridge choice)) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨u, _, he⟩ := Finset.mem_map.mp hw
    exact Sum.inr_ne_inl (show Sum.inr (choice u, u.succ.castSucc) = Sum.inl t from he)
  rw [support, Finset.card_union_of_disjoint hd]
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

private def supportCenter (choice : Fin h → Fin p) (t : Fin (h + 1)) :
    (↑(support choice) : Set (Bag p h)) :=
  ⟨.inl t, Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ t))⟩

private def supportBridge (choice : Fin h → Fin p) (t : Fin h) :
    (↑(support choice) : Set (Bag p h)) :=
  ⟨bridge choice t, Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_univ t))⟩

theorem support_preconnected (choice : Fin h → Fin p) :
    ((graph p h).induce (↑(support choice) : Set (Bag p h))).Preconnected := by
  let G := (graph p h).induce (↑(support choice) : Set (Bag p h))
  have left (t : Fin h) : G.Adj (supportCenter choice t.castSucc) (supportBridge choice t) := by
    right
    rfl
  have right (t : Fin h) : G.Adj (supportBridge choice t) (supportCenter choice t.succ) := by
    left
    rfl
  have centers (t : Fin (h + 1)) : G.Reachable (supportCenter choice 0) (supportCenter choice t) := by
    refine Fin.induction SimpleGraph.Reachable.rfl (fun i ih => ?_) t
    exact ih.trans ((left i).reachable.trans (right i).reachable)
  have reach (v : (↑(support choice) : Set (Bag p h))) : G.Reachable (supportCenter choice 0) v := by
    obtain ⟨v, hv⟩ := v
    rcases Finset.mem_union.mp hv with ha | hb
    · obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp ha
      exact centers t
    · obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hb
      exact (centers t.castSucc).trans (left t).reachable
  intro v w
  exact (reach v).symm.trans (reach w)

theorem support_injective : Function.Injective (support (p := p) (h := h)) := by
  intro f g he
  funext t
  have hb : bridge f t ∈ support g := he ▸ (supportBridge f t).prop
  rcases Finset.mem_union.mp hb with ha | hb
  · obtain ⟨u, _, hbad⟩ := Finset.mem_map.mp ha
    exact (Sum.inl_ne_inr (show Sum.inl u = Sum.inr (f t, t.succ.castSucc) from hbad)).elim
  · obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hb
    have hcol : u.val + 1 = t.val + 1 := congrArg column hu
    have hseg : u = t := Fin.ext (by omega)
    subst u
    exact (congrArg Prod.fst (Sum.inr.inj hu)).symm

/-- There are at least `p^h` connected supports of size exactly `2h+1`. -/
theorem catalogue_lower_bound (p h : ℕ) :
    p ^ h ≤ Nat.card {S : Finset (Bag p h) // S.card = 2 * h + 1 ∧
      ((graph p h).induce (↑S : Set (Bag p h))).Preconnected} := by
  classical
  have count := Nat.card_le_card_of_injective (fun f : Fin h → Fin p =>
    (⟨support f, support_card f, support_preconnected f⟩ : {S : Finset (Bag p h) //
      S.card = 2 * h + 1 ∧ ((graph p h).induce (↑S : Set (Bag p h))).Preconnected}))
    (fun _ _ eq => support_injective (congrArg (fun s : {S : Finset (Bag p h) //
      S.card = 2 * h + 1 ∧ ((graph p h).induce (↑S : Set (Bag p h))).Preconnected} => s.val) eq))
  simpa [Nat.card_eq_fintype_card, Fintype.card_pi_const] using count

/-- Taking `p = 2h` places the lower-bound family at the supplied chain cutoff. -/
theorem catalogue_lower_bound_at_chain_count (p h : ℕ) (hh : 2 * h ≤ p) :
    p ^ h ≤ Nat.card {S : Finset (Bag p h) // S.Nonempty ∧
      ((graph p h).induce (↑S : Set (Bag p h))).Preconnected ∧ S.card ≤ Fintype.card (Chain p)} := by
  let Exact := {S : Finset (Bag p h) // S.card = 2 * h + 1 ∧
    ((graph p h).induce (↑S : Set (Bag p h))).Preconnected}
  let Catalogue := {S : Finset (Bag p h) // S.Nonempty ∧
    ((graph p h).induce (↑S : Set (Bag p h))).Preconnected ∧ S.card ≤ Fintype.card (Chain p)}
  have cutoff : 2 * h + 1 ≤ Fintype.card (Chain p) := by simpa using Nat.add_le_add_right hh 1
  let includeSupport (s : Exact) : Catalogue :=
    ⟨s.val, Finset.card_pos.mp (by rw [s.prop.1]; omega), s.prop.2, s.prop.1.le.trans cutoff⟩
  exact (catalogue_lower_bound p h).trans (Nat.card_le_card_of_injective includeSupport fun _ _ eq =>
    Subtype.ext (congrArg (fun s : Catalogue => s.val) eq))

/-- Original elements, with zero-based positions. -/
abbrev Element (p h : ℕ) := Chain p × Fin (3 * h + 2)

/-- Original prefix gaps before any contraction. -/
abbrev Gap (p h : ℕ) := Chain p × Fin (3 * h + 3)

theorem gap_count (p h : ℕ) : Fintype.card (Gap p h) = (p + 1) * (3 * h + 3) := by simp

/-- A step within a chain or from a center element to a leaf element of the same index. -/
def generator (x y : Element p h) : Prop :=
  (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨ (x.1 = none ∧ y.1 ≠ none ∧ x.2 = y.2)

/-- The reflexive order of the one-direction star. -/
def elementLE (x y : Element p h) : Prop := x.2.val ≤ y.2.val ∧ (x.1 = y.1 ∨ x.1 = none)

private theorem elementLE_trans {x y z : Element p h} (hxy : elementLE x y) (hyz : elementLE y z) :
    elementLE x z := by
  refine ⟨hxy.1.trans hyz.1, ?_⟩
  rcases hxy.2 with hi | hi
  · exact hi ▸ hyz.2
  · exact Or.inr hi

theorem elementLE_antisymm {x y : Element p h} (hxy : elementLE x y) (hyx : elementLE y x) : x = y := by
  refine Prod.ext ?_ (Fin.ext (Nat.le_antisymm hxy.1 hyx.1))
  rcases hxy.2 with h | hx
  · exact h
  rcases hyx.2 with h | hy
  · exact h.symm
  · exact hx.trans hy.symm

private theorem closure_same_chain (j : Chain p) {s t : Fin (3 * h + 2)} (hst : s.val ≤ t.val) :
    Relation.ReflTransGen (generator (p := p) (h := h)) (j, s) (j, t) := by
  have go (i : ℕ) (hi : s.val ≤ i) : ∀ (hib : i < 3 * h + 2),
      Relation.ReflTransGen (generator (p := p) (h := h)) (j, s) (j, ⟨i, hib⟩) := by
    induction i, hi using Nat.le_induction with
    | base => intro hib; exact .refl
    | succ i _ ih =>
        intro hib
        exact (ih (by omega)).tail (Or.inl ⟨rfl, rfl⟩)
  exact go t.val hst t.isLt

theorem closure_iff (x y : Element p h) : Relation.ReflTransGen generator x y ↔ elementLE x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨le_rfl, Or.inl rfl⟩
    | tail _ step ih =>
        apply elementLE_trans ih
        rcases step with ⟨same, next⟩ | ⟨fromCenter, _, same⟩
        · exact ⟨by omega, Or.inl same⟩
        · exact ⟨by rw [same], Or.inr fromCenter⟩
  · rintro ⟨hxy, hi⟩
    obtain ⟨i, s⟩ := x
    obtain ⟨j, t⟩ := y
    change s.val ≤ t.val at hxy
    change i = j ∨ i = none at hi
    rcases hi with rfl | rfl
    · exact closure_same_chain _ hxy
    · by_cases hj : j = none
      · subst j
        exact closure_same_chain none hxy
      · have step : generator (p := p) (h := h) (none, s) (j, s) := Or.inr ⟨rfl, hj, rfl⟩
        exact Relation.ReflTransGen.head step (closure_same_chain j hxy)

/-- The omitted-next / included-last comparison on gaps of the original poset. -/
def gapLt (x y : Gap p h) : Prop :=
  ∃ (hx : x.2.val < 3 * h + 2) (hy : 0 < y.2.val),
    elementLE (x.1, ⟨x.2.val, hx⟩) (y.1, ⟨y.2.val - 1, by have := y.2.isLt; omega⟩)

theorem gapLt_iff (x y : Gap p h) :
    gapLt x y ↔ x.2.val < y.2.val ∧ (x.1 = y.1 ∨ x.1 = none) := by
  have hy := y.2.isLt
  constructor
  · rintro ⟨_, hpos, hle, hi⟩
    change x.2.val ≤ y.2.val - 1 at hle
    exact ⟨by omega, hi⟩
  · rintro ⟨hlt, hi⟩
    exact ⟨by omega, by omega, by change x.2.val ≤ y.2.val - 1; omega, hi⟩

def gapGraph (p h : ℕ) : SimpleGraph (Gap p h) where
  Adj x y := gapLt x y ∨ gapLt y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x => by simp [gapLt_iff]⟩

private theorem gap_adj_iff (x y : Gap p h) :
    (gapGraph p h).Adj x y ↔ (x.2.val < y.2.val ∧ (x.1 = y.1 ∨ x.1 = none)) ∨
      (y.2.val < x.2.val ∧ (y.1 = x.1 ∨ y.1 = none)) := by
  simp only [gapGraph, gapLt_iff]

theorem center_leaf_gap_adj (j : Fin p) (s u : Fin (3 * h + 3)) :
    (gapGraph p h).Adj (none, s) (some j, u) ↔ s.val < u.val := by
  simp [gap_adj_iff]

/-- A static interaction is exactly a mixed rectangle on two distinct whole original chains. -/
theorem static_adj_iff (i j : Chain p) : (staticGraph p).Adj i j ↔ i ≠ j ∧
    (∃ s u : Fin (3 * h + 3), (gapGraph p h).Adj (i, s) (j, u)) ∧
    (∃ s u : Fin (3 * h + 3), ¬(gapGraph p h).Adj (i, s) (j, u)) := by
  have centerToLeaf (l : Fin p) : ∃ s u : Fin (3 * h + 3), (gapGraph p h).Adj (none, s) (some l, u) :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, (center_leaf_gap_adj _ _ _).mpr Nat.zero_lt_one⟩
  have zero : ∀ a b : Chain p, ∃ s u : Fin (3 * h + 3), ¬(gapGraph p h).Adj (a, s) (b, u) := by
    intro a b
    exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, by simp [gap_adj_iff]⟩
  cases i with
  | none =>
      cases j with
      | none => simp [staticGraph]
      | some j => simp [staticGraph, SimpleGraph.starGraph_adj, centerToLeaf j, zero]
  | some i =>
      cases j with
      | none =>
          obtain ⟨s, u, ha⟩ := centerToLeaf i
          simp [staticGraph, SimpleGraph.starGraph_adj, zero, show (∃ s u : Fin (3 * h + 3),
            (gapGraph p h).Adj (some i, s) (none, u)) from ⟨u, s, ha.symm⟩]
      | some j =>
          constructor
          · simp [staticGraph, SimpleGraph.starGraph_adj]
          · rintro ⟨hn, ⟨s, u, ha⟩, _⟩
            have hij : i ≠ j := fun e => hn (congrArg some e)
            simp [gap_adj_iff, hij, Ne.symm hij] at ha

private theorem same_chain_gap_adj {x y : Gap p h} (he : x.1 = y.1) (hn : x ≠ y) :
    (gapGraph p h).Adj x y := by
  have hp : x.2.val ≠ y.2.val := fun hh => hn (Prod.ext he (Fin.ext hh))
  rw [gap_adj_iff]
  rcases lt_or_gt_of_ne hp with h | h
  · exact Or.inl ⟨h, Or.inl he⟩
  · exact Or.inr ⟨h, Or.inl he.symm⟩

/-- The checkpoint partition as a surjective assignment of each original gap to one bag. -/
def bagOf : Gap p h → Bag p h
  | (none, s) => .inl ⟨s.val / 3, by have := s.isLt; omega⟩
  | (some j, u) => .inr (j, ⟨(u.val + 1) / 3, by have := u.isLt; omega⟩)

@[simp] theorem owner_bagOf (q : Gap p h) : owner (bagOf q) = q.1 := by
  obtain ⟨i, s⟩ := q
  cases i <;> rfl

theorem bagOf_center_iff (q : Gap p h) (t : Fin (h + 1)) :
    bagOf q = .inl t ↔ q.1 = none ∧ 3 * t.val ≤ q.2.val ∧ q.2.val ≤ 3 * t.val + 2 := by
  obtain ⟨i, s⟩ := q
  cases i <;> simp [bagOf, Fin.ext_iff]; omega

theorem bagOf_leaf_iff (q : Gap p h) (j : Fin p) (b : Fin (h + 2)) :
    bagOf q = .inr (j, b) ↔ q.1 = some j ∧ 3 * b.val ≤ q.2.val + 1 ∧ q.2.val + 1 ≤ 3 * b.val + 2 := by
  obtain ⟨i, s⟩ := q
  cases i with
  | none => simp [bagOf]
  | some i =>
      simp only [bagOf, Sum.inr.injEq, Prod.mk.injEq, Option.some.injEq, Fin.ext_iff]
      constructor <;> rintro ⟨he, h⟩ <;> exact ⟨he, by omega⟩

theorem bagOf_surjective : Function.Surjective (bagOf (p := p) (h := h)) := by
  intro b
  cases b with
  | inl t =>
      have ht := t.isLt
      exact ⟨(none, ⟨3 * t.val, by omega⟩), (bagOf_center_iff _ _).mpr ⟨rfl, le_rfl, by
        change 3 * t.val ≤ 3 * t.val + 2
        omega⟩⟩
  | inr b =>
      obtain ⟨j, b⟩ := b
      have hb := b.isLt
      refine ⟨(some j, ⟨3 * b.val - 1, by omega⟩), (bagOf_leaf_iff _ _ _).mpr ⟨rfl, ?_, ?_⟩⟩
      · change 3 * b.val ≤ (3 * b.val - 1) + 1
        omega
      · change (3 * b.val - 1) + 1 ≤ 3 * b.val + 2
        omega

/-- There is an original edge and an original nonedge in the two checkpoint fibers. -/
def mixed (b c : Bag p h) : Prop :=
  (∃ x y : Gap p h, bagOf x = b ∧ bagOf y = c ∧ (gapGraph p h).Adj x y) ∧
  (∃ x y : Gap p h, bagOf x = b ∧ bagOf y = c ∧ ¬(gapGraph p h).Adj x y)

private theorem mixed_symm {b c : Bag p h} (hm : mixed b c) : mixed c b := by
  obtain ⟨⟨x, y, hx, hy, edge⟩, ⟨x', y', hx', hy', noedge⟩⟩ := hm
  exact ⟨⟨y, x, hy, hx, edge.symm⟩, ⟨y', x', hy', hx', fun e => noedge e.symm⟩⟩

private theorem not_mixed_of_owner_eq {b c : Bag p h} (ht : owner b = owner c) (hne : b ≠ c) :
    ¬mixed b c := by
  rintro ⟨_, x, y, hx, hy, hn⟩
  have hxo : x.1 = owner b := by rw [← hx, owner_bagOf]
  have hyo : y.1 = owner c := by rw [← hy, owner_bagOf]
  exact hn (same_chain_gap_adj (hxo.trans (ht.trans hyo.symm))
    (fun hxy => hne (hx.symm.trans (hxy ▸ hy))))

private theorem mixed_center_leaf_iff (t : Fin (h + 1)) (j : Fin p) (b : Fin (h + 2)) :
    mixed (.inl t) (.inr (j, b)) ↔ b.val = t.val ∨ b.val = t.val + 1 := by
  constructor
  · rintro ⟨⟨⟨i, s⟩, ⟨l, u⟩, hs, hu, he⟩, ⟨⟨i', s'⟩, ⟨l', u'⟩, hs', hu', hn⟩⟩
    obtain ⟨rfl, hlo, _⟩ := (bagOf_center_iff _ _).mp hs
    obtain ⟨rfl, _, hhi⟩ := (bagOf_leaf_iff _ _ _).mp hu
    obtain ⟨rfl, _, hlo'⟩ := (bagOf_center_iff _ _).mp hs'
    obtain ⟨rfl, hhi', _⟩ := (bagOf_leaf_iff _ _ _).mp hu'
    rw [center_leaf_gap_adj] at he hn
    change 3 * t.val ≤ s.val at hlo
    change u.val + 1 ≤ 3 * b.val + 2 at hhi
    change s'.val ≤ 3 * t.val + 2 at hlo'
    change 3 * b.val ≤ u'.val + 1 at hhi'
    omega
  · intro hb
    have ht := t.isLt
    let lo : Fin (3 * h + 3) := ⟨3 * t.val, by omega⟩
    let hi : Fin (3 * h + 3) := ⟨3 * t.val + 2, by omega⟩
    let u : Fin (3 * h + 3) := ⟨if b.val = t.val then 3 * t.val + 1 else 3 * t.val + 2, by
      split <;> omega⟩
    have hlo : bagOf (none, lo) = (.inl t : Bag p h) := (bagOf_center_iff _ _).mpr ⟨rfl, le_rfl, by
      dsimp [lo]; omega⟩
    have hhi : bagOf (none, hi) = (.inl t : Bag p h) := (bagOf_center_iff _ _).mpr ⟨rfl, by
      dsimp [hi]; omega, le_rfl⟩
    have hu : bagOf (some j, u) = (.inr (j, b) : Bag p h) := by
      apply (bagOf_leaf_iff _ _ _).mpr
      refine ⟨rfl, ?_, ?_⟩ <;> dsimp [u] <;> split <;> omega
    refine ⟨⟨(none, lo), (some j, u), hlo, hu, ?_⟩, ⟨(none, hi), (some j, u), hhi, hu, ?_⟩⟩
    all_goals rw [center_leaf_gap_adj]; dsimp [lo, hi, u]; split <;> omega

/-- The ladder graph is exactly the red graph of the explicit original gaps at this partition. -/
theorem checkpoint_adj_iff (b c : Bag p h) : (graph p h).Adj b c ↔ b ≠ c ∧ mixed b c := by
  cases b with
  | inl t =>
      cases c with
      | inl u =>
          exact ⟨False.elim, fun ⟨hn, hm⟩ => not_mixed_of_owner_eq (b := .inl t) (c := .inl u) rfl hn hm⟩
      | inr c =>
          obtain ⟨j, b⟩ := c
          simpa [graph, red] using (mixed_center_leaf_iff t j b).symm
  | inr b =>
      obtain ⟨j, b⟩ := b
      cases c with
      | inl t =>
          simpa [graph, red, show mixed (.inr (j, b)) (.inl t) ↔ mixed (.inl t) (.inr (j, b)) from
            ⟨mixed_symm, mixed_symm⟩] using (mixed_center_leaf_iff t j b).symm
      | inr c =>
          obtain ⟨l, c⟩ := c
          refine ⟨False.elim, fun ⟨hne, hm⟩ => ?_⟩
          by_cases he : j = l
          · subst l
            exact not_mixed_of_owner_eq (b := .inr (j, b)) (c := .inr (j, c)) rfl hne hm
          · obtain ⟨⟨i, s⟩, ⟨i', u⟩, hs, hu, ha⟩ := hm.1
            obtain ⟨rfl, _, _⟩ := (bagOf_leaf_iff _ _ _).mp hs
            obtain ⟨rfl, _, _⟩ := (bagOf_leaf_iff _ _ _).mp hu
            simp [gap_adj_iff, he, Ne.symm he] at ha

end Minerva.Experiments.ChainContraction.Ladder

/--
info: 'Minerva.Experiments.ChainContraction.Ladder.checkpoint_adj_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.ChainContraction.Ladder.checkpoint_adj_iff

/--
info: 'Minerva.Experiments.ChainContraction.Ladder.catalogue_lower_bound_at_chain_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.ChainContraction.Ladder.catalogue_lower_bound_at_chain_count

import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Order.Units
import Std.Tactic.BVDecide.LRAT.Internal.Clause
import MinervaOrder.FairClosure
import MinervaOrder.FloorFamily

/-!
# Signed feedback and the fork (S825 intake)

The question. The refusals of the door calculus introduce forks and wedges that the
monotone doors never show. Are those behaviours governed by the signs of the arcs of the
interaction graph, as in the discrete feedback rules for asynchronous networks?

The model. A finite station set `ι`; a global state is a vector of naturals, so every
local carrier is a chain and adjacency is a raise by one. A network is a map on states.
The raw signed arc `j → i` is witnessed by an adjacent raise of `j` that moves the target
of `i` up (positive) or down (negative). A circuit is a nonempty list of distinct
stations, each receiving an arc from the next, and it is positive when the product of its
signs is one.

What the module owns:

* the positive feedback rule for fixed points: two distinct fixed points of a network
  force a positive circuit whose stations all lie where the fixed points differ
  (`exists_positive_circuit`); the proof walks from one fixed point to the other by unit
  moves and reads the sign of each first change, then closes the in-arc map into an
  orbit whose sign product telescopes to one;
* monotone and antitone dependencies carry only one sign (`not_negArc_of_monotone`,
  `not_posArc_of_antitone`);
* the placement of the refusals: the network of any monotone gate has no negative arc
  (`gateNet_no_negArc`); the disjunctive and conjunctive gates have the same signed
  interaction graph (`arc_orNet_iff_andNet`) while only the conjunctive reachable family
  is intersection-closed (`or_and_same_signs_different_closure`), so that refusal is
  closure and not sign; the non-monotone guard carries both signs on one pair (`guardNet_arcs`); roster
  membership is antitone into the meet while reports are positive (`meetNet_arcs`);
* the latching fork: two inflationary latches with mutual inhibition fork from the empty
  state into two fixed points (`forkNet_fixed`), carry the two negative cross arcs whose
  circuit is positive (`forkNet_arcs`, `forkNet_positive_circuit`), and their local family
  is inflationary, not determinate, and not locally confluent on its cone
  (`forkLocal_inflationary`, `forkNet_not_determinate`, `forkNet_not_localConfluent`): the
  fork is the failure of local confluence layer, and it forces the positive
  circuit of this one;
* the wedge shape: a common fixed point is exactly a state with no strict step
  (`commonFixed_iff_no_step`), and a path out of a parked state through the union of the
  window relation and a reset relation starts with a reset (`escape_starts_with_reset`).

Non-claims. The negative rule, a cyclic attractor forces a negative circuit, is not
mechanized; the potentials exclude cyclic attractors for every inflationary family
and are stronger on that class. The rule for several attractors under unitary update, the
local threshold graphs, and the fiberwise adversarial extension stay with the report.
Terminality of a wedge is definitional and no sign premise enters it. No admissibility
algorithm is stated here; the Rust twin runs the parity check at carrier size.
-/

namespace MinervaOrder.SignedFeedback

open MinervaOrder.FairClosure

variable {ι : Type*}

/-- A global state: one natural per station. -/
abbrev State (ι : Type*) := ι → ℕ

/-- A network: the synchronous target of every station. -/
abbrev Network (ι : Type*) := State ι → State ι

section Arcs

variable [DecidableEq ι]

/-- Raise coordinate `j` by one. -/
def raise (j : ι) (x : State ι) : State ι := Function.update x j (x j + 1)

theorem le_raise (j : ι) (x : State ι) : x ≤ raise j x := by
  intro k
  by_cases hk : k = j
  · subst hk; simp [raise]
  · simp [raise, hk]

/-- The raw signed arc `j → i`: some adjacent raise of `j` moves the target of `i` in the
direction `s`. Both signs may hold on one pair. -/
def Arc (F : Network ι) (j i : ι) (s : ℤˣ) : Prop :=
  ∃ x, (s = 1 ∧ F x i < F (raise j x) i) ∨ (s = -1 ∧ F (raise j x) i < F x i)

theorem arc_pos_iff {F : Network ι} {j i : ι} : Arc F j i 1 ↔ ∃ x, F x i < F (raise j x) i := by
  constructor
  · rintro ⟨x, ⟨_, h⟩ | ⟨h1, _⟩⟩
    · exact ⟨x, h⟩
    · exact absurd h1 (by decide)
  · rintro ⟨x, h⟩; exact ⟨x, Or.inl ⟨rfl, h⟩⟩

theorem arc_neg_iff {F : Network ι} {j i : ι} : Arc F j i (-1) ↔ ∃ x, F (raise j x) i < F x i := by
  constructor
  · rintro ⟨x, ⟨h1, _⟩ | ⟨_, h⟩⟩
    · exact absurd h1 (by decide)
    · exact ⟨x, h⟩
  · rintro ⟨x, h⟩; exact ⟨x, Or.inr ⟨rfl, h⟩⟩

/-- A monotone target has no negative in-arc. -/
theorem not_negArc_of_monotone {F : Network ι} {i : ι} (h : Monotone fun x => F x i) (j : ι) :
    ¬Arc F j i (-1) := by
  rw [arc_neg_iff]
  rintro ⟨x, hx⟩
  exact absurd (h (le_raise j x)) (not_le.mpr hx)

/-- A target that never falls under a raise of `j` has no negative arc from `j`. -/
theorem not_negArc_of_raise_le {F : Network ι} {j i : ι} (h : ∀ x, F x i ≤ F (raise j x) i) :
    ¬Arc F j i (-1) := by
  rw [arc_neg_iff]
  rintro ⟨x, hx⟩
  exact absurd (h x) (not_le.mpr hx)

/-- A target that never rises under a raise of `j` has no positive arc from `j`. -/
theorem not_posArc_of_raise_ge {F : Network ι} {j i : ι} (h : ∀ x, F (raise j x) i ≤ F x i) :
    ¬Arc F j i 1 := by
  rw [arc_pos_iff]
  rintro ⟨x, hx⟩
  exact absurd (h x) (not_le.mpr hx)

/-- An antitone target has no positive in-arc. -/
theorem not_posArc_of_antitone {F : Network ι} {i : ι} (h : Antitone fun x => F x i) (j : ι) :
    ¬Arc F j i 1 := by
  rw [arc_pos_iff]
  rintro ⟨x, hx⟩
  exact absurd (h (le_raise j x)) (not_le.mpr hx)

/-- A simple signed circuit: `n` distinct stations, each receiving an arc from the next one
around the cycle. -/
structure Circuit (F : Network ι) where
  n : ℕ
  pos : 0 < n
  vert : Fin n → ι
  inj : Function.Injective vert
  sign : Fin n → ℤˣ
  arc : ∀ k, Arc F (vert (finRotate n k)) (vert k) (sign k)

/-- The circuit's sign product is one. -/
def Circuit.Positive {F : Network ι} (c : Circuit F) : Prop := ∏ k, c.sign k = 1

end Arcs

/-! ## The positive feedback rule for fixed points -/

section FixedPoints

variable [DecidableEq ι]

/-- The direction from `p` to `q` at a station. -/
def sgn (p q : State ι) (v : ι) : ℤˣ := if p v < q v then 1 else -1

/-- `x` lies in the box spanned by `p` and `q`. -/
def InBox (p q x : State ι) : Prop := ∀ k, min (p k) (q k) ≤ x k ∧ x k ≤ max (p k) (q k)

/-- The unit distance from `x` to `q`. -/
def dist [Fintype ι] (x q : State ι) : ℕ := ∑ k, (max (x k) (q k) - min (x k) (q k))

omit [DecidableEq ι] in
theorem inBox_self (p q : State ι) : InBox p q p := fun _ => ⟨min_le_left _ _, le_max_left _ _⟩

/-- Lower coordinate `j` by one. -/
def lower (j : ι) (x : State ι) : State ι := Function.update x j (x j - 1)

theorem raise_lower {j : ι} {x : State ι} (h : 0 < x j) : raise j (lower j x) = x := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [raise, lower]; omega
  · simp [raise, lower, hk]

theorem dist_raise_lt [Fintype ι] {x q : State ι} {j : ι} (h : x j < q j) :
    dist (raise j x) q < dist x q := by
  unfold dist
  apply Finset.sum_lt_sum
  · intro k _
    by_cases hk : k = j
    · subst hk; simp [raise]; omega
    · simp [raise, hk]
  · exact ⟨j, Finset.mem_univ j, by simp [raise]; omega⟩

theorem dist_lower_lt [Fintype ι] {x q : State ι} {j : ι} (h : q j < x j) :
    dist (lower j x) q < dist x q := by
  unfold dist
  apply Finset.sum_lt_sum
  · intro k _
    by_cases hk : k = j
    · subst hk; simp [lower]; omega
    · simp [lower, hk]
  · exact ⟨j, Finset.mem_univ j, by simp [lower]; omega⟩

theorem inBox_raise {p q x : State ι} (hbox : InBox p q x) {j : ι} (h : x j < q j) :
    InBox p q (raise j x) := by
  intro k
  by_cases hk : k = j
  · subst hk
    have := hbox k
    simp only [raise, Function.update_self]
    constructor <;> omega
  · simpa [raise, hk] using hbox k

theorem inBox_lower {p q x : State ι} (hbox : InBox p q x) {j : ι} (h : q j < x j) :
    InBox p q (lower j x) := by
  intro k
  by_cases hk : k = j
  · subst hk
    have := hbox k
    simp only [lower, Function.update_self]
    constructor <;> omega
  · simpa [lower, hk] using hbox k

/-- Discrete intermediate value: if an irreflexive `R` that splits across any middle value
relates `g x` to `g q`, some unit move toward `q` inside the box relates the two sides of one
raise, at a station where `p` and `q` differ. -/
theorem exists_unit_witness [Fintype ι] {p q : State ι} (g : State ι → ℕ) (R : ℕ → ℕ → Prop)
    (hirr : ∀ a, ¬R a a) (hR : ∀ a b c, R a c → R a b ∨ R b c) :
    ∀ (d : ℕ) (x : State ι), dist x q = d → InBox p q x → R (g x) (g q) →
      ∃ z j, InBox p q z ∧ p j ≠ q j ∧
        ((p j < q j ∧ R (g z) (g (raise j z))) ∨ (q j < p j ∧ R (g (raise j z)) (g z))) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro x hd hbox hR₀
  by_cases hxq : x = q
  · subst hxq; exact absurd hR₀ (hirr _)
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ q j := by
    by_contra h
    exact hxq (funext fun k => not_not.mp (not_exists.mp h k))
  rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
  · have hpj : p j < q j := by have := hbox j; omega
    rcases hR _ (g (raise j x)) _ hR₀ with h | h
    · exact ⟨x, j, hbox, hpj.ne, Or.inl ⟨hpj, h⟩⟩
    · exact ih _ (hd ▸ dist_raise_lt hlt) _ rfl (inBox_raise hbox hlt) h
  · have hqj : q j < p j := by have := hbox j; omega
    rcases hR _ (g (lower j x)) _ hR₀ with h | h
    · refine ⟨lower j x, j, inBox_lower hbox hgt, hqj.ne', Or.inr ⟨hqj, ?_⟩⟩
      rwa [raise_lower (by omega)]
    · exact ih _ (hd ▸ dist_lower_lt hgt) _ rfl (inBox_lower hbox hgt) h

/-- Every station where two fixed points differ has an in-arc from such a station, with the
sign of the two directions multiplied. -/
theorem exists_in_arc [Fintype ι] {F : Network ι} {p q : State ι} (hp : F p = p) (hq : F q = q)
    {i : ι} (hi : p i ≠ q i) :
    ∃ j, p j ≠ q j ∧ Arc F j i (sgn p q j * sgn p q i) := by
  rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
  · have h0 : F p i < F q i := by rw [hp, hq]; exact hlt
    obtain ⟨z, j, _, hj, h⟩ := exists_unit_witness (p := p) (q := q) (fun x => F x i) (· < ·)
      (fun a => lt_irrefl a) (fun a b c hac => by omega) _ p rfl (inBox_self p q) h0
    refine ⟨j, hj, ?_⟩
    rcases h with ⟨hpj, hz⟩ | ⟨hqj, hz⟩
    · simp only [sgn, if_pos hpj, if_pos hlt, one_mul]
      exact arc_pos_iff.mpr ⟨z, hz⟩
    · simp only [sgn, if_neg (not_lt.mpr hqj.le), if_pos hlt, mul_one]
      exact arc_neg_iff.mpr ⟨z, hz⟩
  · have h0 : F q i < F p i := by rw [hp, hq]; exact hgt
    obtain ⟨z, j, _, hj, h⟩ := exists_unit_witness (p := p) (q := q) (fun x => F x i) (· > ·)
      (fun a => lt_irrefl a) (fun a b c hac => by omega) _ p rfl (inBox_self p q) h0
    refine ⟨j, hj, ?_⟩
    rcases h with ⟨hpj, hz⟩ | ⟨hqj, hz⟩
    · simp only [sgn, if_pos hpj, if_neg (not_lt.mpr hgt.le), mul_neg, mul_one]
      exact arc_neg_iff.mpr ⟨z, hz⟩
    · simp only [sgn, if_neg (not_lt.mpr hqj.le), if_neg (not_lt.mpr hgt.le), neg_mul, one_mul,
        neg_neg]
      exact arc_pos_iff.mpr ⟨z, hz⟩

omit [DecidableEq ι] in
/-- Around a periodic orbit, the rotated index is one more application. -/
theorem iterate_finRotate {D : Type*} (f : D → D) (w : D) {n : ℕ}
    (h : Function.IsPeriodicPt f n w) (hn : 0 < n) (k : Fin n) :
    f^[(finRotate n k : ℕ)] w = f (f^[k] w) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [coe_finRotate]
  split_ifs with hk
  · subst hk
    simp only [Fin.val_last, Function.iterate_zero, id]
    have hm : f^[m + 1] w = w := h
    rw [Function.iterate_succ_apply'] at hm
    exact hm.symm
  · exact Function.iterate_succ_apply' f _ w

/-- The positive feedback rule for fixed points: two distinct fixed points force a positive
circuit whose stations all lie where the fixed points differ. -/
theorem exists_positive_circuit [Fintype ι] {F : Network ι} {p q : State ι} (hp : F p = p)
    (hq : F q = q) (hne : p ≠ q) :
    ∃ c : Circuit F, c.Positive ∧ ∀ k, p (c.vert k) ≠ q (c.vert k) := by
  classical
  let D := {v : ι // p v ≠ q v}
  have hD : ∃ v : D, True := by
    by_contra h
    exact hne (funext fun k => not_not.mp fun hk => h ⟨⟨k, hk⟩, trivial⟩)
  obtain ⟨v₀, _⟩ := hD
  choose nxt hnxt using fun v : D => exists_in_arc hp hq v.2
  let f : D → D := fun v => ⟨nxt v, (hnxt v).1⟩
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n] v₀
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  set w := f^[a] v₀ with hw
  have hper : Function.IsPeriodicPt f (b - a) w := by
    show f^[b - a] (f^[a] v₀) = f^[a] v₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact heq.symm
  have hpos : 0 < Function.minimalPeriod f w := hper.minimalPeriod_pos (by omega)
  have hrot := iterate_finRotate f w (Function.isPeriodicPt_minimalPeriod f w) hpos
  refine ⟨⟨Function.minimalPeriod f w, hpos, fun k => (f^[k] w).1, ?_,
    fun k => sgn p q (f^[(finRotate _ k : ℕ)] w).1 * sgn p q (f^[k] w).1, fun k => ?_⟩, ?_,
    fun k => (f^[k] w).2⟩
  · intro k l hkl
    have h' : f^[k] w = f^[l] w := Subtype.val_injective (by exact hkl)
    exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod k.2 l.2).mp h')
  · show Arc F (f^[(finRotate _ k : ℕ)] w).1 (f^[k] w).1 _
    rw [hrot k]
    exact (hnxt (f^[k] w)).2
  · show ∏ k, sgn p q (f^[(finRotate _ k : ℕ)] w).1 * sgn p q (f^[k] w).1 = 1
    rw [Finset.prod_mul_distrib]
    have := Fintype.prod_equiv (finRotate (Function.minimalPeriod f w))
      (fun k => sgn p q (f^[(finRotate _ k : ℕ)] w).1) (fun k => sgn p q (f^[(k : ℕ)] w).1)
      (fun _ => rfl)
    rw [this]
    exact Int.units_mul_self _

end FixedPoints


/-! ## Refusal placements

Each refusal of the door calculus is placed by its signed arcs. States are naturals; a
Boolean coordinate reads `0` as false and any positive value as true.
-/

section Placements

variable [DecidableEq ι] [Fintype ι]

/-- The executed set of a state: the stations with a positive coordinate. -/
def supp (x : State ι) : Finset ι := Finset.univ.filter fun k => 0 < x k

omit [DecidableEq ι] in
theorem mem_supp {x : State ι} {k : ι} : k ∈ supp x ↔ 0 < x k := by
  simp [supp]

omit [DecidableEq ι] in
theorem supp_mono {x y : State ι} (h : x ≤ y) : supp x ⊆ supp y := fun k hk =>
  mem_supp.mpr (lt_of_lt_of_le (mem_supp.mp hk) (h k))

open Classical in
/-- The indicator network of a gate: station `i` reads one when the gate enables it at the
executed set of the state. -/
noncomputable def gateNet (G : FiberConnectivity.MonotoneGate ι) : Network ι :=
  fun x i => if G.Enabled i (supp x) then 1 else 0

/-- The network of a monotone gate has no negative arc anywhere. -/
theorem gateNet_no_negArc (G : FiberConnectivity.MonotoneGate ι) (j i : ι) :
    ¬Arc (gateNet G) j i (-1) := by
  refine not_negArc_of_raise_le fun x => ?_
  unfold gateNet
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (G.mono i _ _ (supp_mono (le_raise j x)) h1) h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- The disjunctive gate: the output is enabled once either input has executed. -/
def orGate3 : FiberConnectivity.MonotoneGate (Fin 3) where
  Enabled i s := i = 2 → (0 ∈ s ∨ 1 ∈ s)
  mono _ _ _ hst h hi := (h hi).imp (hst ·) (hst ·)

/-- The conjunctive gate: the output is enabled once both inputs have executed. -/
def andGate3 : FiberConnectivity.MonotoneGate (Fin 3) where
  Enabled i s := i = 2 → (0 ∈ s ∧ 1 ∈ s)
  mono _ _ _ hst h hi := ⟨hst (h hi).1, hst (h hi).2⟩

theorem orGate3_feasible_iff (s : Finset (Fin 3)) :
    orGate3.Feasible s ↔ (2 ∈ s → 0 ∈ s ∨ 1 ∈ s) := by
  constructor
  · intro h
    induction h with
    | empty => simp
    | insert _ hx hen ih =>
      rename_i s x
      intro h2
      rcases Finset.mem_insert.mp h2 with rfl | h2
      · exact (hen rfl).imp (Finset.mem_insert_of_mem ·) (Finset.mem_insert_of_mem ·)
      · exact (ih h2).imp (Finset.mem_insert_of_mem ·) (Finset.mem_insert_of_mem ·)
  · intro h
    induction hn : s.card generalizing s with
    | zero =>
      rw [Finset.card_eq_zero.mp hn]
      exact FiberConnectivity.MonotoneGate.Feasible.empty
    | succ n ih =>
      by_cases h2 : 2 ∈ s
      · have hs : s = insert 2 (s.erase 2) := (Finset.insert_erase h2).symm
        rw [hs]
        refine FiberConnectivity.MonotoneGate.Feasible.insert (ih _ ?_ ?_)
          (Finset.notMem_erase 2 s) ?_
        · intro h; exact absurd (Finset.mem_erase.mp h).1 (by decide)
        · rw [Finset.card_erase_of_mem h2, hn]; rfl
        · intro _
          exact (h h2).imp (fun h0 => Finset.mem_erase.mpr ⟨by decide, h0⟩)
            (fun h1 => Finset.mem_erase.mpr ⟨by decide, h1⟩)
      · obtain ⟨e, he⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
        have hs : s = insert e (s.erase e) := (Finset.insert_erase he).symm
        rw [hs]
        refine FiberConnectivity.MonotoneGate.Feasible.insert (ih _ ?_ ?_)
          (Finset.notMem_erase e s) ?_
        · intro h'; exact absurd (Finset.mem_erase.mp h').2 h2
        · rw [Finset.card_erase_of_mem he, hn]; rfl
        · intro he2; subst he2; exact absurd he h2

theorem andGate3_feasible_iff (s : Finset (Fin 3)) :
    andGate3.Feasible s ↔ (2 ∈ s → 0 ∈ s ∧ 1 ∈ s) := by
  constructor
  · intro h
    induction h with
    | empty => simp
    | insert _ hx hen ih =>
      rename_i s x
      intro h2
      rcases Finset.mem_insert.mp h2 with rfl | h2
      · exact ⟨Finset.mem_insert_of_mem (hen rfl).1, Finset.mem_insert_of_mem (hen rfl).2⟩
      · exact ⟨Finset.mem_insert_of_mem (ih h2).1, Finset.mem_insert_of_mem (ih h2).2⟩
  · intro h
    induction hn : s.card generalizing s with
    | zero =>
      rw [Finset.card_eq_zero.mp hn]
      exact FiberConnectivity.MonotoneGate.Feasible.empty
    | succ n ih =>
      by_cases h2 : 2 ∈ s
      · have hs : s = insert 2 (s.erase 2) := (Finset.insert_erase h2).symm
        rw [hs]
        refine FiberConnectivity.MonotoneGate.Feasible.insert (ih _ ?_ ?_)
          (Finset.notMem_erase 2 s) ?_
        · intro h; exact absurd (Finset.mem_erase.mp h).1 (by decide)
        · rw [Finset.card_erase_of_mem h2, hn]; rfl
        · intro _
          exact ⟨Finset.mem_erase.mpr ⟨by decide, (h h2).1⟩,
            Finset.mem_erase.mpr ⟨by decide, (h h2).2⟩⟩
      · obtain ⟨e, he⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
        have hs : s = insert e (s.erase e) := (Finset.insert_erase he).symm
        rw [hs]
        refine FiberConnectivity.MonotoneGate.Feasible.insert (ih _ ?_ ?_)
          (Finset.notMem_erase e s) ?_
        · intro h'; exact absurd (Finset.mem_erase.mp h').2 h2
        · rw [Finset.card_erase_of_mem he, hn]; rfl
        · intro he2; subst he2; exact absurd he h2

open Classical in
/-- The disjunctive gate's reachable family is not intersection-closed. -/
theorem orGate3_not_interClosed :
    ¬FloorFamily.InterClosed (Finset.univ.powerset.filter orGate3.Feasible) := by
  intro h
  have hmem := h {0, 2} (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (orGate3_feasible_iff _).mpr fun _ => Or.inl (by decide)⟩)
    {1, 2} (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (orGate3_feasible_iff _).mpr fun _ => Or.inr (by decide)⟩)
  rw [Finset.mem_filter, show ({0, 2} : Finset (Fin 3)) ∩ {1, 2} = {2} by decide,
    orGate3_feasible_iff] at hmem
  exact absurd (hmem.2 (by decide)) (by decide)

open Classical in
/-- The conjunctive gate's reachable family is intersection-closed. -/
theorem andGate3_interClosed :
    FloorFamily.InterClosed (Finset.univ.powerset.filter andGate3.Feasible) := by
  intro x hx y hy
  rw [Finset.mem_filter, andGate3_feasible_iff] at hx hy ⊢
  refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun h2 => ?_⟩
  obtain ⟨hx2, hy2⟩ := Finset.mem_inter.mp h2
  exact ⟨Finset.mem_inter.mpr ⟨(hx.2 hx2).1, (hy.2 hy2).1⟩,
    Finset.mem_inter.mpr ⟨(hx.2 hx2).2, (hy.2 hy2).2⟩⟩

/-- The disjunctive gate's network. -/
noncomputable abbrev orNet : Network (Fin 3) := gateNet orGate3

/-- The conjunctive gate's network. -/
noncomputable abbrev andNet : Network (Fin 3) := gateNet andGate3

theorem supp_zero : supp (fun _ : Fin 3 => 0) = ∅ := by decide

open Classical in
/-- The disjunctive gate has positive arcs from both inputs into the output and, as every
monotone gate, no negative arc. -/
theorem orNet_arcs : Arc orNet 0 2 1 ∧ Arc orNet 1 2 1 ∧ ∀ j i, ¬Arc orNet j i (-1) := by
  refine ⟨arc_pos_iff.mpr ⟨fun _ => 0, ?_⟩, arc_pos_iff.mpr ⟨fun _ => 0, ?_⟩,
    gateNet_no_negArc orGate3⟩
  · show (if orGate3.Enabled 2 (supp _) then 1 else 0) < if orGate3.Enabled 2 (supp _) then 1 else 0
    rw [if_neg, if_pos]
    · exact Nat.zero_lt_one
    · exact fun _ => Or.inl (mem_supp.mpr (by simp [raise]))
    · intro h; rcases h rfl with h | h <;> simp [supp] at h
  · show (if orGate3.Enabled 2 (supp _) then 1 else 0) < if orGate3.Enabled 2 (supp _) then 1 else 0
    rw [if_neg, if_pos]
    · exact Nat.zero_lt_one
    · exact fun _ => Or.inr (mem_supp.mpr (by simp [raise]))
    · intro h; rcases h rfl with h | h <;> simp [supp] at h

open Classical in
/-- The conjunctive gate has the same signed arcs into the output. -/
theorem andNet_arcs : Arc andNet 0 2 1 ∧ Arc andNet 1 2 1 ∧ ∀ j i, ¬Arc andNet j i (-1) := by
  refine ⟨arc_pos_iff.mpr ⟨![0, 1, 0], ?_⟩, arc_pos_iff.mpr ⟨![1, 0, 0], ?_⟩,
    gateNet_no_negArc andGate3⟩
  · show (if andGate3.Enabled 2 (supp _) then 1 else 0) < if andGate3.Enabled 2 (supp _) then 1 else 0
    rw [if_neg, if_pos]
    · exact Nat.zero_lt_one
    · exact fun _ => ⟨mem_supp.mpr (by simp [raise]), mem_supp.mpr (by simp [raise])⟩
    · intro h; have := (h rfl).1; simp [supp] at this
  · show (if andGate3.Enabled 2 (supp _) then 1 else 0) < if andGate3.Enabled 2 (supp _) then 1 else 0
    rw [if_neg, if_pos]
    · exact Nat.zero_lt_one
    · exact fun _ => ⟨mem_supp.mpr (by simp [raise]), mem_supp.mpr (by simp [raise])⟩
    · intro h; have := (h rfl).2; simp [supp] at this

/-- In a gate on three stations whose inputs are always enabled and whose output reads
only the inputs, every arc is a positive arc from an input into the output. -/
theorem arc_gateNet_output {G : FiberConnectivity.MonotoneGate (Fin 3)}
    (hin : ∀ i s, i ≠ 2 → G.Enabled i s)
    (h2 : ∀ x : State (Fin 3), G.Enabled 2 (supp (raise 2 x)) ↔ G.Enabled 2 (supp x))
    {j i : Fin 3} {s : ℤˣ} (h : Arc (gateNet G) j i s) : i = 2 ∧ s = 1 ∧ j ≠ 2 := by
  classical
  have hval : ∀ x, i ≠ 2 → gateNet G x i = 1 := fun x hi => by
    unfold gateNet; rw [if_pos (hin i _ hi)]
  have hs : s = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · rfl
    · exact absurd h (gateNet_no_negArc G j i)
  subst hs
  obtain ⟨x, hx⟩ := arc_pos_iff.mp h
  have hi : i = 2 := by
    by_contra hi
    rw [hval x hi, hval _ hi] at hx
    exact lt_irrefl _ hx
  subst hi
  refine ⟨rfl, rfl, fun hj => ?_⟩
  subst hj
  unfold gateNet at hx
  by_cases hen : G.Enabled 2 (supp x)
  · rw [if_pos hen, if_pos ((h2 x).mpr hen)] at hx
    exact lt_irrefl _ hx
  · rw [if_neg hen, if_neg (fun h' => hen ((h2 x).mp h'))] at hx
    exact lt_irrefl _ hx

theorem supp_raise_two (x : State (Fin 3)) (k : Fin 3) (hk : k ≠ 2) :
    k ∈ supp (raise 2 x) ↔ k ∈ supp x := by
  simp [mem_supp, raise, Function.update_of_ne hk]

/-- The complete signed-arc relation of the disjunctive gate. -/
theorem arc_orNet_iff {j i : Fin 3} {s : ℤˣ} : Arc orNet j i s ↔ i = 2 ∧ s = 1 ∧ j ≠ 2 := by
  constructor
  · refine arc_gateNet_output (fun i s hi h => absurd h hi) fun x => ?_
    show (2 = 2 → _) ↔ (2 = 2 → _)
    rw [supp_raise_two x 0 (by decide), supp_raise_two x 1 (by decide)]
  · rintro ⟨rfl, rfl, hj⟩
    fin_cases j
    · exact orNet_arcs.1
    · exact orNet_arcs.2.1
    · exact absurd rfl hj

/-- The complete signed-arc relation of the conjunctive gate. -/
theorem arc_andNet_iff {j i : Fin 3} {s : ℤˣ} : Arc andNet j i s ↔ i = 2 ∧ s = 1 ∧ j ≠ 2 := by
  constructor
  · refine arc_gateNet_output (fun i s hi h => absurd h hi) fun x => ?_
    show (2 = 2 → _) ↔ (2 = 2 → _)
    rw [supp_raise_two x 0 (by decide), supp_raise_two x 1 (by decide)]
  · rintro ⟨rfl, rfl, hj⟩
    fin_cases j
    · exact andNet_arcs.1
    · exact andNet_arcs.2.1
    · exact absurd rfl hj

/-- The two gates have the same signed interaction graph. -/
theorem arc_orNet_iff_andNet (j i : Fin 3) (s : ℤˣ) : Arc orNet j i s ↔ Arc andNet j i s := by
  rw [arc_orNet_iff, arc_andNet_iff]

open Classical in
/-- Same signed graph, different closure: no predicate of the signed graph separates the two
gates, and intersection closure of the reachable family does. -/
theorem or_and_same_signs_different_closure :
    (∀ j i s, Arc orNet j i s ↔ Arc andNet j i s) ∧
    ¬FloorFamily.InterClosed (Finset.univ.powerset.filter orGate3.Feasible) ∧
    FloorFamily.InterClosed (Finset.univ.powerset.filter andGate3.Feasible) :=
  ⟨arc_orNet_iff_andNet, orGate3_not_interClosed, andGate3_interClosed⟩

/-- The non-monotone guard: station `1` fires exactly at evidence level one. -/
def guardNet : Network (Fin 2) := fun x => ![x 0, if x 0 = 1 then 1 else 0]

/-- The guard carries both signs on one pair. -/
theorem guardNet_arcs : Arc guardNet 0 1 1 ∧ Arc guardNet 0 1 (-1) :=
  ⟨arc_pos_iff.mpr ⟨fun _ => 0, by simp [guardNet, raise]⟩,
    arc_neg_iff.mpr ⟨fun _ => 1, by simp [guardNet, raise]⟩⟩

/-- The meet over a one-member roster with a ceiling: station `0` is membership, station
`1` the report, station `2` the meet; an empty roster reads the ceiling. -/
def meetNet (top : ℕ) : Network (Fin 3) :=
  fun x => ![x 0, x 1, if x 0 = 0 then top else min (x 1) top]

/-- Membership is antitone into the meet, with a negative witness and no positive arc; the
report is positive into the meet, with a positive witness and no negative arc. -/
theorem meetNet_arcs {top : ℕ} (htop : 0 < top) :
    Arc (meetNet top) 0 2 (-1) ∧ ¬Arc (meetNet top) 0 2 1 ∧
      Arc (meetNet top) 1 2 1 ∧ ¬Arc (meetNet top) 1 2 (-1) := by
  refine ⟨arc_neg_iff.mpr ⟨fun _ => 0, ?_⟩, not_posArc_of_raise_ge fun x => ?_,
    arc_pos_iff.mpr ⟨![1, 0, 0], ?_⟩, not_negArc_of_raise_le fun x => ?_⟩
  · simp [meetNet, raise]; omega
  · have e2 : ∀ y : State (Fin 3), meetNet top y 2 = if y 0 = 0 then top else min (y 1) top :=
      fun _ => rfl
    rw [e2, e2]
    have r0 : raise 0 x 0 = x 0 + 1 := by simp [raise]
    have r1 : raise 0 x 1 = x 1 := by simp [raise]
    rw [r0, r1, if_neg (by omega)]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  · simp [meetNet, raise]; omega
  · simp only [meetNet, raise, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
    split_ifs <;> omega

end Placements

/-! ## The latching fork

Two inflationary latches, each set by the absence of the other. From the empty state,
firing either first parks the pair in a different fixed point. The cross arcs are negative
and their circuit is positive. The local family is inflationary and not determinate, so the
fork is the failure of local confluence, and it forces the positive circuit.
-/

section Fork

/-- `f_A = A ∨ ¬B`, `f_B = B ∨ ¬A`, extended inflationarily above one. -/
def forkNet : Network (Fin 2) :=
  fun x => ![max (x 0) (if x 1 = 0 then 1 else 0), max (x 1) (if x 0 = 0 then 1 else 0)]

theorem forkNet_fixed : forkNet ![1, 0] = ![1, 0] ∧ forkNet ![0, 1] = ![0, 1] ∧
    ![(1 : ℕ), 0] ≠ ![0, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · funext k; fin_cases k <;> simp [forkNet]
  · funext k; fin_cases k <;> simp [forkNet]
  · intro h; have := congrFun h 0; simp at this

/-- Both self-arcs are positive and both cross arcs are negative. -/
theorem forkNet_arcs :
    Arc forkNet 0 0 1 ∧ Arc forkNet 1 1 1 ∧ Arc forkNet 0 1 (-1) ∧ Arc forkNet 1 0 (-1) := by
  refine ⟨arc_pos_iff.mpr ⟨![0, 1], ?_⟩, arc_pos_iff.mpr ⟨![1, 0], ?_⟩,
    arc_neg_iff.mpr ⟨![0, 0], ?_⟩, arc_neg_iff.mpr ⟨![0, 0], ?_⟩⟩ <;> simp [forkNet, raise]

/-- The fork forces a positive circuit on the two latches. -/
theorem forkNet_positive_circuit :
    ∃ c : Circuit forkNet, c.Positive ∧ ∀ k, ![(1 : ℕ), 0] (c.vert k) ≠ ![0, 1] (c.vert k) :=
  exists_positive_circuit forkNet_fixed.1 forkNet_fixed.2.1 forkNet_fixed.2.2

/-- Each latch writes its own coordinate: the local family of the fork. -/
abbrev forkLocal : Fin 2 → State (Fin 2) → State (Fin 2) := localOf (L := fun _ => ℕ) forkNet

theorem forkNet_inflationary (x : State (Fin 2)) : x ≤ forkNet x := by
  intro k; fin_cases k <;> simp [forkNet]

theorem forkLocal_inflationary (i : Fin 2) (x : State (Fin 2)) : x ≤ forkLocal i x :=
  localOf_inflationary forkNet_inflationary i x

/-- A determinate seed has at most one reachable common fixed point. -/
theorem Determinate.eq_of_reachable {ι α : Type*} [Fintype ι] [Nonempty ι] {U : ι → α → α}
    {a : α} (hdet : Determinate U a) {z z' : α} (hz : CommonFixed U z) (hrz : Reachable U a z)
    (hz' : CommonFixed U z') (hrz' : Reachable U a z') : z = z' := by
  obtain ⟨p, hall⟩ := hdet
  obtain ⟨σ₀, hσ₀⟩ := exists_fair (ι := ι)
  have key : ∀ y, CommonFixed U y → Reachable U a y → y = p := by
    intro y hy ⟨w, hw⟩
    obtain ⟨T, hT⟩ := hall _ (fair_prepend hσ₀ w)
    have hrun : ∀ d, run U y σ₀ d = y := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih => rw [run_succ, ih, hy]
    have := hT (w.length + T) (by omega)
    rw [run_prepend_add, hw, hrun] at this
    exact this
  rw [key z hz hrz, key z' hz' hrz']

theorem forkLocal_reach :
    stepWord forkLocal [0] (fun _ => 0) = ![1, 0] ∧ stepWord forkLocal [1] (fun _ => 0) = ![0, 1] := by
  constructor <;> (funext k; fin_cases k <;> simp [forkLocal, localOf, forkNet])

/-- The fork is a determinacy failure: two common fixed points are reachable from the empty
state. -/
theorem forkNet_not_determinate : ¬Determinate forkLocal (fun _ => 0) := by
  intro h
  have h1 : CommonFixed forkLocal ![1, 0] := commonFixed_localOf_iff.mpr forkNet_fixed.1
  have h2 : CommonFixed forkLocal ![0, 1] := commonFixed_localOf_iff.mpr forkNet_fixed.2.1
  exact forkNet_fixed.2.2
    (Determinate.eq_of_reachable h h1 ⟨[0], forkLocal_reach.1⟩ h2 ⟨[1], forkLocal_reach.2⟩)

/-- The fork is a failure of local confluence: the two strict steps from the empty state
land on distinct common fixed points, and a common fixed point reduces only to itself. -/
theorem forkNet_not_localConfluent :
    ¬LocalConfluentOn forkLocal (Reachable forkLocal fun _ => 0) := by
  intro h
  have h1 : CommonFixed forkLocal ![1, 0] := commonFixed_localOf_iff.mpr forkNet_fixed.1
  have h2 : CommonFixed forkLocal ![0, 1] := commonFixed_localOf_iff.mpr forkNet_fixed.2.1
  have e1 : forkLocal 0 (fun _ => 0) = ![1, 0] := forkLocal_reach.1
  have e2 : forkLocal 1 (fun _ => 0) = ![0, 1] := forkLocal_reach.2
  have s1 : Step forkLocal (fun _ => 0) ![1, 0] :=
    ⟨0, by rw [e1]; intro h; have := congrFun h 0; simp at this, e1⟩
  have s2 : Step forkLocal (fun _ => 0) ![0, 1] :=
    ⟨1, by rw [e2]; intro h; have := congrFun h 1; simp at this, e2⟩
  obtain ⟨q, hq1, hq2⟩ := h _ (Reachable.refl _ _) _ _ s1 s2
  exact forkNet_fixed.2.2 ((h1.reduces_eq hq1).symm.trans (h2.reduces_eq hq2))

end Fork

/-! ## The wedge shape

A parked state is a state with no window step. A path out of it through the union of the
window and reset relations begins with a reset. No sign enters.
-/

section Wedge

variable {α : Type*}

/-- A common fixed point is exactly a state with no strict step. -/
theorem commonFixed_iff_no_step {ι : Type*} {U : ι → α → α} {x : α} :
    CommonFixed U x ↔ ¬∃ y, Step U x y := by
  constructor
  · rintro h ⟨y, i, hne, _⟩
    exact hne (h i)
  · intro h i
    by_contra hne
    exact h ⟨U i x, i, hne, rfl⟩

/-- Every departure from a parked state through window or reset steps factors as one reset
step followed by the rest of the path. -/
theorem escape_starts_with_reset {W R : α → α → Prop} {w z : α} (hw : ¬∃ y, W w y)
    (hpath : Relation.ReflTransGen (fun x y => W x y ∨ R x y) w z) (hne : w ≠ z) :
    ∃ y, R w y ∧ Relation.ReflTransGen (fun x y => W x y ∨ R x y) y z := by
  rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨y, hy, htail⟩
  · exact absurd rfl hne
  · rcases hy with hy | hy
    · exact absurd ⟨y, hy⟩ hw
    · exact ⟨y, hy, htail⟩

end Wedge





/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.SignedFeedback.le_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.le_raise

/-- info: 'MinervaOrder.SignedFeedback.arc_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.arc_pos_iff

/-- info: 'MinervaOrder.SignedFeedback.arc_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.arc_neg_iff

/-- info: 'MinervaOrder.SignedFeedback.not_negArc_of_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.not_negArc_of_monotone

/-- info: 'MinervaOrder.SignedFeedback.not_negArc_of_raise_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.not_negArc_of_raise_le

/-- info: 'MinervaOrder.SignedFeedback.not_posArc_of_raise_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.not_posArc_of_raise_ge

/-- info: 'MinervaOrder.SignedFeedback.not_posArc_of_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.not_posArc_of_antitone

/-- info: 'MinervaOrder.SignedFeedback.inBox_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.inBox_self

/-- info: 'MinervaOrder.SignedFeedback.raise_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.raise_lower

/-- info: 'MinervaOrder.SignedFeedback.dist_raise_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.dist_raise_lt

/-- info: 'MinervaOrder.SignedFeedback.dist_lower_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.dist_lower_lt

/-- info: 'MinervaOrder.SignedFeedback.inBox_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.inBox_raise

/-- info: 'MinervaOrder.SignedFeedback.inBox_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.inBox_lower

/-- info: 'MinervaOrder.SignedFeedback.exists_unit_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.exists_unit_witness

/-- info: 'MinervaOrder.SignedFeedback.exists_in_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.exists_in_arc

/-- info: 'MinervaOrder.SignedFeedback.iterate_finRotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.iterate_finRotate

/-- info: 'MinervaOrder.SignedFeedback.exists_positive_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.exists_positive_circuit

/-- info: 'MinervaOrder.SignedFeedback.mem_supp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.mem_supp

/-- info: 'MinervaOrder.SignedFeedback.supp_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.supp_mono

/-- info: 'MinervaOrder.SignedFeedback.gateNet_no_negArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.gateNet_no_negArc

/-- info: 'MinervaOrder.SignedFeedback.orGate3_feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.orGate3_feasible_iff

/-- info: 'MinervaOrder.SignedFeedback.andGate3_feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.andGate3_feasible_iff

/-- info: 'MinervaOrder.SignedFeedback.orGate3_not_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.orGate3_not_interClosed

/-- info: 'MinervaOrder.SignedFeedback.andGate3_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.andGate3_interClosed

/-- info: 'MinervaOrder.SignedFeedback.supp_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.supp_zero

/-- info: 'MinervaOrder.SignedFeedback.orNet_arcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.orNet_arcs

/-- info: 'MinervaOrder.SignedFeedback.andNet_arcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.andNet_arcs

/-- info: 'MinervaOrder.SignedFeedback.arc_gateNet_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.arc_gateNet_output

/-- info: 'MinervaOrder.SignedFeedback.supp_raise_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.supp_raise_two

/-- info: 'MinervaOrder.SignedFeedback.arc_orNet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.arc_orNet_iff

/-- info: 'MinervaOrder.SignedFeedback.arc_andNet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.arc_andNet_iff

/-- info: 'MinervaOrder.SignedFeedback.arc_orNet_iff_andNet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.arc_orNet_iff_andNet

/--
info: 'MinervaOrder.SignedFeedback.or_and_same_signs_different_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.or_and_same_signs_different_closure

/-- info: 'MinervaOrder.SignedFeedback.guardNet_arcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.guardNet_arcs

/-- info: 'MinervaOrder.SignedFeedback.meetNet_arcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.meetNet_arcs

/-- info: 'MinervaOrder.SignedFeedback.forkNet_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.forkNet_fixed

/-- info: 'MinervaOrder.SignedFeedback.forkNet_arcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.forkNet_arcs

/-- info: 'MinervaOrder.SignedFeedback.forkNet_positive_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.forkNet_positive_circuit

/-- info: 'MinervaOrder.SignedFeedback.forkNet_inflationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.forkNet_inflationary

/-- info: 'MinervaOrder.SignedFeedback.forkLocal_inflationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.forkLocal_inflationary

/-- info: 'MinervaOrder.SignedFeedback.Determinate.eq_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.Determinate.eq_of_reachable

/-- info: 'MinervaOrder.SignedFeedback.forkLocal_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.forkLocal_reach

/-- info: 'MinervaOrder.SignedFeedback.forkNet_not_determinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.forkNet_not_determinate

/-- info: 'MinervaOrder.SignedFeedback.forkNet_not_localConfluent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.forkNet_not_localConfluent

/-- info: 'MinervaOrder.SignedFeedback.commonFixed_iff_no_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.commonFixed_iff_no_step

/-- info: 'MinervaOrder.SignedFeedback.escape_starts_with_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedFeedback.escape_starts_with_reset

end MinervaOrder.SignedFeedback

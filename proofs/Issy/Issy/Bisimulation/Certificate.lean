import MinervaOrder.Spine
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The negative certificate: rank and the shared graph (S833 intake)

The question. The spine proves that `Apart`, one challenge with every reply, is exactly
non-bisimilarity, and that on finite carriers every apart pair has a finite rank. The
 report asked for the sharp bound on that rank, for the certificate object a
bounded checker should accept, and for the budget a refusal may cite. This module is the
statement lane's answer.

The model. The rank of an apart pair is the depth of its spoiler tree. Two states agree
to depth `r` when every step of either is matched by a step of the other into a pair
agreeing to depth `r - 1`; agreement to depth `0` is universal. On the disjoint union of
the two carriers these agreements are equivalences, one refining the next, and a cross
pair is apart at rank `r` exactly when it fails to agree to depth `r`. A strictly finer
equivalence has more classes, and a finite carrier of size `N` has at most `N` classes,
so the chain is stable by round `N - 1`.

What the module owns:

* the sum system and the finite-round agreements (`LTS.sum`, `Approx`), each an
  equivalence (`approx_refl`, `approx_symm`, `approx_trans`), antitone in the depth
  (`approx_antitone`), and the complement of ranked apartness on cross pairs
  (`apartAt_iff_not_approx`);
* the refinement bound: the chain of agreements on a finite carrier is stable by round
  `card - 1` (`exists_approx_stable`), so every apart pair of finite systems is apart at
  rank `|S| + |S'| - 1` (`apart_rank_le_card_add`) and has a least rank in that range
  (`apart_least_rank_le_card_add`);
* the shared negative certificate: a spoiler graph is a list of records in leaf-first
  order, each a pair, one challenge, the indices of the records answering every reply,
  and a claimed depth. Validity is local: a positive depth, every cited record earlier
  and shallower, a real challenge, and every reply cited (`SpoilerGraph.Valid`). A valid
  graph proves its root apart at the claimed depth (`SpoilerGraph.Valid.apartAt`) and so
  non-bisimilar (`SpoilerGraph.Valid.not_bisimilar`), with no finiteness assumption;
* bounded existence: on finite carriers with per-label branching at most `b`, every
  apart pair has a valid graph with at most `|S| · |S'|` records, at most `b` reply
  indices per record, distinct pair keys, and root depth equal to the least rank, hence
  at most `|S| + |S'| - 1` (`SpoilerGraph.exists_valid`).

The binary cycle-tail family attains the rank bound at every pair of positive sizes
(`Attain.attains_card`). The sharper unary classification and exponential tree-size
family remain Rust audits. No minimality of the record count is claimed; the product bound is the envelope a checker may promise,
not the least certificate. The checker itself is the shipped Rust and its generated-code
proof; this module states what the checker's acceptance means.
-/

open MinervaOrder.Spine

namespace Issy.Bisimulation

universe u v w

variable {S : Type u} {S' : Type w} {A : Type v}

/-! ## The sum system and the finite-round agreements -/

/-- The disjoint union of two systems over one alphabet: each side steps on its own. -/
def LTS.sum (T : LTS S A) (U : LTS S' A) : LTS (S ⊕ S') A where
  step
    | .inl p, a, .inl p' => T.step p a p'
    | .inr q, a, .inr q' => U.step q a q'
    | .inl _, _, .inr _ => False
    | .inr _, _, .inl _ => False

variable {T : LTS S A} {U : LTS S' A}

theorem LTS.sum_step_inl_inl {p p' : S} {a : A} :
    (LTS.sum T U).step (.inl p) a (.inl p') ↔ T.step p a p' := Iff.rfl

theorem LTS.sum_step_inr_inr {q q' : S'} {a : A} :
    (LTS.sum T U).step (.inr q) a (.inr q') ↔ U.step q a q' := Iff.rfl

theorem LTS.sum_step_inl {p : S} {a : A} {y : S ⊕ S'} :
    (LTS.sum T U).step (.inl p) a y ↔ ∃ p', y = .inl p' ∧ T.step p a p' := by
  cases y with
  | inl p' => exact ⟨fun h => ⟨p', rfl, h⟩, fun ⟨_, h, hs⟩ => by cases h; exact hs⟩
  | inr q' => exact ⟨fun h => h.elim, fun ⟨_, h, _⟩ => by cases h⟩

theorem LTS.sum_step_inr {q : S'} {a : A} {y : S ⊕ S'} :
    (LTS.sum T U).step (.inr q) a y ↔ ∃ q', y = .inr q' ∧ U.step q a q' := by
  cases y with
  | inl p' => exact ⟨fun h => h.elim, fun ⟨_, h, _⟩ => by cases h⟩
  | inr q' => exact ⟨fun h => ⟨q', rfl, h⟩, fun ⟨_, h, hs⟩ => by cases h; exact hs⟩

section Approx

variable {X : Type*}

/-- Agreement to depth `r` on one system: every step of either state is matched by a step
of the other into a pair agreeing to depth `r - 1`. Depth `0` is the universal relation. -/
def Approx (V : LTS X A) : ℕ → X → X → Prop
  | 0, _, _ => True
  | r + 1, x, y =>
      (∀ a x', V.step x a x' → ∃ y', V.step y a y' ∧ Approx V r x' y') ∧
        (∀ a y', V.step y a y' → ∃ x', V.step x a x' ∧ Approx V r x' y')

variable {V : LTS X A}

theorem approx_zero (x y : X) : Approx V 0 x y := trivial

theorem approx_succ_iff {r : ℕ} {x y : X} :
    Approx V (r + 1) x y ↔
      (∀ a x', V.step x a x' → ∃ y', V.step y a y' ∧ Approx V r x' y') ∧
        (∀ a y', V.step y a y' → ∃ x', V.step x a x' ∧ Approx V r x' y') := Iff.rfl

theorem approx_refl : ∀ (r : ℕ) (x : X), Approx V r x x
  | 0, _ => trivial
  | r + 1, _ =>
    ⟨fun _ x' h => ⟨x', h, approx_refl r x'⟩, fun _ y' h => ⟨y', h, approx_refl r y'⟩⟩

theorem approx_symm : ∀ (r : ℕ) {x y : X}, Approx V r x y → Approx V r y x
  | 0, _, _, _ => trivial
  | r + 1, _, _, ⟨h₁, h₂⟩ =>
    ⟨fun a y' hy =>
        let ⟨x', hx, hr⟩ := h₂ a y' hy
        ⟨x', hx, approx_symm r hr⟩,
      fun a x' hx =>
        let ⟨y', hy, hr⟩ := h₁ a x' hx
        ⟨y', hy, approx_symm r hr⟩⟩

theorem approx_trans : ∀ (r : ℕ) {x y z : X}, Approx V r x y → Approx V r y z → Approx V r x z
  | 0, _, _, _, _, _ => trivial
  | r + 1, _, _, _, ⟨h₁, h₂⟩, ⟨g₁, g₂⟩ =>
    ⟨fun a x' hx =>
        let ⟨y', hy, hxy⟩ := h₁ a x' hx
        let ⟨z', hz, hyz⟩ := g₁ a y' hy
        ⟨z', hz, approx_trans r hxy hyz⟩,
      fun a z' hz =>
        let ⟨y', hy, hyz⟩ := g₂ a z' hz
        let ⟨x', hx, hxy⟩ := h₂ a y' hy
        ⟨x', hx, approx_trans r hxy hyz⟩⟩

theorem approx_antitone : ∀ (r : ℕ) {x y : X}, Approx V (r + 1) x y → Approx V r x y
  | 0, _, _, _ => trivial
  | r + 1, _, _, ⟨h₁, h₂⟩ =>
    ⟨fun a x' hx =>
        let ⟨y', hy, h⟩ := h₁ a x' hx
        ⟨y', hy, approx_antitone r h⟩,
      fun a y' hy =>
        let ⟨x', hx, h⟩ := h₂ a y' hy
        ⟨x', hx, approx_antitone r h⟩⟩

theorem approx_of_le {r m : ℕ} (hrm : r ≤ m) {x y : X} (h : Approx V m x y) : Approx V r x y := by
  induction m with
  | zero =>
    obtain rfl : r = 0 := by omega
    exact trivial
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hrm with rfl | hlt
    · exact h
    · exact ih (by omega) (approx_antitone m h)

/-- Agreement to depth `r` as an equivalence on the carrier. -/
def approxSetoid (V : LTS X A) (r : ℕ) : Setoid X :=
  ⟨Approx V r, ⟨approx_refl r, fun h => approx_symm r h, fun h h' => approx_trans r h h'⟩⟩

/-- A pair that agrees to depth `r` and not to depth `r + 1` splits a class: the next
equivalence has strictly more classes. -/
theorem card_quotient_approx_lt [Fintype X] (r : ℕ) {x y : X} (hxy : Approx V r x y)
    (hne : ¬Approx V (r + 1) x y) :
    Nat.card (Quotient (approxSetoid V r)) < Nat.card (Quotient (approxSetoid V (r + 1))) := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let f : Quotient (approxSetoid V (r + 1)) → Quotient (approxSetoid V r) :=
    Quotient.map' id fun _ _ h => approx_antitone r h
  refine Fintype.card_lt_of_surjective_not_injective f ?_ ?_
  · intro c
    induction c using Quotient.inductionOn' with
    | h a => exact ⟨Quotient.mk'' a, rfl⟩
  · intro hinj
    have hxy' : (Quotient.mk'' x : Quotient (approxSetoid V (r + 1))) = Quotient.mk'' y := by
      apply hinj
      show Quotient.map' id _ (Quotient.mk'' x) = Quotient.map' id _ (Quotient.mk'' y)
      simp only [Quotient.map'_mk'']
      exact Quotient.sound' hxy
    exact hne (Quotient.exact' hxy')

/-- The chain of agreements on a finite carrier is stable by round `card - 1`: some round
at most `card - 1` agrees with its successor. -/
theorem exists_approx_stable [Fintype X] (V : LTS X A) :
    ∃ r, r ≤ Fintype.card X - 1 ∧ ∀ x y, Approx V r x y ↔ Approx V (r + 1) x y := by
  classical
  by_contra hnone
  have hsplit : ∀ r, r ≤ Fintype.card X - 1 → ∃ x y, Approx V r x y ∧ ¬Approx V (r + 1) x y := by
    intro r hr
    by_contra hno
    apply hnone
    refine ⟨r, hr, fun x y => ⟨fun h => ?_, fun h => approx_antitone r h⟩⟩
    by_contra hq
    exact hno ⟨x, y, h, hq⟩
  obtain ⟨x₀, _, _, _⟩ := hsplit 0 (Nat.zero_le _)
  have hgrow : ∀ k, k ≤ Fintype.card X → k + 1 ≤ Nat.card (Quotient (approxSetoid V k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      haveI : Nonempty (Quotient (approxSetoid V 0)) := ⟨Quotient.mk'' x₀⟩
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    | succ k ih =>
      intro hk
      obtain ⟨x, y, hxy, hne⟩ := hsplit k (by omega)
      have := card_quotient_approx_lt k hxy hne
      have := ih (by omega)
      omega
  have hle : Nat.card (Quotient (approxSetoid V (Fintype.card X))) ≤ Fintype.card X := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_quotient_le _
  have := hgrow (Fintype.card X) le_rfl
  omega

end Approx

/-! ## The refinement bound -/

theorem ApartAt.zero {p : S} {q : S'} (h : ApartAt T U 0 p q) : False := by cases h

/-- A cross pair is apart at rank `r` exactly when the two states fail to agree to depth
`r` on the sum system. -/
theorem apartAt_iff_not_approx : ∀ (r : ℕ) (p : S) (q : S'),
    ApartAt T U r p q ↔ ¬Approx (LTS.sum T U) r (.inl p) (.inr q)
  | 0, _, _ => ⟨fun h => (ApartAt.zero h).elim, fun h => (h trivial).elim⟩
  | r + 1, p, q => by
    rw [apartAt_succ_iff, approx_succ_iff, not_and_or]
    apply or_congr
    · constructor
      · rintro ⟨a, p', hs, hq⟩ hall
        obtain ⟨y', hy', hr⟩ := hall a (.inl p') (LTS.sum_step_inl_inl.mpr hs)
        obtain ⟨q', rfl, hq'⟩ := LTS.sum_step_inr.mp hy'
        exact (apartAt_iff_not_approx r p' q').mp (hq q' hq') hr
      · intro hnot
        by_contra hno
        apply hnot
        intro a x' hx
        obtain ⟨p', rfl, hs⟩ := LTS.sum_step_inl.mp hx
        by_contra hnone
        apply hno
        refine ⟨a, p', hs, fun q' hq' => ?_⟩
        rw [apartAt_iff_not_approx r]
        intro happ
        exact hnone ⟨.inr q', LTS.sum_step_inr_inr.mpr hq', happ⟩
    · constructor
      · rintro ⟨a, q', hs, hp⟩ hall
        obtain ⟨x', hx', hr⟩ := hall a (.inr q') (LTS.sum_step_inr_inr.mpr hs)
        obtain ⟨p', rfl, hp'⟩ := LTS.sum_step_inl.mp hx'
        exact (apartAt_iff_not_approx r p' q').mp (hp p' hp') hr
      · intro hnot
        by_contra hno
        apply hnot
        intro a y' hy
        obtain ⟨q', rfl, hs⟩ := LTS.sum_step_inr.mp hy
        by_contra hnone
        apply hno
        refine ⟨a, q', hs, fun p' hp' => ?_⟩
        rw [apartAt_iff_not_approx r]
        intro happ
        exact hnone ⟨.inl p', LTS.sum_step_inl_inl.mpr hp', happ⟩

/-- The refinement bound: every apart pair of finite systems is apart at rank
`|S| + |S'| - 1`. The agreements on the disjoint union form a chain of equivalences that a
strict step refines by at least one class, so the chain is stable within the class
count, and the cross pairs' ranks stabilize with it. -/
theorem apart_rank_le_card_add [Fintype S] [Fintype S'] {p : S} {q : S'} (h : Apart T U p q) :
    ApartAt T U (Fintype.card S + Fintype.card S' - 1) p q := by
  classical
  obtain ⟨r, hr, hstab⟩ := exists_approx_stable (LTS.sum T U)
  rw [Fintype.card_sum] at hr
  have hst : ∀ p q, ApartAt T U r p q ↔ ApartAt T U (r + 1) p q := fun p q => by
    rw [apartAt_iff_not_approx, apartAt_iff_not_approx, hstab]
  obtain ⟨m, hm⟩ := h.exists_rank
  rcases le_or_gt m r with hmr | hrm
  · exact (hm.mono hmr).mono hr
  · exact ((apartAt_stable hst m hrm.le p q).mp hm).mono hr

/-- The least rank of an apart pair of finite systems lies between `1` and
`|S| + |S'| - 1`. -/
theorem apart_least_rank_le_card_add [Fintype S] [Fintype S'] {p : S} {q : S'}
    (h : Apart T U p q) :
    ∃ r, 1 ≤ r ∧ r ≤ Fintype.card S + Fintype.card S' - 1 ∧ ApartAt T U r p q ∧
      ∀ j, j < r → ¬ApartAt T U j p q := by
  classical
  refine ⟨Nat.find h.exists_rank, ?_, Nat.find_min' _ (apart_rank_le_card_add h),
    Nat.find_spec h.exists_rank, fun j hj => Nat.find_min h.exists_rank hj⟩
  rcases Nat.eq_zero_or_pos (Nat.find h.exists_rank) with hz | hpos
  · have := Nat.find_spec h.exists_rank
    rw [hz] at this
    exact (ApartAt.zero this).elim
  · exact hpos

/-! ## Sharpness: a cycle against a tail -/

/-- A system with exactly one step per state: a successor function and a label function.
The deterministic subclass in which one word distinguishes. -/
def LTS.ofFun {X : Type*} (next : X → X) (lab : X → A) : LTS X A :=
  ⟨fun x a y => a = lab x ∧ y = next x⟩

/-- The label stream of a state: the labels read along its unique run. -/
def stream {X : Type*} (next : X → X) (lab : X → A) (x : X) (i : ℕ) : A := lab (next^[i] x)

theorem stream_zero {X : Type*} (next : X → X) (lab : X → A) (x : X) :
    stream next lab x 0 = lab x := rfl

theorem stream_succ {X : Type*} (next : X → X) (lab : X → A) (x : X) (i : ℕ) :
    stream next lab x (i + 1) = stream next lab (next x) i := by
  simp [stream, Function.iterate_succ_apply]

/-- In one-step-per-state systems, rank is the position of the first disagreement of the
label streams, plus one: a pair is apart at rank `r` exactly when the streams differ
within the first `r` positions. -/
theorem apartAt_ofFun_iff {X Y : Type*} (next : X → X) (lab : X → A) (next' : Y → Y)
    (lab' : Y → A) : ∀ (r : ℕ) (x : X) (y : Y),
      ApartAt (LTS.ofFun next lab) (LTS.ofFun next' lab') r x y ↔
        ∃ i, i < r ∧ stream next lab x i ≠ stream next' lab' y i
  | 0, _, _ => ⟨fun h => (ApartAt.zero h).elim, fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)⟩
  | r + 1, x, y => by
    rw [apartAt_succ_iff]
    constructor
    · rintro (⟨a, x', ⟨rfl, rfl⟩, hq⟩ | ⟨a, y', ⟨rfl, rfl⟩, hp⟩)
      · by_cases hl : lab x = lab' y
        · have h := hq (next' y) ⟨hl, rfl⟩
          obtain ⟨i, hi, hne⟩ := (apartAt_ofFun_iff next lab next' lab' r _ _).mp h
          refine ⟨i + 1, by omega, ?_⟩
          rwa [stream_succ, stream_succ]
        · exact ⟨0, by omega, hl⟩
      · by_cases hl : lab x = lab' y
        · have h := hp (next x) ⟨hl.symm, rfl⟩
          obtain ⟨i, hi, hne⟩ := (apartAt_ofFun_iff next lab next' lab' r _ _).mp h
          refine ⟨i + 1, by omega, ?_⟩
          rwa [stream_succ, stream_succ]
        · exact ⟨0, by omega, hl⟩
    · rintro ⟨i, hi, hne⟩
      cases i with
      | zero =>
        exact Or.inl ⟨lab x, next x, ⟨rfl, rfl⟩, fun _ ⟨h, _⟩ => absurd h hne⟩
      | succ j =>
        rw [stream_succ, stream_succ] at hne
        have h := (apartAt_ofFun_iff next lab next' lab' r _ _).mpr ⟨j, by omega, hne⟩
        refine Or.inl ⟨lab x, next x, ⟨rfl, rfl⟩, fun y' ⟨_, hy'⟩ => ?_⟩
        rw [hy']
        exact h

namespace Attain

variable (n m : ℕ)

/-- The marked position: where the cycle reads its one `true`. -/
def mark : ℕ := (n + m - 2) % n

/-- The cycle steps to the next state modulo `n`. -/
def cycleNext (hn : 0 < n) (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- The cycle reads `true` at the marked state only. -/
def cycleLab (i : Fin n) : Bool := decide (i.val = mark n m)

/-- The tail steps forward and loops at its last state. -/
def tailNext (j : Fin m) : Fin m := if h : j.val + 1 < m then ⟨j.val + 1, h⟩ else j

/-- The tail copies the cycle's labels before the loop and reads `false` on the loop. -/
def tailLab (j : Fin m) : Bool := decide (j.val + 1 < m ∧ j.val % n = mark n m)

/-- The cycle: `n` states, one step each. -/
def cycle (hn : 0 < n) : LTS (Fin n) Bool := LTS.ofFun (cycleNext n hn) (cycleLab n m)

/-- The tail: `m` states, one step each, the last a loop. -/
def tail : LTS (Fin m) Bool := LTS.ofFun (tailNext m) (tailLab n m)

theorem cycleNext_iterate (hn : 0 < n) (i : ℕ) :
    ((cycleNext n hn)^[i] ⟨0, hn⟩).val = i % n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    show ((((cycleNext n hn)^[i] ⟨0, hn⟩).val + 1) % n) = (i + 1) % n
    rw [ih, Nat.mod_add_mod]

theorem tailNext_val (j : Fin m) :
    (tailNext m j).val = if j.val + 1 < m then j.val + 1 else j.val := by
  unfold tailNext
  split <;> simp [*]

theorem tailNext_iterate (hm : 0 < m) (i : ℕ) :
    ((tailNext m)^[i] ⟨0, hm⟩).val = min i (m - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', tailNext_val, ih]
    split <;> omega

theorem stream_cycle (hn : 0 < n) (i : ℕ) :
    stream (cycleNext n hn) (cycleLab n m) ⟨0, hn⟩ i = decide (i % n = mark n m) := by
  unfold stream cycleLab
  rw [cycleNext_iterate]

theorem stream_tail (hm : 0 < m) (i : ℕ) :
    stream (tailNext m) (tailLab n m) ⟨0, hm⟩ i = decide (i + 1 < m ∧ i % n = mark n m) := by
  unfold stream tailLab
  rw [tailNext_iterate]
  by_cases h : i + 1 < m
  · have : min i (m - 1) = i := by omega
    rw [this]
  · have : min i (m - 1) = m - 1 := by omega
    rw [this]
    have h1 : ¬(m - 1 + 1 < m) := by omega
    simp [h, h1]

/-- The streams agree before position `n + m - 2`. -/
theorem streams_agree (hn : 0 < n) (hm : 0 < m) {i : ℕ} (hi : i < n + m - 2) :
    stream (cycleNext n hn) (cycleLab n m) ⟨0, hn⟩ i =
      stream (tailNext m) (tailLab n m) ⟨0, hm⟩ i := by
  rw [stream_cycle, stream_tail]
  by_cases h : i + 1 < m
  · simp [h]
  · have hnot : i % n ≠ mark n m := by
      intro heq
      have hzero := Nat.sub_mod_eq_zero_of_mod_eq heq.symm
      have hlt : n + m - 2 - i < n := by omega
      have hpos : 0 < n + m - 2 - i := by omega
      rw [Nat.mod_eq_of_lt hlt] at hzero
      omega
    simp [h, hnot]

/-- The streams disagree at position `n + m - 2`: the cycle reads its mark, the tail loops. -/
theorem streams_split (hn : 0 < n) (hm : 0 < m) :
    stream (cycleNext n hn) (cycleLab n m) ⟨0, hn⟩ (n + m - 2) ≠
      stream (tailNext m) (tailLab n m) ⟨0, hm⟩ (n + m - 2) := by
  rw [stream_cycle, stream_tail]
  have h1 : ¬(n + m - 2 + 1 < m) := by omega
  simp [mark, h1]

/-- The refinement bound is attained at every pair of positive sizes, inside the
deterministic subclass: the roots of the cycle and the tail are apart at rank
`n + m - 1` and at no smaller rank. -/
theorem attains (hn : 0 < n) (hm : 0 < m) :
    ApartAt (cycle n m hn) (tail n m) (n + m - 1) ⟨0, hn⟩ ⟨0, hm⟩ ∧
      ¬ApartAt (cycle n m hn) (tail n m) (n + m - 2) ⟨0, hn⟩ ⟨0, hm⟩ := by
  constructor
  · rw [cycle, tail, apartAt_ofFun_iff]
    exact ⟨n + m - 2, by omega, streams_split n m hn hm⟩
  · rw [cycle, tail, apartAt_ofFun_iff]
    rintro ⟨i, hi, hne⟩
    exact hne (streams_agree n m hn hm hi)

/-- The attained rank is the bound the carriers give. -/
theorem attains_card (hn : 0 < n) (hm : 0 < m) :
    ApartAt (cycle n m hn) (tail n m) (Fintype.card (Fin n) + Fintype.card (Fin m) - 1)
      ⟨0, hn⟩ ⟨0, hm⟩ := by
  rw [Fintype.card_fin, Fintype.card_fin]
  exact (attains n m hn hm).1

end Attain

/-! ## The spoiler graph: the shared negative certificate -/

/-- The spoiler's move at a pair: a real step on one side under one label. -/
inductive Challenge (S : Type u) (S' : Type w) (A : Type v)
  | left (a : A) (p' : S)
  | right (a : A) (q' : S')

/-- One record of a spoiler graph: a pair, the chosen challenge, the indices of the records
answering every reply, and the depth the record claims. -/
structure Record (S : Type u) (S' : Type w) (A : Type v) where
  left : S
  right : S'
  challenge : Challenge S S' A
  replies : List ℕ
  depth : ℕ

/-- A spoiler graph: records in leaf-first order and the index of the root. -/
structure SpoilerGraph (S : Type u) (S' : Type w) (A : Type v) where
  records : List (Record S S' A)
  root : ℕ

namespace SpoilerGraph

variable (T U)

/-- Every reply index of `r`, placed at position `i`, names an earlier record of smaller
depth. -/
def Earlier (records : List (Record S S' A)) (i : ℕ) (r : Record S S' A) : Prop :=
  ∀ j ∈ r.replies, ∃ hj : j < records.length, j < i ∧ records[j].depth < r.depth

/-- Some reply index of `r` names a record carrying the pair `(p', q')`. -/
def Cites (records : List (Record S S' A)) (r : Record S S' A) (p' : S) (q' : S') : Prop :=
  ∃ j ∈ r.replies, ∃ hj : j < records.length, records[j].left = p' ∧ records[j].right = q'

/-- The challenge of `r` is a real step and every reply to it is cited. -/
def Covers (records : List (Record S S' A)) (r : Record S S' A) : Prop :=
  (∀ a p', r.challenge = .left a p' →
      T.step r.left a p' ∧ ∀ q', U.step r.right a q' → Cites records r p' q') ∧
    (∀ a q', r.challenge = .right a q' →
      U.step r.right a q' ∧ ∀ p', T.step r.left a p' → Cites records r p' q')

/-- A record at position `i` is valid: a positive depth, every cited record earlier and
shallower, a real challenge, and every reply cited. Nothing here reads a claim; every
clause is recomputed from the two systems and the earlier records. -/
def ValidAt (records : List (Record S S' A)) (i : ℕ) (r : Record S S' A) : Prop :=
  0 < r.depth ∧ Earlier records i r ∧ Covers T U records r

/-- Every record is valid at its position and the root is in range. -/
def Valid (G : SpoilerGraph S S' A) : Prop :=
  (∀ i (hi : i < G.records.length), ValidAt T U G.records i G.records[i]) ∧
    G.root < G.records.length

variable {T U}

/-- Soundness, record by record: a valid record proves its pair apart at its depth. The
induction is on the position; every cited record is earlier. -/
theorem apartAt_of_validAt (records : List (Record S S' A))
    (hv : ∀ i (hi : i < records.length), ValidAt T U records i records[i]) :
    ∀ i (hi : i < records.length),
      ApartAt T U records[i].depth records[i].left records[i].right := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨hpos, hearlier, hcov⟩ := hv i hi
    obtain ⟨d, hd⟩ : ∃ d, records[i].depth = d + 1 := ⟨records[i].depth - 1, by omega⟩
    rw [hd]
    cases hc : records[i].challenge with
    | left a p' =>
      obtain ⟨hs, hall⟩ := hcov.1 a p' hc
      refine ApartAt.left hs fun q' hq' => ?_
      obtain ⟨j, hj, hjlen, hl, hr⟩ := hall q' hq'
      obtain ⟨_, hji, hdepth⟩ := hearlier j hj
      have := ih j hji hjlen
      rw [hl, hr] at this
      exact this.mono (by omega)
    | right a q' =>
      obtain ⟨hs, hall⟩ := hcov.2 a q' hc
      refine ApartAt.right hs fun p' hp' => ?_
      obtain ⟨j, hj, hjlen, hl, hr⟩ := hall p' hp'
      obtain ⟨_, hji, hdepth⟩ := hearlier j hj
      have := ih j hji hjlen
      rw [hl, hr] at this
      exact this.mono (by omega)

/-- A valid graph proves its root apart at the root's claimed depth. -/
theorem Valid.apartAt {G : SpoilerGraph S S' A} (h : G.Valid T U) :
    ApartAt T U (G.records[G.root]'h.2).depth (G.records[G.root]'h.2).left
      (G.records[G.root]'h.2).right :=
  apartAt_of_validAt G.records h.1 G.root h.2

/-- A valid graph proves its root non-bisimilar. No finiteness enters: the graph is a
finite object and every cited record is earlier. -/
theorem Valid.not_bisimilar {G : SpoilerGraph S S' A} (h : G.Valid T U) :
    ¬Bisimilar T U (G.records[G.root]'h.2).left (G.records[G.root]'h.2).right :=
  h.apartAt.apart.not_bisimilar

end SpoilerGraph

/-! ## Bounded existence -/

/-- Per-label branching at most `b`: every successor set has at most `b` elements. -/
def LTS.DegreeLE {X : Type*} (V : LTS X A) (b : ℕ) : Prop := ∀ x a, Nat.card {y // V.step x a y} ≤ b

namespace SpoilerGraph.Build

open Classical

variable (T : LTS S A) (U : LTS S' A) [Fintype S] [Fintype S']

/-- The nodes of the construction: the apart pairs. -/
abbrev Node := {pq : S × S' // Apart T U pq.1 pq.2}

/-- The least rank of a node. -/
noncomputable def rank (u : Node T U) : ℕ := Nat.find u.2.exists_rank

theorem apartAt_rank (u : Node T U) : ApartAt T U (rank T U u) u.1.1 u.1.2 :=
  Nat.find_spec u.2.exists_rank

theorem rank_le (u : Node T U) {m : ℕ} (h : ApartAt T U m u.1.1 u.1.2) : rank T U u ≤ m :=
  Nat.find_min' _ h

theorem rank_pos (u : Node T U) : 0 < rank T U u := by
  rcases Nat.eq_zero_or_pos (rank T U u) with h | h
  · have := apartAt_rank T U u
    rw [h] at this
    exact (ApartAt.zero this).elim
  · exact h

theorem rank_le_card (u : Node T U) : rank T U u ≤ Fintype.card S + Fintype.card S' - 1 :=
  rank_le T U u (apart_rank_le_card_add u.2)

/-- A challenge wins at a node when it is a real step and every reply is an apart pair of
smaller least rank. -/
def Wins (u : Node T U) : Challenge S S' A → Prop
  | .left a p' => T.step u.1.1 a p' ∧
      ∀ q', U.step u.1.2 a q' → ∃ h : Apart T U p' q', rank T U ⟨(p', q'), h⟩ < rank T U u
  | .right a q' => U.step u.1.2 a q' ∧
      ∀ p', T.step u.1.1 a p' → ∃ h : Apart T U p' q', rank T U ⟨(p', q'), h⟩ < rank T U u

theorem exists_wins (u : Node T U) : ∃ c, Wins T U u c := by
  obtain ⟨d, hd⟩ : ∃ d, rank T U u = d + 1 := ⟨rank T U u - 1, by have := rank_pos T U u; omega⟩
  have h := apartAt_rank T U u
  rw [hd] at h
  rcases apartAt_succ_iff.mp h with ⟨a, p', hs, hq⟩ | ⟨a, q', hs, hp⟩
  · refine ⟨.left a p', hs, fun q' hq' => ⟨(hq q' hq').apart, ?_⟩⟩
    rw [hd]
    exact Nat.lt_succ_of_le (rank_le T U _ (hq q' hq'))
  · refine ⟨.right a q', hs, fun p' hp' => ⟨(hp p' hp').apart, ?_⟩⟩
    rw [hd]
    exact Nat.lt_succ_of_le (rank_le T U _ (hp p' hp'))

/-- One winning challenge per node, chosen once. -/
noncomputable def strategy (u : Node T U) : Challenge S S' A := Classical.choose (exists_wins T U u)

theorem strategy_wins (u : Node T U) : Wins T U u (strategy T U u) :=
  Classical.choose_spec (exists_wins T U u)

/-- `w` answers the strategy's challenge at `u`: it carries the challenged target and a
successor of the other side under the challenged label. -/
def IsReply (u w : Node T U) : Prop :=
  match strategy T U u with
  | .left a p' => w.1.1 = p' ∧ U.step u.1.2 a w.1.2
  | .right a q' => w.1.2 = q' ∧ T.step u.1.1 a w.1.1

theorem isReply_left {u w : Node T U} {a : A} {p' : S} (hc : strategy T U u = .left a p') :
    IsReply T U u w ↔ w.1.1 = p' ∧ U.step u.1.2 a w.1.2 := by
  unfold IsReply
  rw [hc]

theorem isReply_right {u w : Node T U} {a : A} {q' : S'} (hc : strategy T U u = .right a q') :
    IsReply T U u w ↔ w.1.2 = q' ∧ T.step u.1.1 a w.1.1 := by
  unfold IsReply
  rw [hc]

theorem rank_lt_of_isReply {u w : Node T U} (h : IsReply T U u w) : rank T U w < rank T U u := by
  have hw := strategy_wins T U u
  cases hc : strategy T U u with
  | left a p' =>
    rw [hc] at hw
    obtain ⟨hl, hs⟩ := (isReply_left T U hc).mp h
    obtain ⟨_, hlt⟩ := hw.2 w.1.2 hs
    have : w = ⟨(p', w.1.2), by rw [← hl]; exact w.2⟩ := Subtype.ext (Prod.ext hl rfl)
    rw [this]
    exact hlt
  | right a q' =>
    rw [hc] at hw
    obtain ⟨hr, hs⟩ := (isReply_right T U hc).mp h
    obtain ⟨_, hlt⟩ := hw.2 w.1.1 hs
    have : w = ⟨(w.1.1, q'), by rw [← hr]; exact w.2⟩ := Subtype.ext (Prod.ext rfl hr)
    rw [this]
    exact hlt

/-- The reply nodes of `u`: the nodes answering its strategy. -/
noncomputable def replyNodes (u : Node T U) : List (Node T U) :=
  (Finset.univ.filter (IsReply T U u)).toList

theorem mem_replyNodes {u w : Node T U} : w ∈ replyNodes T U u ↔ IsReply T U u w := by
  simp [replyNodes]

theorem length_replyNodes_le {b : ℕ} (hT : LTS.DegreeLE T b) (hU : LTS.DegreeLE U b) (u : Node T U) :
    (replyNodes T U u).length ≤ b := by
  rw [replyNodes, Finset.length_toList]
  have hw := strategy_wins T U u
  cases hc : strategy T U u with
  | left a p' =>
    refine le_trans (Finset.card_le_card_of_injOn (fun w : Node T U => w.1.2)
      (t := Finset.univ.filter fun q' => U.step u.1.2 a q') ?_ ?_) ?_
    · intro w hw'
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw' ⊢
      exact ((isReply_left T U hc).mp hw').2
    · intro w hw' w' hw'' heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw' hw''
      have h1 := ((isReply_left T U hc).mp hw').1
      have h2 := ((isReply_left T U hc).mp hw'').1
      exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
    · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hU u.1.2 a
  | right a q' =>
    refine le_trans (Finset.card_le_card_of_injOn (fun w : Node T U => w.1.1)
      (t := Finset.univ.filter fun p' => T.step u.1.1 a p') ?_ ?_) ?_
    · intro w hw'
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw' ⊢
      exact ((isReply_right T U hc).mp hw').2
    · intro w hw' w' hw'' heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw' hw''
      have h1 := ((isReply_right T U hc).mp hw').1
      have h2 := ((isReply_right T U hc).mp hw'').1
      exact Subtype.ext (Prod.ext heq (h1.trans h2.symm))
    · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hT u.1.1 a

/-- The nodes in order of least rank: the leaf-first order of the graph. -/
noncomputable def nodes : List (Node T U) :=
  (Finset.univ : Finset (Node T U)).toList.mergeSort fun u v => decide (rank T U u ≤ rank T U v)

theorem nodes_perm : (nodes T U).Perm (Finset.univ : Finset (Node T U)).toList :=
  List.mergeSort_perm _ _

theorem mem_nodes (u : Node T U) : u ∈ nodes T U :=
  (nodes_perm T U).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ u))

theorem nodes_nodup : (nodes T U).Nodup :=
  (nodes_perm T U).symm.nodup (Finset.nodup_toList _)

theorem length_nodes : (nodes T U).length = Fintype.card (Node T U) := by
  rw [(nodes_perm T U).length_eq, Finset.length_toList, Finset.card_univ]

theorem nodes_sorted : (nodes T U).Pairwise fun u v => rank T U u ≤ rank T U v := by
  have h := List.pairwise_mergeSort (le := fun u v : Node T U => decide (rank T U u ≤ rank T U v))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _)
    (Finset.univ : Finset (Node T U)).toList
  exact h.imp fun hab => by simpa using hab

theorem getElem_nodes_idxOf (u : Node T U) :
    (nodes T U)[(nodes T U).idxOf u]'(List.idxOf_lt_length_of_mem (mem_nodes T U u)) = u :=
  List.getElem_idxOf _

theorem idxOf_getElem_nodes {i : ℕ} (hi : i < (nodes T U).length) :
    (nodes T U).idxOf (nodes T U)[i] = i := by
  have hlt := List.idxOf_lt_length_of_mem (mem_nodes T U (nodes T U)[i])
  have heq := getElem_nodes_idxOf T U (nodes T U)[i]
  exact ((nodes_nodup T U).getElem_inj_iff).mp heq

/-- A node of smaller rank comes earlier in the sorted list. -/
theorem idxOf_lt_of_rank_lt {u w : Node T U} (h : rank T U w < rank T U u) :
    (nodes T U).idxOf w < (nodes T U).idxOf u := by
  have hu := List.idxOf_lt_length_of_mem (mem_nodes T U u)
  have hw := List.idxOf_lt_length_of_mem (mem_nodes T U w)
  by_contra hle
  have hlt : (nodes T U).idxOf u < (nodes T U).idxOf w := by
    rcases Nat.lt_or_ge ((nodes T U).idxOf u) ((nodes T U).idxOf w) with hlt | hge
    · exact hlt
    · exfalso
      have heq : (nodes T U).idxOf u = (nodes T U).idxOf w := by omega
      have : u = w := by
        rw [← getElem_nodes_idxOf T U u, ← getElem_nodes_idxOf T U w]
        simp only [heq]
      rw [this] at h
      exact lt_irrefl _ h
  have := (List.pairwise_iff_getElem.mp (nodes_sorted T U)) _ _ hu hw hlt
  rw [getElem_nodes_idxOf, getElem_nodes_idxOf] at this
  omega

/-- The record of a node: its pair, its strategy, the indices of its reply nodes, and its
least rank as the depth. -/
noncomputable def record (u : Node T U) : Record S S' A :=
  ⟨u.1.1, u.1.2, strategy T U u, (replyNodes T U u).map fun w => (nodes T U).idxOf w, rank T U u⟩

/-- The graph of an apart pair: every node's record in rank order, rooted at the pair. -/
noncomputable def graph {p : S} {q : S'} (h : Apart T U p q) : SpoilerGraph S S' A :=
  ⟨(nodes T U).map (record T U), (nodes T U).idxOf ⟨(p, q), h⟩⟩

theorem records_graph {p : S} {q : S'} (h : Apart T U p q) :
    (graph T U h).records = (nodes T U).map (record T U) := rfl

theorem getElem_records {p : S} {q : S'} (h : Apart T U p q) {i : ℕ}
    (hi : i < (graph T U h).records.length) :
    (graph T U h).records[i] = record T U ((nodes T U)[i]'(by simpa [records_graph] using hi)) := by
  simp [records_graph]

theorem getElem_records_idxOf {p : S} {q : S'} (h : Apart T U p q) (w : Node T U) :
    (graph T U h).records[(nodes T U).idxOf w]'(by
      rw [records_graph, List.length_map]
      exact List.idxOf_lt_length_of_mem (mem_nodes T U w)) = record T U w := by
  rw [getElem_records, getElem_nodes_idxOf]

theorem validAt_graph {p : S} {q : S'} (h : Apart T U p q) (i : ℕ)
    (hi : i < (graph T U h).records.length) :
    SpoilerGraph.ValidAt T U (graph T U h).records i (graph T U h).records[i] := by
  have hi' : i < (nodes T U).length := by simpa [records_graph] using hi
  rw [getElem_records]
  set u := (nodes T U)[i] with hu
  have hidx : (nodes T U).idxOf u = i := idxOf_getElem_nodes T U hi'
  refine ⟨rank_pos T U u, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hj
    have hreply := (mem_replyNodes T U).mp hw
    have hlt := rank_lt_of_isReply T U hreply
    refine ⟨?_, ?_, ?_⟩
    · rw [records_graph, List.length_map]
      exact List.idxOf_lt_length_of_mem (mem_nodes T U w)
    · rw [← hidx]
      exact idxOf_lt_of_rank_lt T U hlt
    · rw [getElem_records_idxOf]
      exact hlt
  · intro a p' hc
    have hw := strategy_wins T U u
    change strategy T U u = .left a p' at hc
    rw [hc] at hw
    refine ⟨hw.1, fun q' hq' => ?_⟩
    obtain ⟨hap, _⟩ := hw.2 q' hq'
    let w : Node T U := ⟨(p', q'), hap⟩
    refine ⟨(nodes T U).idxOf w, List.mem_map.mpr ⟨w, ?_, rfl⟩, ?_, ?_⟩
    · exact (mem_replyNodes T U).mpr ((isReply_left T U hc).mpr ⟨rfl, hq'⟩)
    · rw [records_graph, List.length_map]
      exact List.idxOf_lt_length_of_mem (mem_nodes T U w)
    · rw [getElem_records_idxOf]
      exact ⟨rfl, rfl⟩
  · intro a q' hc
    have hw := strategy_wins T U u
    change strategy T U u = .right a q' at hc
    rw [hc] at hw
    refine ⟨hw.1, fun p' hp' => ?_⟩
    obtain ⟨hap, _⟩ := hw.2 p' hp'
    let w : Node T U := ⟨(p', q'), hap⟩
    refine ⟨(nodes T U).idxOf w, List.mem_map.mpr ⟨w, ?_, rfl⟩, ?_, ?_⟩
    · exact (mem_replyNodes T U).mpr ((isReply_right T U hc).mpr ⟨rfl, hp'⟩)
    · rw [records_graph, List.length_map]
      exact List.idxOf_lt_length_of_mem (mem_nodes T U w)
    · rw [getElem_records_idxOf]
      exact ⟨rfl, rfl⟩

theorem valid_graph {p : S} {q : S'} (h : Apart T U p q) : (graph T U h).Valid T U :=
  ⟨validAt_graph T U h, by
    show (nodes T U).idxOf ⟨(p, q), h⟩ < ((nodes T U).map (record T U)).length
    rw [List.length_map]
    exact List.idxOf_lt_length_of_mem (mem_nodes T U _)⟩

theorem root_record {p : S} {q : S'} (h : Apart T U p q) :
    (graph T U h).records[(graph T U h).root]'(valid_graph T U h).2 = record T U ⟨(p, q), h⟩ :=
  getElem_records_idxOf T U h _

end SpoilerGraph.Build

namespace SpoilerGraph

open Build in
/-- Bounded existence. On finite carriers with per-label branching at most `b`, every apart
pair has a valid spoiler graph rooted at the pair with at most `|S| · |S'|` records, at
most `b` reply indices per record, root depth equal to the least rank and hence at most
`|S| + |S'| - 1`, and distinct pair keys. This is the envelope a checker may promise:
some certificate of every apart pair fits it, whatever order an explorer searched in. -/
theorem exists_valid [Fintype S] [Fintype S'] {b : ℕ} (hT : LTS.DegreeLE T b) (hU : LTS.DegreeLE U b)
    {p : S} {q : S'} (h : Apart T U p q) :
    ∃ G : SpoilerGraph S S' A, ∃ hv : G.Valid T U,
      (G.records[G.root]'hv.2).left = p ∧ (G.records[G.root]'hv.2).right = q ∧
      G.records.length ≤ Fintype.card S * Fintype.card S' ∧
      (∀ r ∈ G.records, r.replies.length ≤ b) ∧
      (G.records[G.root]'hv.2).depth ≤ Fintype.card S + Fintype.card S' - 1 ∧
      (∀ m, ApartAt T U m p q → (G.records[G.root]'hv.2).depth ≤ m) ∧
      (G.records.map fun r => (r.left, r.right)).Nodup := by
  classical
  refine ⟨graph T U h, valid_graph T U h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [root_record]
    rfl
  · rw [root_record]
    rfl
  · rw [records_graph, List.length_map, length_nodes, ← Fintype.card_prod]
    exact Fintype.card_subtype_le _
  · intro r hr
    rw [records_graph] at hr
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr
    show ((replyNodes T U u).map _).length ≤ b
    rw [List.length_map]
    exact length_replyNodes_le T U hT hU u
  · rw [root_record]
    exact rank_le_card T U _
  · intro m hm
    rw [root_record]
    exact rank_le T U _ hm
  · rw [records_graph, List.map_map]
    have : (record T U · |> fun r : Record S S' A => (r.left, r.right)) = fun u : Node T U => u.1 :=
      funext fun u => rfl
    exact (nodes_nodup T U).map Subtype.val_injective

theorem sum_replies_le_of_forall {b : ℕ} :
    ∀ l : List (Record S S' A), (∀ r ∈ l, r.replies.length ≤ b) →
      (l.map fun r => r.replies.length).sum ≤ b * l.length
  | [], _ => by simp
  | r :: rs, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hr := h r (List.mem_cons_self ..)
    have := sum_replies_le_of_forall rs fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    rw [Nat.mul_succ]
    omega

/-- The reply indices of a graph within the envelope total at most `b` per record. -/
theorem sum_replies_le {G : SpoilerGraph S S' A} {b : ℕ}
    (h : ∀ r ∈ G.records, r.replies.length ≤ b) :
    (G.records.map fun r => r.replies.length).sum ≤ b * G.records.length :=
  sum_replies_le_of_forall G.records h

end SpoilerGraph

/-! ## Axiom footprints -/

/-- info: 'Issy.Bisimulation.LTS.sum_step_inl_inl' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.LTS.sum_step_inl_inl
/-- info: 'Issy.Bisimulation.LTS.sum_step_inr_inr' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.LTS.sum_step_inr_inr
/-- info: 'Issy.Bisimulation.LTS.sum_step_inl' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.LTS.sum_step_inl
/-- info: 'Issy.Bisimulation.LTS.sum_step_inr' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.LTS.sum_step_inr
/-- info: 'Issy.Bisimulation.approx_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.approx_zero
/-- info: 'Issy.Bisimulation.approx_succ_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.approx_succ_iff
/-- info: 'Issy.Bisimulation.approx_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.approx_refl
/-- info: 'Issy.Bisimulation.approx_symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.approx_symm
/-- info: 'Issy.Bisimulation.approx_trans' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.approx_trans
/-- info: 'Issy.Bisimulation.approx_antitone' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.approx_antitone
/-- info: 'Issy.Bisimulation.approx_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.approx_of_le
/-- info: 'Issy.Bisimulation.card_quotient_approx_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.card_quotient_approx_lt
/-- info: 'Issy.Bisimulation.exists_approx_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.exists_approx_stable
/-- info: 'Issy.Bisimulation.ApartAt.zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.ApartAt.zero
/-- info: 'Issy.Bisimulation.apartAt_iff_not_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.apartAt_iff_not_approx
/-- info: 'Issy.Bisimulation.apart_rank_le_card_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.apart_rank_le_card_add
/-- info: 'Issy.Bisimulation.apart_least_rank_le_card_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.apart_least_rank_le_card_add
/-- info: 'Issy.Bisimulation.stream_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.stream_zero
/-- info: 'Issy.Bisimulation.stream_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.stream_succ
/-- info: 'Issy.Bisimulation.apartAt_ofFun_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.apartAt_ofFun_iff
/-- info: 'Issy.Bisimulation.Attain.cycleNext_iterate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Attain.cycleNext_iterate
/-- info: 'Issy.Bisimulation.Attain.tailNext_val' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Attain.tailNext_val
/-- info: 'Issy.Bisimulation.Attain.tailNext_iterate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Attain.tailNext_iterate
/-- info: 'Issy.Bisimulation.Attain.stream_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Attain.stream_cycle
/-- info: 'Issy.Bisimulation.Attain.stream_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Attain.stream_tail
/-- info: 'Issy.Bisimulation.Attain.streams_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Attain.streams_agree
/-- info: 'Issy.Bisimulation.Attain.streams_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Attain.streams_split
/-- info: 'Issy.Bisimulation.Attain.attains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Attain.attains
/-- info: 'Issy.Bisimulation.Attain.attains_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Attain.attains_card
/-- info: 'Issy.Bisimulation.SpoilerGraph.apartAt_of_validAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.apartAt_of_validAt
/-- info: 'Issy.Bisimulation.SpoilerGraph.Valid.apartAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Valid.apartAt
/-- info: 'Issy.Bisimulation.SpoilerGraph.Valid.not_bisimilar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Valid.not_bisimilar
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.apartAt_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.apartAt_rank
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.rank_le
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.rank_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.rank_pos
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.rank_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.rank_le_card
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.exists_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.exists_wins
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.strategy_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.strategy_wins
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.isReply_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.isReply_left
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.isReply_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.isReply_right
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.rank_lt_of_isReply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.rank_lt_of_isReply
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.mem_replyNodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.mem_replyNodes
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.length_replyNodes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.length_replyNodes_le
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.nodes_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.nodes_perm
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.mem_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.mem_nodes
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.nodes_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.nodes_nodup
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.length_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.length_nodes
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.nodes_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.nodes_sorted
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.getElem_nodes_idxOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.getElem_nodes_idxOf
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.idxOf_getElem_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.idxOf_getElem_nodes
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.idxOf_lt_of_rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.idxOf_lt_of_rank_lt
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.records_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.records_graph
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.getElem_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.getElem_records
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.getElem_records_idxOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.getElem_records_idxOf
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.validAt_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.validAt_graph
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.valid_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.valid_graph
/-- info: 'Issy.Bisimulation.SpoilerGraph.Build.root_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.Build.root_record
/-- info: 'Issy.Bisimulation.SpoilerGraph.exists_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.exists_valid
/-- info: 'Issy.Bisimulation.SpoilerGraph.sum_replies_le_of_forall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.sum_replies_le_of_forall
/-- info: 'Issy.Bisimulation.SpoilerGraph.sum_replies_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.SpoilerGraph.sum_replies_le

end Issy.Bisimulation

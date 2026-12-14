import Minerva.Process.Deadlock.Clock.Sound

/-!
# A clock and one thread per counter: completeness

An accepting computation yields a run of `table` to `goal`.

## What the module owns

* `st`, `full_round`: a vector of round ends; a thread takes a whole round when the new value is
  excluded by no partner.
* `box_reach`: between two vectors of round ends, if every vector in between has a legal round,
  the upper one is reached from the lower one.
* `stab`, `Quiet`: the stable vector at clock round `t` with values `u`; the values pass the
  check whose phase holds `t`.
* `strip_phase`, `strip_row`, `pair_safe`, `pair_row`, `unary_safe`, `unary_row`: a strip is met
  only inside its own phase and never on a row; values that pass avoid it.
* `stable_step`, `stable_run`, `row_raise`: one clock round at fixed values; values grow on a row.
* `complete_from`, `complete`: `Accepts n cs → CReach (table n cs) (goal n cs)`.

## Proof

The honest run. From a row the values grow to those of the next check; then every counter thread
takes a round, and the clock takes one, up to the next row. After the last check all values grow
to `n` and the run goes on to the horizon.
-/

namespace Minerva.Process.Deadlock.Clock

open Minerva.Process.Deadlock.Exclusion

variable {k : ℕ} (n : ℕ) (cs : List (Check k))

/-- Positions at the ends of the rounds `c`. -/
def st (c : Fin (k + 1) → ℕ) : Fin (k + 1) → ℕ := fun i => c i * k

theorem getElem_not_mem_take {α : Type*} {l : List α} (hn : l.Nodup) {m : ℕ}
    (hm : m < l.length) : l[m] ∉ l.take m := by
  intro h
  obtain ⟨i, hi, e⟩ := List.mem_take_iff_getElem.mp h
  have hi' : i < m := lt_of_lt_of_le hi (min_le_left _ _)
  have := (List.Nodup.getElem_inj_iff hn).mp e
  omega

theorem not_bad_of_core {i j : Fin (k + 1)} {p q : ℕ} (h : ¬Core n cs i.val j.val p q) :
    ¬(table n cs).bad i j p q :=
  fun hb => h hb.2.2.2.2

/-- A thread takes a whole round when its new value is excluded by no partner. -/
theorem full_round {c : Fin (k + 1) → ℕ} (hc : ∀ j, c j ≤ rounds k n cs.length j.val)
    {i : Fin (k + 1)} (hi : c i < rounds k n cs.length i.val)
    (hok : ∀ j, j ≠ i → ¬(table n cs).bad i j (c i + 1) (c j)) :
    Relation.ReflTransGen (CStep (table n cs)) (st c) (st (Function.update c i (c i + 1))) := by
  have step : ∀ m, m ≤ k → Relation.ReflTransGen (CStep (table n cs)) (st c)
      (Function.update (st c) i (c i * k + m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have e : Function.update (st c) i (c i * k + 0) = st c := Function.update_eq_self i (st c)
      rw [e]
    | succ m ih =>
      intro hm
      refine (ih (by omega)).tail ?_
      have hlen : m < (partners i).length := by rw [length_partners]; omega
      have hji : (partners i)[m] ≠ i := mem_partners.mp (List.getElem_mem hlen)
      have hj : ((table n cs).steps i)[c i * k + m]? = some (partners i)[m] := by
        rw [step_mid n cs i hi (by omega), List.getElem?_eq_getElem hlen]
      refine ⟨i, ⟨(partners i)[m], ?_, ?_⟩, ?_⟩
      · rw [Function.update_self]; exact hj
      · rw [Function.update_self, Function.update_of_ne hji,
          val_mid n cs hji hi (by omega : m ≤ k),
          if_neg (getElem_not_mem_take (partners_nodup i) hlen),
          show st c (partners i)[m] = c (partners i)[m] * k from rfl,
          val_round n cs (Ne.symm hji) (hc _)]
        exact hok _ hji
      · rw [Function.update_self, Function.update_idem]
        rfl
  have e : st (Function.update c i (c i + 1)) = Function.update (st c) i (c i * k + k) := by
    funext j
    unfold st
    by_cases hj : j = i
    · subst hj; simp [Nat.succ_mul]
    · simp [Function.update_of_ne hj]
  rw [e]
  exact step k le_rfl

/-- Between two vectors of round ends: if every vector in between has a legal round towards the
upper one, the upper one is reached. -/
theorem box_reach {c c' : Fin (k + 1) → ℕ} (hle : ∀ j, c j ≤ c' j)
    (hr : ∀ j, c' j ≤ rounds k n cs.length j.val)
    (h : ∀ d : Fin (k + 1) → ℕ, (∀ j, c j ≤ d j) → (∀ j, d j ≤ c' j) → d ≠ c' →
      ∃ i, d i < c' i ∧ ∀ j, j ≠ i → ¬(table n cs).bad i j (d i + 1) (d j)) :
    Relation.ReflTransGen (CStep (table n cs)) (st c) (st c') := by
  induction hN : (∑ j, (c' j - c j)) using Nat.strong_induction_on generalizing c with
  | _ N ih =>
    by_cases hcc : c = c'
    · subst hcc; exact Relation.ReflTransGen.refl
    · obtain ⟨i, hi, hok⟩ := h c (fun _ => le_rfl) hle hcc
      have h1 := full_round n cs (fun j => (hle j).trans (hr j)) (lt_of_lt_of_le hi (hr i)) hok
      have hle' : ∀ j, Function.update c i (c i + 1) j ≤ c' j := by
        intro j
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact hi
        · rw [Function.update_of_ne hj]; exact hle j
      have hlt : (∑ j, (c' j - Function.update c i (c i + 1) j)) < N := by
        rw [← hN]
        apply Finset.sum_lt_sum
        · intro j _
          by_cases hj : j = i
          · subst hj; rw [Function.update_self]; omega
          · rw [Function.update_of_ne hj]
        · exact ⟨i, Finset.mem_univ _, by rw [Function.update_self]; omega⟩
      refine h1.trans (ih _ hlt hle' ?_ rfl)
      intro d hd1 hd2 hne
      refine h d (fun j => ?_) hd2 hne
      by_cases hj : j = i
      · subst hj; have := hd1 j; rw [Function.update_self] at this; omega
      · have := hd1 j; rw [Function.update_of_ne hj] at this; exact this

/-- The stable vector: the clock at round `t`, thread `i` ahead by the lead of `u i`. -/
def stab (t : ℕ) (u : Fin (k + 1) → ℕ) : Fin (k + 1) → ℕ :=
  fun i => if i.val = 0 then t else t + lead k n i.val (u i)

/-- The values `u` pass the check whose phase holds clock round `t`. -/
def Quiet (u : Fin (k + 1) → ℕ) (t : ℕ) : Prop :=
  ∀ i (hi : i < cs.length), row k n i ≤ t → t < row k n (i + 1) →
    cs[i].Passes fun a => u a.succ

section Cells

variable {n cs}

theorem core_clock_left {j : ℕ} (hj : j ≠ 0) (p q : ℕ) :
    Core n cs 0 j p q ↔ BadClock n cs j p q := by simp [Core, hj]

theorem core_clock_right {i : ℕ} (hi : i ≠ 0) (p q : ℕ) :
    Core n cs i 0 p q ↔ BadClock n cs i q p := by simp [Core, hi]

theorem core_lt {i j : ℕ} (hi : i ≠ 0) (hij : i < j) (p q : ℕ) :
    Core n cs i j p q ↔ BadPair n cs i j p q := by
  have hj : j ≠ 0 := by omega
  simp [Core, hi, hj, hij]

theorem core_gt {i j : ℕ} (hj : j ≠ 0) (hji : j < i) (p q : ℕ) :
    Core n cs i j p q ↔ BadPair n cs j i q p := by
  have hi : i ≠ 0 := by omega
  have hij : ¬i < j := by omega
  simp [Core, hi, hj, hij, hji]

theorem mem_zipIdx_get {ci : Check k × ℕ} (h : ci ∈ cs.zipIdx) :
    ∃ hh : ci.2 < cs.length, cs[ci.2] = ci.1 :=
  List.getElem?_eq_some_iff.mp
    (List.mem_zipIdx_iff_getElem?.mp (show (ci.1, ci.2) ∈ cs.zipIdx from h))

/-- A strip met at a stable value lies in its own phase. -/
theorem strip_phase {h a b p q x y t w : ℕ} (hak : a ≤ k) (hp : p ≤ n) (hw : w ≤ n)
    (hS : Strip k n h a b p q x y) (hx : x = t + lead k n a w ∨ x = t + lead k n a w + 1) :
    row k n h ≤ t ∧ t < row k n (h + 1) := by
  obtain ⟨h1, h2, -, -⟩ := hS
  have := lead_le_span (k := k) (n := n) hak hp
  have := lead_le_span (k := k) (n := n) hak hw
  have := win_eq k n h
  have := row_succ k n h
  have := period_eq k n
  omega

/-- No strip is met while the first coordinate is within a row. -/
theorem strip_row {h a b p q x y i : ℕ} (hak : a ≤ k) (hp : p ≤ n)
    (hS : Strip k n h a b p q x y) (hx1 : row k n i ≤ x) (hx2 : x ≤ row k n i + span k n) :
    False := by
  obtain ⟨h1, h2, -, -⟩ := hS
  have := lead_le_span (k := k) (n := n) hak hp
  have := win_eq k n h
  have := period_eq k n
  rcases Nat.lt_or_ge h i with hlt | hge
  · have := row_lt (k := k) (n := n) hlt; omega
  · have := row_le (k := k) (n := n) hge; omega

theorem pair_row {a b x y i : ℕ} (hak : a ≤ k) (hx1 : row k n i ≤ x)
    (hx2 : x ≤ row k n i + span k n) : ¬BadPair n cs a b x y := by
  rintro ⟨ci, -, hr1, hr2, ⟨-, -, hS⟩ | ⟨-, -, hS⟩⟩
  · exact strip_row hak hr1 hS hx1 hx2
  · exact strip_row hak hr2 hS hx1 hx2

theorem unary_row {t x y i : ℕ} (hx : x = row k n i) : ¬Unary n cs t x y := by
  rintro ⟨ci, -, -, -, -, -, hw1, hw2, -⟩
  have := win_eq k n ci.2
  have := period_eq k n
  rcases Nat.lt_or_ge ci.2 i with hlt | hge
  · have := row_lt (k := k) (n := n) hlt; omega
  · have := row_le (k := k) (n := n) hge; omega

variable {u : Fin (k + 1) → ℕ} {t : ℕ}

/-- Stable values that pass avoid the strips. -/
theorem pair_safe (hq : Quiet n cs u t) {a b : Fin (k + 1)} (ha : a ≠ 0) (hab : a.val < b.val)
    (hua : u a ≤ n) {x y : ℕ}
    (hx : x = t + lead k n a.val (u a) ∨ x = t + lead k n a.val (u a) + 1)
    (hy : y = t + lead k n b.val (u b) ∨ y = t + lead k n b.val (u b) + 1) :
    ¬BadPair n cs a.val b.val x y := by
  rintro ⟨ci, hmem, hr1, hr2, hd⟩
  obtain ⟨hh, hget⟩ := mem_zipIdx_get hmem
  have hav := pos_of_ne ha
  have hak : a.val ≤ k := Nat.lt_succ_iff.mp a.isLt
  have hbk : b.val ≤ k := Nat.lt_succ_iff.mp b.isLt
  have hne : a.val ≠ b.val := by omega
  rcases hd with ⟨e1, e2, hS⟩ | ⟨e1, e2, hS⟩
  · obtain ⟨hp1, hp2⟩ := strip_phase hak hr1 hua hS hx
    have hpass := hq ci.2 hh hp1 hp2
    rw [hget] at hpass
    have ea : ci.1.c1.succ = a := Fin.ext (by rw [Fin.val_succ]; exact e1)
    have eb : ci.1.c2.succ = b := Fin.ext (by rw [Fin.val_succ]; exact e2)
    have hne' : ¬(u a = ci.1.r1 ∧ u b = ci.1.r2) := by
      intro hc; apply hpass
      show u ci.1.c1.succ = ci.1.r1 ∧ u ci.1.c2.succ = ci.1.r2
      rw [ea, eb]; exact hc
    have hsep := lead_sep (k := k) (n := n) hav hak (by omega) hbk hne hua hr1 hne'
    obtain ⟨-, -, h3, h4⟩ := hS
    omega
  · obtain ⟨hp1, hp2⟩ := strip_phase hak hr2 hua hS hx
    have hpass := hq ci.2 hh hp1 hp2
    rw [hget] at hpass
    have eb : ci.1.c1.succ = b := Fin.ext (by rw [Fin.val_succ]; exact e1)
    have ea : ci.1.c2.succ = a := Fin.ext (by rw [Fin.val_succ]; exact e2)
    have hne' : ¬(u a = ci.1.r2 ∧ u b = ci.1.r1) := by
      intro hc; apply hpass
      show u ci.1.c1.succ = ci.1.r1 ∧ u ci.1.c2.succ = ci.1.r2
      rw [ea, eb]; exact ⟨hc.2, hc.1⟩
    have hsep := lead_sep (k := k) (n := n) hav hak (by omega) hbk hne hua hr2 hne'
    obtain ⟨-, -, h3, h4⟩ := hS
    omega

/-- Stable values that pass avoid the cut bands. -/
theorem unary_safe (hq : Quiet n cs u t) {j : Fin (k + 1)} (hj : j ≠ 0) {x y : ℕ}
    (hx : t ≤ x ∧ x ≤ t + 1)
    (hy : y = x + lead k n j.val (u j) ∨ y = x + lead k n j.val (u j) + 1) :
    ¬Unary n cs j.val x y := by
  rintro ⟨ci, hmem, hc, hrr, hrn, hcj, hw1, hw2, hyy⟩
  obtain ⟨hh, hget⟩ := mem_zipIdx_get hmem
  have hjv := pos_of_ne hj
  have hval : u j = ci.1.r1 := by
    rcases Nat.lt_trichotomy (u j) ci.1.r1 with hlt | heq | hgt
    · have := lead_gap (k := k) (n := n) hjv hlt; omega
    · exact heq
    · have := lead_gap (k := k) (n := n) hjv hgt; omega
  have hwe := win_eq k n ci.2
  have hrs := row_succ k n ci.2
  have hpe := period_eq k n
  have hpass := hq ci.2 hh (by omega) (by omega)
  rw [hget] at hpass
  have ej : ci.1.c1.succ = j := Fin.ext (by rw [Fin.val_succ]; exact hcj)
  apply hpass
  show u ci.1.c1.succ = ci.1.r1 ∧ u ci.1.c2.succ = ci.1.r2
  rw [← hc, ej]
  exact ⟨hval, by rw [← hrr]; exact hval⟩

end Cells

/-- One clock round at fixed values. -/
theorem stable_step {u : Fin (k + 1) → ℕ} {t : ℕ} (hu : ∀ j, u j ≤ n)
    (ht : t + 1 ≤ horizon k n cs.length) (hq : Quiet n cs u t) :
    Relation.ReflTransGen (CStep (table n cs)) (st (stab n t u)) (st (stab n (t + 1) u)) := by
  have hc' : ∀ j, stab n (t + 1) u j = stab n t u j + 1 := by
    intro j; unfold stab; split_ifs <;> omega
  apply box_reach n cs
  · intro j; rw [hc']; omega
  · intro j
    have := lead_mono k n j.val (hu j)
    unfold stab rounds
    split_ifs <;> omega
  · intro d hd1 hd2 hne
    by_cases hex : ∃ j, j ≠ 0 ∧ d j < stab n (t + 1) u j
    · obtain ⟨j, hj0, hjlt⟩ := hex
      refine ⟨j, hjlt, fun j' hj' => not_bad_of_core n cs ?_⟩
      have hjv := pos_of_ne hj0
      have hdj : d j = t + lead k n j.val (u j) := by
        have h1 := hd1 j
        rw [hc'] at hjlt
        unfold stab at h1 hjlt
        rw [if_neg (by omega)] at h1 hjlt
        omega
      by_cases hj'0 : j' = 0
      · subst hj'0
        have hd0 : t ≤ d 0 ∧ d 0 ≤ t + 1 := by
          have h1 := hd1 0
          have h2 := hd2 0
          rw [hc'] at h2
          unfold stab at h1 h2
          rw [if_pos (by simp)] at h1 h2
          omega
        show ¬Core n cs j.val 0 (d j + 1) (d 0)
        rw [core_clock_right (by omega)]
        rintro (hb | hb)
        · exact hb (Or.inl ⟨u j, hu j, by omega⟩)
        · exact unary_safe hq hj0 hd0 (by omega) hb
      · have hj'v := pos_of_ne hj'0
        have hdj' : d j' = t + lead k n j'.val (u j') ∨ d j' = t + lead k n j'.val (u j') + 1 := by
          have h1 := hd1 j'
          have h2 := hd2 j'
          rw [hc'] at h2
          unfold stab at h1 h2
          rw [if_neg (by omega)] at h1 h2
          omega
        have hvne : j'.val ≠ j.val := fun h => hj' (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hvne with hgt | hlt
        · rw [core_gt (by omega) hgt]
          exact pair_safe hq hj'0 hgt (hu j') hdj' (Or.inr (by omega))
        · rw [core_lt (by omega) hlt]
          exact pair_safe hq hj0 hlt (hu j) (Or.inr (by omega)) hdj'
    · have hreps : ∀ j, j ≠ 0 → d j = stab n (t + 1) u j := fun j hj =>
        le_antisymm (hd2 j) (not_lt.mp fun hlt => hex ⟨j, hj, hlt⟩)
      have h0 : d 0 < stab n (t + 1) u 0 := by
        by_contra hc
        apply hne
        funext j
        by_cases hj : j = 0
        · subst hj; exact le_antisymm (hd2 0) (not_lt.mp hc)
        · exact hreps j hj
      refine ⟨0, h0, fun j' hj' => not_bad_of_core n cs ?_⟩
      have hj'v := pos_of_ne hj'
      have hd0 : d 0 = t := by
        have h1 := hd1 0
        rw [hc'] at h0
        unfold stab at h1 h0
        rw [if_pos (by simp)] at h1 h0
        omega
      have hdj' : d j' = t + 1 + lead k n j'.val (u j') := by
        rw [hreps j' hj']
        unfold stab
        rw [if_neg (by omega)]
      show ¬Core n cs 0 j'.val (d 0 + 1) (d j')
      rw [core_clock_left (by omega)]
      rintro (hb | hb)
      · exact hb (Or.inl ⟨u j', hu j', by omega⟩)
      · exact unary_safe hq hj' (by omega) (by omega) hb

/-- Clock rounds at fixed values. -/
theorem stable_run {u : Fin (k + 1) → ℕ} (hu : ∀ j, u j ≤ n) {t t' : ℕ} (htt : t ≤ t')
    (ht' : t' ≤ horizon k n cs.length) (hq : ∀ s, t ≤ s → s < t' → Quiet n cs u s) :
    Relation.ReflTransGen (CStep (table n cs)) (st (stab n t u)) (st (stab n t' u)) := by
  induction t', htt using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ s hs ih =>
    exact (ih (by omega) fun s' h1 h2 => hq s' h1 (by omega)).trans
      (stable_step n cs hu ht' (hq s hs (by omega)))

/-- Values grow on a row. -/
theorem row_raise {i : ℕ} (hi : i ≤ cs.length) {u u' : Fin (k + 1) → ℕ}
    (huu : ∀ j, u j ≤ u' j) (hu' : ∀ j, u' j ≤ n) :
    Relation.ReflTransGen (CStep (table n cs)) (st (stab n (row k n i) u))
      (st (stab n (row k n i) u')) := by
  have hrow := row_le (k := k) (n := n) hi
  have hhor := horizon_eq k n cs.length
  apply box_reach n cs
  · intro j
    have := lead_mono k n j.val (huu j)
    unfold stab
    split_ifs <;> omega
  · intro j
    have := lead_mono k n j.val (hu' j)
    unfold stab rounds
    split_ifs <;> omega
  · intro d hd1 hd2 hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hd0 : d 0 = row k n i := by
      have h1 := hd1 0
      have h2 := hd2 0
      unfold stab at h1 h2
      rw [if_pos (by simp)] at h1 h2
      omega
    have hj0 : j ≠ 0 := by
      rintro rfl
      apply hj
      rw [hd0]
      unfold stab
      rw [if_pos (by simp)]
    have hjv := pos_of_ne hj0
    have hjk : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    have hrange : ∀ j' : Fin (k + 1), j' ≠ 0 →
        row k n i ≤ d j' ∧ d j' ≤ row k n i + lead k n j'.val (u' j') := by
      intro j' hj'
      have hv := pos_of_ne hj'
      have h1 := hd1 j'
      have h2 := hd2 j'
      unfold stab at h1 h2
      rw [if_neg (by omega)] at h1 h2
      omega
    have hjlt : d j < stab n (row k n i) u' j := lt_of_le_of_ne (hd2 j) hj
    have hjlt' : d j < row k n i + lead k n j.val (u' j) := by
      unfold stab at hjlt
      rw [if_neg (by omega)] at hjlt
      exact hjlt
    have hsp : ∀ j' : Fin (k + 1), lead k n j'.val (u' j') ≤ span k n := fun j' =>
      lead_le_span (Nat.lt_succ_iff.mp j'.isLt) (hu' j')
    refine ⟨j, hjlt, fun j' hj' => not_bad_of_core n cs ?_⟩
    by_cases hj'0 : j' = 0
    · subst hj'0
      show ¬Core n cs j.val 0 (d j + 1) (d 0)
      rw [core_clock_right (by omega), hd0]
      have := (hrange j hj0).1
      have := lead_mono k n j.val (hu' j)
      rintro (hb | hb)
      · exact hb (Or.inr ⟨i, hi, rfl, by omega, by omega⟩)
      · exact unary_row rfl hb
    · have hj'v := pos_of_ne hj'0
      have hvne : j'.val ≠ j.val := fun h => hj' (Fin.ext h)
      have h1 := hrange j hj0
      have h2 := hrange j' hj'0
      have h3 := hsp j
      have h4 := hsp j'
      rcases Nat.lt_or_gt_of_ne hvne with hgt | hlt
      · rw [core_gt (by omega) hgt]
        exact pair_row (Nat.lt_succ_iff.mp j'.isLt) h2.1 (by omega)
      · rw [core_lt (by omega) hlt]
        exact pair_row (i := i) hjk (by omega) (by omega)

/-- From a row, an accepting computation of the remaining checks runs to the goal. -/
theorem complete_from {i : ℕ} (hi : i ≤ cs.length) {u : Fin (k + 1) → ℕ} (hu : ∀ j, u j ≤ n)
    (hacc : AcceptsFrom n (cs.drop i) fun a => u a.succ) :
    Relation.ReflTransGen (CStep (table n cs)) (st (stab n (row k n i) u)) (goal n cs) := by
  induction hm : cs.length - i generalizing i u with
  | zero =>
    have hir : i = cs.length := by omega
    subst hir
    have hhor := horizon_eq k n cs.length
    refine (row_raise n cs le_rfl (u' := fun _ => n) hu fun _ => le_rfl).trans ?_
    have h := stable_run n cs (u := fun _ => n) (fun _ => le_rfl)
      (t := row k n cs.length) (t' := horizon k n cs.length) (by omega) le_rfl ?_
    · exact h
    · intro s hs1 _ h hh _ h2
      have := row_le (k := k) (n := n) (i := h + 1) (j := cs.length) (by omega)
      omega
  | succ m ih =>
    have hi' : i < cs.length := by omega
    rw [List.drop_eq_getElem_cons hi'] at hacc
    obtain ⟨v', h1, h2, h3, h4⟩ := hacc
    let u' : Fin (k + 1) → ℕ := fun j => if h : j = 0 then u 0 else v' (j.pred h)
    have e : (fun a : Fin k => u' a.succ) = v' := by
      funext a
      simp [u', Fin.succ_ne_zero]
    have huu : ∀ j, u j ≤ u' j := by
      intro j
      by_cases hj : j = 0
      · subst hj; simp [u']
      · have := h1 (j.pred hj)
        simp only [Fin.succ_pred] at this
        simp [u', hj, this]
    have hu' : ∀ j, u' j ≤ n := by
      intro j
      by_cases hj : j = 0
      · subst hj; simp [u', hu 0]
      · simp [u', hj, h2 (j.pred hj)]
    have hrs := row_succ k n i
    have hpe := period_eq k n
    have hhor := horizon_eq k n cs.length
    have hrl := row_le (k := k) (n := n) (i := i + 1) (j := cs.length) (by omega)
    refine (row_raise n cs hi huu hu').trans ?_
    refine (stable_run n cs hu' (t := row k n i) (t' := row k n (i + 1)) (by omega) (by omega)
      ?_).trans (ih (Nat.succ_le_of_lt hi') hu' (by rw [e]; exact h4) (by omega))
    intro s hs1 hs2 h hh hr1 hr2
    have hhi : h = i := by
      rcases Nat.lt_trichotomy h i with hlt | heq | hgt
      · have := row_le (k := k) (n := n) (i := h + 1) (j := i) (by omega); omega
      · exact heq
      · have := row_le (k := k) (n := n) (i := i + 1) (j := h) (by omega); omega
    subst hhi
    rw [e]
    exact h3

variable {n cs}

/-- An accepting computation yields a run to the goal. -/
theorem complete (h : Accepts n cs) : CReach (table n cs) (goal n cs) := by
  have e0 : (fun _ => 0 : Fin (k + 1) → ℕ) = st (stab n 0 fun _ => 0) := by
    funext j
    unfold st stab
    simp [lead_zero]
  have hhor := horizon_eq k n cs.length
  have hr0 := row_zero k n
  have hrl := row_le (k := k) (n := n) (Nat.zero_le cs.length)
  unfold CReach
  rw [e0]
  have h1 := stable_run n cs (u := fun _ => 0) (fun _ => Nat.zero_le _) (t := 0) (t' := 2)
    (by omega) (by omega) (by
      intro s _ hs2 i _ hi1 _
      have := row_le (k := k) (n := n) (Nat.zero_le i)
      omega)
  have h2 := complete_from n cs (Nat.zero_le _) (u := fun _ => 0) (fun _ => Nat.zero_le _)
    (by rw [List.drop_zero]; exact h)
  rw [hr0] at h2
  exact h1.trans h2

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.getElem_not_mem_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.getElem_not_mem_take

/-- info: 'Minerva.Process.Deadlock.Clock.not_bad_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.not_bad_of_core

/-- info: 'Minerva.Process.Deadlock.Clock.full_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.full_round

/-- info: 'Minerva.Process.Deadlock.Clock.box_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.box_reach

/-- info: 'Minerva.Process.Deadlock.Clock.core_clock_left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.core_clock_left

/-- info: 'Minerva.Process.Deadlock.Clock.core_clock_right' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.core_clock_right

/-- info: 'Minerva.Process.Deadlock.Clock.core_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.core_lt

/-- info: 'Minerva.Process.Deadlock.Clock.core_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.core_gt

/-- info: 'Minerva.Process.Deadlock.Clock.mem_zipIdx_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.mem_zipIdx_get

/-- info: 'Minerva.Process.Deadlock.Clock.strip_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.strip_phase

/-- info: 'Minerva.Process.Deadlock.Clock.strip_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.strip_row

/-- info: 'Minerva.Process.Deadlock.Clock.pair_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.pair_row

/-- info: 'Minerva.Process.Deadlock.Clock.unary_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.unary_row

/-- info: 'Minerva.Process.Deadlock.Clock.pair_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.pair_safe

/-- info: 'Minerva.Process.Deadlock.Clock.unary_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.unary_safe

/-- info: 'Minerva.Process.Deadlock.Clock.stable_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.stable_step

/-- info: 'Minerva.Process.Deadlock.Clock.stable_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.stable_run

/-- info: 'Minerva.Process.Deadlock.Clock.row_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.row_raise

/-- info: 'Minerva.Process.Deadlock.Clock.complete_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.complete_from

/-- info: 'Minerva.Process.Deadlock.Clock.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.complete

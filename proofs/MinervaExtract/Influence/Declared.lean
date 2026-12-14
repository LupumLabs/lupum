/- Contract-relative proofs for the declared-set decisions of the extracted
   influence relation (S827 intake).

   `MinervaOrder.DeclaredSet` proves, over any finite station type and any
   finite labelled set of reflexive graphs, that some word over the set has a
   complete product exactly when the static union is strongly connected, and
   then within `2 n - 2` letters; and that a uniform horizon over every
   infinite word exists exactly when every member is strongly connected, and
   then within `n - 1` rounds. This module states what the generated code
   computes: the generated `post` denotes the one-round reach set of a
   station set; the generated `union_all` denotes the static union of a
   declared set with every self-loop; the generated `is_strongly_connected`
   decides strong connectivity of the denoted graph. The bridge composes them
   with the semantic layer: the shipped decision on the union is exactly
   primitivity of the declared set, and the shipped decision on every member
   is exactly the uniform-horizon condition. The claims are relative to
   translation adequacy only: no collection model and no external function
   enters this slice. -/
import Influence.Proofs
import MinervaOrder.DeclaredSet

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva
open MinervaOrder.TemporalExchange

namespace Influence.Declared

/-- Composition, first `R` then `T`. -/
local infixr:80 " ∘r " => Relation.Comp

/-! ## Bits -/

theorem land_ne_zero_iff (a b : ℕ) : a &&& b ≠ 0 ↔ ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  constructor
  · intro h
    by_contra hall
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land, Nat.zero_testBit]
    have := not_exists.mp hall i
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · rintro ⟨i, ha, hb⟩ h
    have := congrArg (fun x => x.testBit i) h
    simp [ha, hb] at this

/-! ## The reach set -/

/-- One step of the reach loop: bit `v` is set when `v` reads some station of `sources`. -/
theorem post_body_step {n : ℕ} {R : Rel} (hR : WF n R) (sources out : Std.U64) (v : Std.Usize)
    (hv : v.val < n) :
    ∃ out1 : Std.U64, (∀ u, out1.val.testBit u = true ↔
        out.val.testBit u = true ∨ (u = v.val ∧ ∃ w, sources.val.testBit w = true ∧ reads R v.val w)) ∧
      ∃ v1 : Std.Usize, v1.val = v.val + 1 ∧
        minerva.metis.influence.Influence.post_loop.body R sources out v = ok (cont (out1, v1)) := by
  unfold minerva.metis.influence.Influence.post_loop.body
  have hle := hR.le
  have hlt : v < R.stations := by rw [usize_lt_iff, hR.stations]; exact hv
  rw [if_pos hlt]
  obtain ⟨x, hx, hxa'⟩ := index_eq_arow R.rows v (by omega)
  have hxa : x = row R v.val := hxa'.trans (row_eq_arow R v.val).symm
  have hand : (x &&& sources).val = x.val &&& sources.val := UScalar.val_and x sources
  obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (Std.Usize.add_spec (x := v) (y := 1#usize) (by scalar_tac))
  have hreads : (∃ w, sources.val.testBit w = true ∧ reads R v.val w) ↔ x.val &&& sources.val ≠ 0 := by
    rw [land_ne_zero_iff, hxa]
    constructor
    · rintro ⟨w, hs, hr⟩; exact ⟨w, hr, hs⟩
    · rintro ⟨w, hr, hs⟩; exact ⟨w, hs, hr⟩
  by_cases hz : x.val &&& sources.val = 0
  · have hne : ((x &&& sources) != 0#u64) = false := by
      simp only [bne_eq_false_iff_eq, UScalar.eq_equiv, hand, hz]; simp
    refine ⟨out, fun u => ?_, v1, by simp [hv1v], ?_⟩
    · have : ¬∃ w, sources.val.testBit w = true ∧ reads R v.val w := by
        rw [hreads]; exact not_not.mpr hz
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, hw⟩)
        · exact h
        · exact absurd hw this
    · simp only [bind_tc_ok, hx, lift, hne, Bool.false_eq_true, ↓reduceIte, hv1]
  · have hne : ((x &&& sources) != 0#u64) = true := by
      rw [bne_iff_ne, Ne, UScalar.eq_equiv, hand]; simpa using hz
    obtain ⟨i, hi, hiv⟩ := Influence.shift_one_val v (by omega)
    refine ⟨out ||| i, fun u => ?_, v1, by simp [hv1v], ?_⟩
    · rw [UScalar.val_or, Nat.testBit_lor, hiv, testBit_two_pow', Bool.or_eq_true,
        decide_eq_true_iff]
      have : ∃ w, sources.val.testBit w = true ∧ reads R v.val w := hreads.mpr hz
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨h.symm, this⟩
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr h.symm
    · simp only [bind_tc_ok, hx, lift, hne, ↓reduceIte, hi, hv1]

theorem post_body_done {n : ℕ} {R : Rel} (hR : WF n R) (sources out : Std.U64) (v : Std.Usize)
    (hv : n ≤ v.val) :
    minerva.metis.influence.Influence.post_loop.body R sources out v = ok (done out) := by
  unfold minerva.metis.influence.Influence.post_loop.body
  have hlt : ¬v < R.stations := by rw [usize_lt_iff, hR.stations]; omega
  rw [if_neg hlt]

/-- The reach loop sets bit `v` for every station below `n` that reads some source. -/
theorem post_loop_spec {n : ℕ} {R : Rel} (hR : WF n R) (sources out : Std.U64) (v : Std.Usize)
    (hv : v.val ≤ n)
    (hinv : ∀ u, out.val.testBit u = true ↔ u < v.val ∧ ∃ w, sources.val.testBit w = true ∧ reads R u w) :
    minerva.metis.influence.Influence.post_loop R sources out v ⦃ Y =>
      ∀ u, Y.val.testBit u = true ↔ u < n ∧ ∃ w, sources.val.testBit w = true ∧ reads R u w ⦄ := by
  unfold minerva.metis.influence.Influence.post_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Std.U64 × Std.Usize) => n - state.2.val)
    (inv := fun state => state.2.val ≤ n ∧ ∀ u, state.1.val.testBit u = true ↔
      u < state.2.val ∧ ∃ w, sources.val.testBit w = true ∧ reads R u w)
    (post := fun Y => ∀ u, Y.val.testBit u = true ↔
      u < n ∧ ∃ w, sources.val.testBit w = true ∧ reads R u w)
    (body := fun state => minerva.metis.influence.Influence.post_loop.body R sources state.1 state.2)
    (x := (out, v))
  · intro state hInv
    rcases state with ⟨out', v'⟩
    simp only at hInv
    obtain ⟨hv', hinv'⟩ := hInv
    by_cases hlt : v'.val < n
    · obtain ⟨out1, hout1, v1, hv1, hbody⟩ := post_body_step hR sources out' v' hlt
      rw [hbody]
      simp only [spec_ok]
      refine ⟨⟨by omega, fun u => ?_⟩, by omega⟩
      rw [hout1 u, hinv' u, hv1]
      constructor
      · rintro (⟨hu, hw⟩ | ⟨huv, hw⟩)
        · exact ⟨by omega, hw⟩
        · rw [huv]; exact ⟨by omega, hw⟩
      · rintro ⟨hu, hw⟩
        by_cases huv : u = v'.val
        · exact Or.inr ⟨huv, huv ▸ hw⟩
        · exact Or.inl ⟨by omega, hw⟩
    · rw [post_body_done hR sources out' v' (by omega)]
      simp only [spec_ok]
      intro u
      rw [hinv' u]
      have : v'.val = n := by omega
      rw [this]
  · exact ⟨hv, hinv⟩

/-- The generated `post` sets bit `v` exactly when `v` is in range and reads some station of
`sources`. -/
theorem post_eq {n : ℕ} {R : Rel} (hR : WF n R) (sources : Std.U64) :
    ∃ Y : Std.U64, minerva.metis.influence.Influence.post R sources = ok Y ∧
      ∀ v, Y.val.testBit v = true ↔ v < n ∧ ∃ u, sources.val.testBit u = true ∧ reads R v u := by
  unfold minerva.metis.influence.Influence.post
  have hloop := post_loop_spec hR sources 0#u64 0#usize (by simp) (fun u => by simp)
  obtain ⟨Y, hY, hbits⟩ := spec_imp_exists hloop
  exact ⟨Y, hY, hbits⟩

/-- A word encodes a station set: bit `u` is set exactly when station `u` is in the set. -/
def Encodes {n : ℕ} (X : Finset (Fin n)) (m : Std.U64) : Prop :=
  ∀ u, m.val.testBit u = true ↔ ∃ x ∈ X, x.val = u

/-- The generated `post` denotes the image of the denoted graph: the one-round reach set. -/
theorem post_image {n : ℕ} {R : Rel} (hR : WF n R) {X : Finset (Fin n)} {m : Std.U64}
    (hm : Encodes X m) :
    ∃ Y : Std.U64, minerva.metis.influence.Influence.post R m = ok Y ∧
      Encodes (image (graphOf R hR) X) Y := by
  obtain ⟨Y, hY, hbits⟩ := post_eq hR m
  refine ⟨Y, hY, fun v => ?_⟩
  rw [hbits v]
  constructor
  · rintro ⟨hv, u, hu, hr⟩
    obtain ⟨x, hx, rfl⟩ := (hm u).mp hu
    refine ⟨⟨v, hv⟩, mem_image.mpr ⟨x, hx, ?_⟩, rfl⟩
    exact (edge_graphOf R hR x ⟨v, hv⟩).mpr hr
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, he⟩ := mem_image.mp hy
    exact ⟨y.2, x.val, (hm x.val).mpr ⟨x, hx, rfl⟩, (edge_graphOf R hR x y).mp he⟩

/-- A word whose value is the station's bit encodes the singleton. -/
theorem encodes_singleton {n : ℕ} (p : Fin n) (m : Std.U64) (hm : m.val = 2 ^ p.val) :
    Encodes ({p} : Finset (Fin n)) m := by
  intro u
  rw [hm, testBit_two_pow', decide_eq_true_iff]
  constructor
  · intro h; exact ⟨p, Finset.mem_singleton_self p, h⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_singleton.mp hx]

/-! ## The static union -/

theorem union_body_step {n : ℕ} (i : Std.Usize) (hi : i.val = n) (hle : n ≤ 64)
    (a a1 rows : Array Std.U64 64#usize) (v : Std.Usize) (hv : v.val < n) :
    ∃ z : Std.U64, z.val = (arow a v.val).val ||| (arow a1 v.val).val ∧
      ∃ v1 : Std.Usize, v1.val = v.val + 1 ∧
        minerva.metis.influence.Influence.union_loop.body i a a1 rows v = ok (cont (rows.set v z, v1)) := by
  unfold minerva.metis.influence.Influence.union_loop.body
  have hlt : v < i := by rw [usize_lt_iff]; omega
  rw [if_pos hlt]
  obtain ⟨x, hx, hxa⟩ := index_eq_arow a v (by omega)
  obtain ⟨y, hy, hya⟩ := index_eq_arow a1 v (by omega)
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (Array.update_spec rows v (x ||| y) (by simp; omega))
  obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (Std.Usize.add_spec (x := v) (y := 1#usize) (by scalar_tac))
  refine ⟨x ||| y, by rw [UScalar.val_or, hxa, hya], v1, by simp [hv1v], ?_⟩
  simp only [bind_tc_ok, hx, hy, lift, hr, hrv, hv1]

theorem union_body_done {n : ℕ} (i : Std.Usize) (hi : i.val = n)
    (a a1 rows : Array Std.U64 64#usize) (v : Std.Usize) (hv : n ≤ v.val) :
    minerva.metis.influence.Influence.union_loop.body i a a1 rows v = ok (done rows) := by
  unfold minerva.metis.influence.Influence.union_loop.body
  have hlt : ¬v < i := by rw [usize_lt_iff]; omega
  rw [if_neg hlt]

/-- The union loop fills row `w` with the disjunction of the two rows for `w < n` and leaves
the rest zero. -/
theorem union_loop_spec {n : ℕ} (i : Std.Usize) (hi : i.val = n) (hle : n ≤ 64)
    (a a1 rows : Array Std.U64 64#usize) (v : Std.Usize) (hv : v.val ≤ n)
    (hbelow : ∀ w, w < v.val → (arow rows w).val = (arow a w).val ||| (arow a1 w).val)
    (habove : ∀ w, v.val ≤ w → arow rows w = 0#u64) :
    minerva.metis.influence.Influence.union_loop i a a1 rows v ⦃ out =>
      (∀ w, w < n → (arow out w).val = (arow a w).val ||| (arow a1 w).val) ∧
        ∀ w, n ≤ w → arow out w = 0#u64 ⦄ := by
  unfold minerva.metis.influence.Influence.union_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Array Std.U64 64#usize × Std.Usize) => n - state.2.val)
    (inv := fun state => state.2.val ≤ n ∧
      (∀ w, w < state.2.val → (arow state.1 w).val = (arow a w).val ||| (arow a1 w).val) ∧
      ∀ w, state.2.val ≤ w → arow state.1 w = 0#u64)
    (post := fun out => (∀ w, w < n → (arow out w).val = (arow a w).val ||| (arow a1 w).val) ∧
      ∀ w, n ≤ w → arow out w = 0#u64)
    (body := fun state => minerva.metis.influence.Influence.union_loop.body i a a1 state.1 state.2)
    (x := (rows, v))
  · intro state hInv
    rcases state with ⟨rows', v'⟩
    simp only at hInv
    obtain ⟨hv', hbelow', habove'⟩ := hInv
    by_cases hlt : v'.val < n
    · obtain ⟨z, hz, v1, hv1, hbody⟩ := union_body_step i hi hle a a1 rows' v' hlt
      rw [hbody]
      simp only [spec_ok]
      refine ⟨⟨by omega, fun w hw => ?_, fun w hw => ?_⟩, by omega⟩
      · rw [arow_set _ _ _ (by omega)]
        by_cases hwv : w = v'.val
        · rw [if_pos hwv, hz, hwv]
        · rw [if_neg hwv]; exact hbelow' w (by omega)
      · rw [arow_set _ _ _ (by omega), if_neg (by omega)]
        exact habove' w (by omega)
    · rw [union_body_done i hi a a1 rows' v' (by omega)]
      simp only [spec_ok]
      have hvn : v'.val = n := by omega
      exact ⟨fun w hw => hbelow' w (by omega), fun w hw => habove' w (by omega)⟩
  · exact ⟨hv, hbelow, habove⟩

/-- The generated `union` denotes the disjunction of the two relations and is well formed. -/
theorem union_eq {n : ℕ} {R T : Rel} (hR : WF n R) (hT : WF n T) :
    ∃ U : Rel, minerva.metis.influence.Influence.union R T = ok (some U) ∧ WF n U ∧
      ∀ v u, reads U v u ↔ reads R v u ∨ reads T v u := by
  unfold minerva.metis.influence.Influence.union
  have heq : ¬(R.stations != T.stations) = true := by
    rw [bne_iff_ne, Ne, UScalar.eq_equiv, hR.stations, hT.stations]; simp
  simp only [heq, Bool.false_eq_true, ↓reduceIte]
  have hloop := union_loop_spec R.stations hR.stations hR.le R.rows T.rows
    (Array.repeat 64#usize 0#u64) 0#usize (by simp) (fun w hw => by simp at hw)
    (fun w _ => by rw [arow_repeat]; split_ifs <;> rfl)
  obtain ⟨rows1, hrows1, hbelow, habove⟩ := spec_imp_exists hloop
  have key : ∀ v u, reads { R with rows := rows1 } v u ↔ reads R v u ∨ reads T v u := by
    intro v u
    simp only [reads_iff_testBit, row_eq_arow]
    show (arow rows1 v).val.testBit u = true ↔ _
    by_cases hv : v < n
    · rw [hbelow v hv, Nat.testBit_lor]; simp
    · rw [habove v (by omega)]
      constructor
      · intro h; simp at h
      · rintro (h | h)
        · exact absurd (hR.bounded v u h).1 hv
        · exact absurd (hT.bounded v u h).1 hv
  refine ⟨{ R with rows := rows1 }, by simp only [hrows1, bind_tc_ok], ⟨hR.stations, hR.pos, hR.le,
    fun v hv => (key v v).mpr (Or.inl (hR.self v hv)), fun v u h => ?_⟩, key⟩
  rcases (key v u).mp h with h | h
  · exact hR.bounded v u h
  · exact hT.bounded v u h

/-- The static union of a list of relations with every self-loop, at station-number level. -/
def denoteUnion (n : ℕ) (L : List Rel) (v u : ℕ) : Prop :=
  (v = u ∧ v < n) ∨ ∃ R ∈ L, reads R v u

theorem union_all_body_step {n : ℕ} (set : Slice Rel) (hwf : ∀ R ∈ set.val, WF n R)
    (acc : Rel) (hacc : WF n acc) (k : Std.Usize) (hk : k.val < set.val.length) :
    ∃ next : Rel, WF n next ∧
      (∀ v u, reads next v u ↔ reads acc v u ∨ reads set.val[k.val] v u) ∧
      ∃ k1 : Std.Usize, k1.val = k.val + 1 ∧
        minerva.metis.influence.Influence.union_all_loop.body set acc k = ok (cont (next, k1)) := by
  unfold minerva.metis.influence.Influence.union_all_loop.body
  have hlt : k < Slice.len set := by rw [usize_lt_iff]; simp [Slice.len]; omega
  simp only [hlt, ↓reduceIte]
  obtain ⟨x, hx, hxv⟩ := spec_imp_exists (Slice.index_usize_spec set k hk)
  have hxv' : x = set.val[k.val] := hxv
  have hxwf : WF n x := by rw [hxv']; exact hwf _ (List.getElem_mem hk)
  obtain ⟨U, hU, hUwf, hUreads⟩ := union_eq hacc hxwf
  obtain ⟨k1, hk1, hk1v⟩ := spec_imp_exists (Std.Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
  refine ⟨U, hUwf, fun v u => hxv' ▸ hUreads v u, k1, by simp [hk1v], ?_⟩
  simp only [bind_tc_ok, hx]
  rw [hU]
  simp only [bind_tc_ok, hk1]

theorem union_all_body_done (set : Slice Rel) (acc : Rel) (k : Std.Usize)
    (hk : set.val.length ≤ k.val) :
    minerva.metis.influence.Influence.union_all_loop.body set acc k = ok (done (some acc)) := by
  unfold minerva.metis.influence.Influence.union_all_loop.body
  have hlt : ¬k < Slice.len set := by rw [usize_lt_iff]; simp [Slice.len]; omega
  simp only [hlt, ↓reduceIte]

/-- The union loop folds the static union of the declared set over the identity. -/
theorem union_all_loop_spec {n : ℕ} (set : Slice Rel) (hwf : ∀ R ∈ set.val, WF n R)
    (acc : Rel) (hacc : WF n acc) (k : Std.Usize) (hk : k.val ≤ set.val.length)
    (hinv : ∀ v u, reads acc v u ↔ denoteUnion n (set.val.take k.val) v u) :
    minerva.metis.influence.Influence.union_all_loop set acc k ⦃ out =>
      ∃ U : Rel, out = some U ∧ WF n U ∧ ∀ v u, reads U v u ↔ denoteUnion n set.val v u ⦄ := by
  unfold minerva.metis.influence.Influence.union_all_loop
  apply fold_loop_spec set.val.length
    (post := fun out => ∃ U : Rel, out = some U ∧ WF n U ∧
      ∀ v u, reads U v u ↔ denoteUnion n set.val v u)
    (body := minerva.metis.influence.Influence.union_all_loop.body set)
    (inv := fun acc k => k.val ≤ set.val.length ∧ WF n acc ∧
      ∀ v u, reads acc v u ↔ denoteUnion n (set.val.take k.val) v u)
    (acc := acc) (k := k)
  · intro acc' k' hInv hlt
    obtain ⟨hk', hacc', hinv'⟩ := hInv
    obtain ⟨next, hnext, hreads, k1, hk1, hbody⟩ := union_all_body_step set hwf acc' hacc' k' hlt
    refine ⟨next, k1, hbody, ⟨by omega, hnext, fun v u => ?_⟩, hk1⟩
    rw [hreads v u, hinv' v u, hk1, take_succ_of_lt _ hlt]
    simp only [denoteUnion, List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | ⟨R, hR, hr⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨R, Or.inl hR, hr⟩
      · exact Or.inr ⟨_, Or.inr rfl, h⟩
    · rintro (h | ⟨R, hR | rfl, hr⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨R, hR, hr⟩)
      · exact Or.inr hr
  · intro acc' k' hInv hdone
    obtain ⟨_, hacc', hinv'⟩ := hInv
    refine ⟨some acc', union_all_body_done set acc' k' hdone, acc', rfl, hacc', fun v u => ?_⟩
    have : set.val.take k'.val = set.val := List.take_of_length_le hdone
    rw [hinv' v u, this]
  · exact ⟨hk, hacc, hinv⟩

/-- The generated `union_all` denotes the static union of the declared set with every
self-loop, and is well formed. -/
theorem union_all_eq {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) (set : Slice Rel) (hwf : ∀ R ∈ set.val, WF n R) :
    ∃ U : Rel, minerva.metis.influence.Influence.union_all stations set = ok (some U) ∧ WF n U ∧
      ∀ v u, reads U v u ↔ denoteUnion n set.val v u := by
  unfold minerva.metis.influence.Influence.union_all
  obtain ⟨I, hI, hIwf, hIreads⟩ := identity_wf hpos hle stations hs
  rw [hI]
  simp only [bind_tc_ok]
  have hloop := union_all_loop_spec set hwf I hIwf 0#usize (by simp) (fun v u => by
    rw [hIreads]; simp [denoteUnion])
  obtain ⟨out, hout, U, rfl, hU, hreads⟩ := spec_imp_exists hloop
  exact ⟨U, hout, hU, hreads⟩

/-! ## Strong connectivity -/

theorem sc_body_step {n : ℕ} {R : Rel} (hR : WF n R) (acc : Rel) (hacc : WF n acc)
    (k : Std.Usize) (hk : k.val < n) :
    ∃ next : Rel, WF n next ∧
      (∀ u v, u < n → v < n → (reads next v u ↔ (denote acc ∘r denote R) u v)) ∧
      ∃ k1 : Std.Usize, k1.val = k.val + 1 ∧
        minerva.metis.influence.Influence.is_strongly_connected_loop.body R.stations R.rows acc k =
          ok (cont (next, k1)) := by
  unfold minerva.metis.influence.Influence.is_strongly_connected_loop.body
  have hlt : k < R.stations := by rw [usize_lt_iff, hR.stations]; exact hk
  rw [if_pos hlt]
  have hRe : ({ stations := R.stations, rows := R.rows } : Rel) = R := rfl
  rw [hRe]
  obtain ⟨C, hC, hCwf, hCreads⟩ := compose_wf hacc hR
  obtain ⟨k1, hk1, hk1v⟩ := spec_imp_exists (Std.Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
  refine ⟨C, hCwf, fun u v hu hv => ?_, k1, by simp [hk1v], ?_⟩
  · rw [hCreads ⟨u, hu⟩ ⟨v, hv⟩]
    constructor
    · rintro ⟨z, h1, h2⟩
      exact ⟨z.val, (edge_graphOf _ _ _ _).mp h1, (edge_graphOf _ _ _ _).mp h2⟩
    · rintro ⟨z, h1, h2⟩
      have hz : z < n := (hR.bounded v z h2).2
      exact ⟨⟨z, hz⟩, (edge_graphOf _ _ _ _).mpr h1, (edge_graphOf _ _ _ _).mpr h2⟩
  · rw [hC]
    simp only [bind_tc_ok, hk1]

theorem sc_body_done {n : ℕ} {R : Rel} (hR : WF n R) (acc : Rel) (hacc : WF n acc)
    (k : Std.Usize) (hk : n ≤ k.val) :
    ∃ b : Bool, (b = true ↔ ∀ v u, v < n → u < n → reads acc v u) ∧
      minerva.metis.influence.Influence.is_strongly_connected_loop.body R.stations R.rows acc k =
        ok (done b) := by
  unfold minerva.metis.influence.Influence.is_strongly_connected_loop.body
  have hlt : ¬k < R.stations := by rw [usize_lt_iff, hR.stations]; omega
  rw [if_neg hlt]
  obtain ⟨b, hb, hbiff⟩ := is_complete_eq hacc
  exact ⟨b, hbiff, by simp only [bind_tc_ok, hb]⟩

/-- The connectivity loop composes `n - 1` copies and tests completeness. -/
theorem sc_loop_spec {n : ℕ} {R : Rel} (hR : WF n R) (acc : Rel) (hacc : WF n acc)
    (k : Std.Usize) (hk : 1 ≤ k.val ∧ k.val ≤ n)
    (hinv : ∀ u v, u < n → v < n →
      (reads acc v u ↔ denoteProduct (List.replicate (k.val - 1) R) u v)) :
    minerva.metis.influence.Influence.is_strongly_connected_loop R.stations R.rows acc k ⦃ b =>
      b = true ↔ CompleteN n (denoteProduct (List.replicate (n - 1) R)) ⦄ := by
  unfold minerva.metis.influence.Influence.is_strongly_connected_loop
  apply fold_loop_spec n
    (inv := fun acc k => 1 ≤ k.val ∧ k.val ≤ n ∧ WF n acc ∧
      ∀ u v, u < n → v < n →
        (reads acc v u ↔ denoteProduct (List.replicate (k.val - 1) R) u v))
    (post := fun b => b = true ↔ CompleteN n (denoteProduct (List.replicate (n - 1) R)))
    (body := minerva.metis.influence.Influence.is_strongly_connected_loop.body R.stations R.rows)
    (acc := acc) (k := k)
  · intro acc' k' hInv hlt
    obtain ⟨hk1, hkn, hacc', hinv'⟩ := hInv
    obtain ⟨next, hnext, hreads, k1, hk1v, hbody⟩ := sc_body_step hR acc' hacc' k' hlt
    refine ⟨next, k1, hbody, ⟨by omega, by omega, hnext, fun u v hu hv => ?_⟩, hk1v⟩
    rw [hreads u v hu hv, hk1v]
    have hrep : List.replicate (k'.val + 1 - 1) R = List.replicate (k'.val - 1) R ++ [R] := by
      rw [Nat.add_sub_cancel, ← List.replicate_succ']
      congr 1
      omega
    rw [hrep, denoteProduct_append]
    constructor
    · rintro ⟨z, h1, h2⟩
      have hz : z < n := (hacc'.bounded z u h1).1
      exact ⟨z, (hinv' u z hu hz).mp h1, (denoteProduct_singleton _ _ _).mpr h2⟩
    · rintro ⟨z, h1, h2⟩
      have h2' := (denoteProduct_singleton _ _ _).mp h2
      have hz : z < n := (hR.bounded v z h2').2
      exact ⟨z, (hinv' u z hu hz).mpr h1, h2'⟩
  · intro acc' k' hInv hdone
    obtain ⟨_, hkn, hacc', hinv'⟩ := hInv
    obtain ⟨b, hbiff, hbody⟩ := sc_body_done hR acc' hacc' k' hdone
    refine ⟨b, hbody, ?_⟩
    have hkn' : k'.val = n := by omega
    rw [hbiff]
    constructor
    · intro hall u v hu hv
      rw [← hkn']
      exact (hinv' u v hu hv).mp (hall v u hv hu)
    · intro hall v u hv hu
      rw [hinv' u v hu hv, hkn']
      exact hall u v hu hv
  · exact ⟨hk.1, hk.2, hacc, hinv⟩

/-- The generated `is_strongly_connected` decides completeness of the `n - 1`-fold product. -/
theorem is_strongly_connected_eq {n : ℕ} {R : Rel} (hR : WF n R) :
    ∃ b : Bool, minerva.metis.influence.Influence.is_strongly_connected R = ok b ∧
      (b = true ↔ CompleteN n (denoteProduct (List.replicate (n - 1) R))) := by
  unfold minerva.metis.influence.Influence.is_strongly_connected
  obtain ⟨I, hI, hIwf, hIreads⟩ := identity_wf hR.pos hR.le R.stations hR.stations
  rw [hI]
  simp only [bind_tc_ok]
  have hloop := sc_loop_spec hR I hIwf 1#usize (by simp; exact hR.pos) (fun u v hu hv => by
    rw [hIreads]; simp; exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hv⟩⟩)
  obtain ⟨b, hb, hbiff⟩ := spec_imp_exists hloop
  exact ⟨b, hb, hbiff⟩

/-- The product of `k` copies of a denoted graph is the number-level product of `k` copies. -/
theorem replicate_graphsOf {n : ℕ} (R : Rel) (hR : WF n R) (k : ℕ) (u v : Fin n) :
    MinervaOrder.TemporalExchange.product (List.replicate k (graphOf R hR)) u v ↔
      denoteProduct (List.replicate k R) u.val v.val := by
  have : List.replicate k (graphOf R hR) =
      graphsOf (List.replicate k R) (fun T hT => (List.eq_of_mem_replicate hT) ▸ hR) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [List.replicate_succ, graphsOf]; rw [ih]
  rw [this, product_graphsOf]

/-- Completeness of the `card - 1`-fold product is strong connectivity. -/
theorem complete_replicate_iff {n : ℕ} (G : Graph (Fin n)) (hpos : 0 < n) :
    Complete (MinervaOrder.TemporalExchange.product (List.replicate (n - 1) G)) ↔
      MinervaOrder.FairClosure.StronglyConnected G.nbr := by
  constructor
  · intro hc
    exact scUnion_singleton.mp (scUnion_of_subset
      (fun G' hG' => by rw [List.eq_of_mem_replicate hG']; exact List.mem_singleton_self G)
      (scUnion_of_complete hc))
  · intro hsc
    exact complete_of_stronglyConnected
      (fun G' hG' => by rw [List.eq_of_mem_replicate hG']; exact hsc)
      (by simp; omega)

/-- The generated `is_strongly_connected` decides strong connectivity of the denoted graph. -/
theorem is_strongly_connected_sc {n : ℕ} {R : Rel} (hR : WF n R) :
    ∃ b : Bool, minerva.metis.influence.Influence.is_strongly_connected R = ok b ∧
      (b = true ↔ MinervaOrder.FairClosure.StronglyConnected (graphOf R hR).nbr) := by
  obtain ⟨b, hb, hbiff⟩ := is_strongly_connected_eq hR
  refine ⟨b, hb, ?_⟩
  rw [hbiff, ← complete_replicate_iff (graphOf R hR) hR.pos]
  constructor
  · intro hall u v
    exact (replicate_graphsOf R hR _ u v).mpr (hall u.val v.val u.2 v.2)
  · intro hall u v hu hv
    exact (replicate_graphsOf R hR _ ⟨u, hu⟩ ⟨v, hv⟩).mp (hall _ _)

/-! ## The bridge to the declared-set layer -/

open MinervaOrder.DeclaredSet

/-- The declared set as a labelled alphabet: letter `a` is the `a`-th relation's graph. -/
def alphabet {n : ℕ} (L : List Rel) (h : ∀ R ∈ L, WF n R) : Fin L.length → Graph (Fin n) :=
  fun a => graphOf L[a.val] (h _ (List.getElem_mem a.2))

/-- The static union of the alphabet is membership in the declared set. -/
theorem union_alphabet {n : ℕ} (L : List Rel) (h : ∀ R ∈ L, WF n R) (u v : Fin n) :
    Union (alphabet L h) u v ↔ ∃ R ∈ L, reads R v.val u.val := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨L[a.val], List.getElem_mem a.2, (edge_graphOf _ _ _ _).mp ha⟩
  · rintro ⟨R, hR, hr⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hR
    exact ⟨⟨i, hi⟩, (edge_graphOf _ _ _ _).mpr hr⟩

/-- The denoted union graph's edges are the alphabet's union with every self-loop. -/
theorem edge_union_graph {n : ℕ} {L : List Rel} {h : ∀ R ∈ L, WF n R} {U : Rel} (hU : WF n U)
    (hreads : ∀ v u, reads U v u ↔ denoteUnion n L v u) (u v : Fin n) :
    Edge (graphOf U hU) u v ↔ u = v ∨ Union (alphabet L h) u v := by
  rw [edge_graphOf, hreads, union_alphabet]
  simp only [denoteUnion, Fin.ext_iff]
  constructor
  · rintro (⟨h1, _⟩ | h1)
    · exact Or.inl h1.symm
    · exact Or.inr h1
  · rintro (h1 | h1)
    · exact Or.inl ⟨h1.symm, v.2⟩
    · exact Or.inr h1

/-- Adding self-loops changes no reachability. -/
theorem reflTransGen_or_eq {α : Type*} (r : α → α → Prop) (a b : α) :
    Relation.ReflTransGen (fun x y => x = y ∨ r x y) a b ↔ Relation.ReflTransGen r a b := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih =>
      rcases hxy with rfl | hxy
      · exact ih
      · exact ih.tail hxy
  · intro h
    exact h.mono fun _ _ hxy => Or.inr hxy

/-- Strong connectivity of the denoted union graph is strong connectivity of the alphabet's
static union. -/
theorem sc_union_graph {n : ℕ} {L : List Rel} {h : ∀ R ∈ L, WF n R} {U : Rel} (hU : WF n U)
    (hreads : ∀ v u, reads U v u ↔ denoteUnion n L v u) :
    MinervaOrder.FairClosure.StronglyConnected (graphOf U hU).nbr ↔ UnionSC (alphabet L h) := by
  constructor
  · intro hsc u v
    exact (reflTransGen_or_eq (Union (alphabet L h)) u v).mp
      ((hsc u v).mono fun a b hab => (edge_union_graph hU hreads a b).mp hab)
  · intro hsc u v
    exact ((reflTransGen_or_eq (Union (alphabet L h)) u v).mpr (hsc u v)).mono
      fun a b hab => (edge_union_graph hU hreads a b).mpr hab

/-- The shipped decision on the static union is exactly primitivity of the declared set: the
generated `union_all` then `is_strongly_connected` answers `true` exactly when some word over
the set has a complete product, and then a word of at most `2 n - 2` letters does. -/
theorem union_all_primitive {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) (set : Slice Rel) (hwf : ∀ R ∈ set.val, WF n R) :
    ∃ U : Rel, ∃ b : Bool,
      minerva.metis.influence.Influence.union_all stations set = ok (some U) ∧
      minerva.metis.influence.Influence.is_strongly_connected U = ok b ∧
      (b = true ↔ Primitive (alphabet set.val hwf)) ∧
      (b = true → ∃ w : List (Fin set.val.length), w.length ≤ 2 * n - 2 ∧
        Complete (wordProduct (alphabet set.val hwf) w)) := by
  obtain ⟨U, hU, hUwf, hUreads⟩ := union_all_eq hpos hle stations hs set hwf
  obtain ⟨b, hb, hbiff⟩ := is_strongly_connected_sc hUwf
  have hsc : b = true ↔ UnionSC (alphabet set.val hwf) := by
    rw [hbiff, sc_union_graph hUwf hUreads]
  refine ⟨U, b, hU, hb, by rw [hsc, primitive_iff_unionSC], fun htrue => ?_⟩
  obtain ⟨w, hlen, hw⟩ := exists_complete_word (hsc.mp htrue)
  exact ⟨w, by simpa using hlen, hw⟩

/-- The shipped decision on every member is exactly the uniform-horizon condition: the
generated `is_strongly_connected` answers `true` on every member exactly when every infinite
word over the set has a complete prefix within one uniform bound, and then `n - 1` rounds
suffice. -/
theorem members_sc_uniform {n : ℕ} (set : Slice Rel) (hwf : ∀ R ∈ set.val, WF n R) :
    (∀ R ∈ set.val, minerva.metis.influence.Influence.is_strongly_connected R = ok true) ↔
      AllSC (alphabet set.val hwf) := by
  constructor
  · intro hall a
    obtain ⟨b, hb, hbiff⟩ := is_strongly_connected_sc (hwf _ (List.getElem_mem a.2))
    have := hall _ (List.getElem_mem a.2)
    rw [hb] at this
    exact hbiff.mp (ok.inj this)
  · intro hsc R hR
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hR
    obtain ⟨b, hb, hbiff⟩ := is_strongly_connected_sc (hwf _ hR)
    rw [hb, hbiff.mpr (hsc ⟨i, hi⟩)]

/-- Every word over a set whose members all pass the shipped decision completes within
`n - 1` rounds. -/
theorem members_sc_complete {n : ℕ} (set : Slice Rel) (hwf : ∀ R ∈ set.val, WF n R)
    (hall : ∀ R ∈ set.val, minerva.metis.influence.Influence.is_strongly_connected R = ok true)
    (α : ℕ → Fin set.val.length) :
    Complete (prefixProduct (alphabet set.val hwf ∘ α) (n - 1)) := by
  have hsc := (members_sc_uniform set hwf).mp hall
  refine complete_of_stronglyConnected (fun G hG => ?_)
    (by simp only [Fintype.card_fin, segment_length]; omega)
  obtain ⟨j, _, rfl⟩ := mem_segment.mp hG
  exact hsc _

/-! ## Axiom footprints -/

/-- info: 'Influence.Declared.land_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.land_ne_zero_iff

/-- info: 'Influence.Declared.post_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.post_body_step

/-- info: 'Influence.Declared.post_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.post_body_done

/-- info: 'Influence.Declared.post_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.post_loop_spec

/-- info: 'Influence.Declared.post_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.post_eq

/-- info: 'Influence.Declared.post_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.post_image

/-- info: 'Influence.Declared.encodes_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.encodes_singleton

/-- info: 'Influence.Declared.union_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.union_body_step

/-- info: 'Influence.Declared.union_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.union_body_done

/-- info: 'Influence.Declared.union_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.union_loop_spec

/-- info: 'Influence.Declared.union_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.union_eq

/-- info: 'Influence.Declared.union_all_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.union_all_body_step

/-- info: 'Influence.Declared.union_all_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.union_all_body_done

/-- info: 'Influence.Declared.union_all_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.union_all_loop_spec

/-- info: 'Influence.Declared.union_all_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.union_all_eq

/-- info: 'Influence.Declared.sc_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.sc_body_step

/-- info: 'Influence.Declared.sc_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.sc_body_done

/-- info: 'Influence.Declared.sc_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.sc_loop_spec

/-- info: 'Influence.Declared.is_strongly_connected_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.is_strongly_connected_eq

/-- info: 'Influence.Declared.replicate_graphsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.replicate_graphsOf

/-- info: 'Influence.Declared.complete_replicate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.complete_replicate_iff

/-- info: 'Influence.Declared.is_strongly_connected_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.is_strongly_connected_sc

/-- info: 'Influence.Declared.union_alphabet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.union_alphabet

/-- info: 'Influence.Declared.edge_union_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.edge_union_graph

/-- info: 'Influence.Declared.reflTransGen_or_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Influence.Declared.reflTransGen_or_eq

/-- info: 'Influence.Declared.sc_union_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.sc_union_graph

/-- info: 'Influence.Declared.union_all_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.union_all_primitive

/-- info: 'Influence.Declared.members_sc_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.members_sc_uniform

/-- info: 'Influence.Declared.members_sc_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Declared.members_sc_complete
end Influence.Declared

import Cubical.Foundations

/-! # One step back in the reach module

`@[step]` triples for the generated `table.reach.earlier` and `table.reach.back`, for any
`seen` (the guide of `witness` is not trusted).

* `table.reach.earlier_spec` (needs `K ≤ 16`, `size ≤ Usize.max`, `t` in the box, `i < K`):
  `b = true ↔ Earlier extent seen (vert t) i`.
* `table.reach.back_spec` (needs `K ≤ 16`, `size ≤ Usize.max`, `t` in the box): `some j`
  gives `j < K`, `Earlier` at `j` and at no smaller axis; `none` gives `Earlier` at no axis.

`Earlier extent seen t i`: `0 < t i`, and the cell of `t - e_i` (`down t {i}`) is an index of
`seen` holding `true`. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-- Axis `i` steps back from `t` to a cell that `seen` holds true. -/
def Earlier {K : Usize} (extent : Array Usize K) (seen : Slice Bool) (t : Fin K.val → ℕ)
    (i : Fin K.val) : Prop :=
  0 < t i ∧ pos extent (down t {i}) < seen.val.length ∧
    seen.val[pos extent (down t {i})]! = true

/-- The guard `c < seen.len` on values. -/
theorem lt_len_iff {α : Type} (s : Slice α) (c : Usize) : c < s.len ↔ c.val < s.val.length := by
  constructor <;> intro h <;> scalar_tac

/-- `earlier t i` decides `Earlier` at axis `i`. -/
@[step]
theorem table.reach.earlier_spec {K : Usize} (extent : Array Usize K) (seen : Slice Bool)
    (t : Array Usize K) (i : Usize) (hK : K.val ≤ 16) (hsz : size extent ≤ Usize.max)
    (ht : InBox extent (vert t)) (hi : i.val < K.val) :
    table.reach.earlier extent seen t i ⦃ b =>
      (b = true ↔ Earlier extent seen (vert t) ⟨i.val, hi⟩) ⦄ := by
  unfold table.reach.earlier
  step as ⟨m, hm⟩
  have hm' : m.val = 2 ^ i.val := by rw [hm, if_pos (by omega)]
  have hax : axes K m = {⟨i.val, hi⟩} := axes_single hm'
  have hlt : m.val < 2 ^ K.val := by rw [hm']; exact Nat.pow_lt_pow_right (by norm_num) hi
  step as ⟨o, ho⟩
  rcases o with _ | d <;> simp only at ho ⊢
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨hp, _, _⟩
    apply ho
    refine ⟨hlt, ?_⟩
    rw [hax]
    simpa using hp
  · obtain ⟨_, hpos, hd⟩ := ho
    rw [hax] at hpos hd
    have hp : 0 < vert t ⟨i.val, hi⟩ := hpos _ (Finset.mem_singleton_self _)
    step as ⟨o1, ho1⟩
    rcases o1 with _ | c <;> simp only at ho1 ⊢
    · exact absurd ⟨by rw [hd]; exact inBox_down ht _, hsz⟩ ho1
    · rw [hd] at ho1
      split_ifs with hc
      · have hc' : c.val < seen.val.length := (lt_len_iff seen c).mp hc
        step as ⟨b, hb⟩
        rw [hb, ← getElem!_pos seen.val c.val hc', Earlier, ← ho1]
        exact ⟨fun h => ⟨hp, hc', h⟩, fun h => h.2.2⟩
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨_, hl, _⟩
        exact hc ((lt_len_iff seen c).mpr (ho1 ▸ hl))

/-- What `back` returns: the least axis with `Earlier`, or `none` when there is none. -/
def BackPost {K : Usize} (extent : Array Usize K) (seen : Slice Bool) (t : Fin K.val → ℕ)
    (o : Option Usize) : Prop :=
  match o with
  | some j => ∃ h : j.val < K.val, Earlier extent seen t ⟨j.val, h⟩ ∧
      ∀ i : Fin K.val, i.val < j.val → ¬ Earlier extent seen t i
  | none => ∀ i : Fin K.val, ¬ Earlier extent seen t i

/-- The loop of `back` scans the axes upward and stops after the first with `Earlier`. -/
theorem table.reach.back_loop_spec {K : Usize} (extent : Array Usize K) (seen : Slice Bool)
    (t : Array Usize K) (hK : K.val ≤ 16) (hsz : size extent ≤ Usize.max)
    (ht : InBox extent (vert t)) :
    table.reach.back_loop extent seen t none false 0#usize ⦃ o =>
      BackPost extent seen (vert t) o ⦄ := by
  unfold table.reach.back_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Option Usize × Bool × Usize) => K.val - st.2.2.val)
    (inv := fun (st : Option Usize × Bool × Usize) => st.2.2.val ≤ K.val ∧
      (st.2.1 = false → st.1 = none ∧
        ∀ i : Fin K.val, i.val < st.2.2.val → ¬ Earlier extent seen (vert t) i) ∧
      (st.2.1 = true → ∃ w : Usize, st.1 = some w ∧ w.val + 1 = st.2.2.val ∧
        BackPost extent seen (vert t) (some w)))
    (post := fun o => BackPost extent seen (vert t) o)
    (body := fun (found1, stop1, i1) => table.reach.back_loop.body extent seen t found1 stop1 i1)
    (x := (none, false, 0#usize))
  · rintro ⟨found, stop, i⟩ ⟨hi, hf, ht'⟩
    simp only at hi hf ht'
    unfold table.reach.back_loop.body
    dsimp only
    split_ifs with hik hs
    · obtain ⟨w, rfl, _, hw⟩ := ht' hs
      simpa using hw
    · have hik' : i.val < K.val := by scalar_tac
      obtain ⟨rfl, hpre⟩ := hf (by simpa using hs)
      step as ⟨b, hb⟩
      apply WP.spec_bind (Pₘ := fun found1 => found1 = if b then some i else none)
      · cases b <;> simp
      · intro found1 hfound
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, fun hb' => ?_, fun hb' => ?_, by scalar_tac⟩
        · subst hb'
          refine ⟨by simpa using hfound, fun j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show j.val < i.val + 1 by scalar_tac) with hj | hj
          · exact hpre j hj
          · obtain rfl : j = ⟨i.val, hik'⟩ := Fin.ext hj
            simpa using hb
        · subst hb'
          refine ⟨i, by simpa using hfound, by scalar_tac, hik', hb.mp rfl, hpre⟩
    · cases stop
      · obtain ⟨rfl, hpre⟩ := hf rfl
        have hiK : i.val = K.val := by scalar_tac
        simp only [WP.spec_ok, BackPost]
        exact fun j => hpre j (by omega)
      · obtain ⟨w, rfl, _, hw⟩ := ht' rfl
        simpa using hw
  · exact ⟨by simp, fun _ => ⟨rfl, fun j hj => absurd hj (by simp)⟩, fun h => absurd h (by simp)⟩

/-- `back t` is the least axis `j < K` with `0 < t j` and the cell of `t - e_j` an index of
`seen` holding `true`, or `none` when there is none. For any `seen`. -/
@[step]
theorem table.reach.back_spec {K : Usize} (extent : Array Usize K) (seen : Slice Bool)
    (t : Array Usize K) (hK : K.val ≤ 16) (hsz : size extent ≤ Usize.max)
    (ht : InBox extent (vert t)) :
    table.reach.back extent seen t ⦃ o => match o with
      | some j => ∃ h : j.val < K.val, Earlier extent seen (vert t) ⟨j.val, h⟩ ∧
          ∀ i : Fin K.val, i.val < j.val → ¬ Earlier extent seen (vert t) i
      | none => ∀ i : Fin K.val, ¬ Earlier extent seen (vert t) i ⦄ := by
  unfold table.reach.back
  exact table.reach.back_loop_spec extent seen t hK hsz ht

end cubical

/-- info: 'cubical.lt_len_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.lt_len_iff

/-- info: 'cubical.table.reach.earlier_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.earlier_spec

/-- info: 'cubical.table.reach.back_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.back_loop_spec

/-- info: 'cubical.table.reach.back_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.back_spec

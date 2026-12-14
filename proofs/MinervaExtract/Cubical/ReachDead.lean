import Cubical.ReachTable

/-! # Dead vectors and deadlock in the extracted kernel

Hoare triples for the generated `table.reach.dead_at`, `table.reach.dead`,
`table.reach.first_dead` and `table.reach.deadlock`, and `dead_spec`, `deadlock_none`,
`deadlock_some`, `deadlock_scratch`, `deadlock_ok`, `dead_total` and `deadlock_total`, the
statements against the denoted system; `Dead S x`: no axis can step at `x`.

* `table.reach.dead_at_spec` (needs `Admitted`): `r = true ↔ ∀ i, ¬ legal (up (vert v) {i})`.
* `table.reach.dead_spec` (total): `Ok b` gives admitted inputs, `v` in the box and `b = true
  ↔ Dead`; `Err` gives `¬ Admitted ∨ ¬ InBox`.
* `table.reach.first_dead_spec` (needs `Admitted`): the least cell `DeadCell` (true in `seen`,
  not the last index, its vertex dead), or `none`.
* `table.reach.deadlock_spec` (total): on `Ok o`, the `reach_table` equation for the scratch
  buffer, its meaning, and `FirstDeadPost` of `o`; on `Err`, the inputs are not admitted or
  the buffer has the wrong length.

The bridges: `x + vec [i] = up x {i}` (`add_vec_singleton`, so `Dead` is `dead_iff`), and the
top vertex has the last cell, `pos extent (vert extent) + 1 = size extent` (`pos_top`). -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-- No axis can step at `x`. -/
def Dead {K : Usize} (S : VSys (Fin K.val)) (x : Fin K.val → ℕ) : Prop :=
  ∀ i, ¬ S.legal (x + vec [i])

/-! ## Bridges -/

/-- A step on axis `i` is `up x {i}`. -/
theorem add_vec_singleton {K : Usize} (x : Fin K.val → ℕ) (i : Fin K.val) :
    x + vec [i] = up x {i} := by
  funext j
  simp only [Pi.add_apply, up, Finset.mem_singleton, vec]
  split_ifs with hj
  · subst hj
    simp
  · simp [Ne.symm hj]

/-- `Dead` in the `up` form of `above_at_spec`. -/
theorem dead_iff {K : Usize} (S : VSys (Fin K.val)) (x : Fin K.val → ℕ) :
    Dead S x ↔ ∀ i, ¬ S.legal (up x {i}) := by
  simp only [Dead, add_vec_singleton]

/-- All digits at their maximum: one below the product of the radices. -/
theorem radixSum_self (e : ℕ → ℕ) (n : ℕ) : radixSum e e n + 1 = radixProd e n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [radixSum_succ, radixProd_succ, ← ih]
    ring

/-- The top vertex has the last cell. -/
theorem pos_top {K : Usize} (extent : Array Usize K) :
    pos extent (vert extent) + 1 = size extent := by
  rw [pos_vert, size_eq_radixProd]
  exact radixSum_self _ _

/-- The top vertex is in the box. -/
theorem inBox_top {K : Usize} (extent : Array Usize K) : InBox extent (vert extent) :=
  fun _ => le_rfl

/-- A vector of the box other than the top has a cell below the last. -/
theorem pos_succ_lt_of_ne_top {K : Usize} {extent : Array Usize K} {x : Fin K.val → ℕ}
    (hx : InBox extent x) (hne : x ≠ vert extent) : pos extent x + 1 < size extent := by
  have h1 := pos_lt_size hx
  have h2 := pos_top extent
  have h3 : pos extent x ≠ pos extent (vert extent) :=
    fun h => hne (pos_injOn hx (inBox_top extent) h)
  omega

/-! ## `dead_at` and `dead` -/

/-- The loop of `dead_at` scans the axes upward; the flag says whether no axis of the prefix
steps. -/
theorem table.reach.dead_at_loop_spec {K : Usize} (extent : Array Usize K)
    (marks : Slice Bool) (v : Array Usize K) (h : Admitted extent marks) :
    table.reach.dead_at_loop extent marks v true 0#usize ⦃ r =>
      (r = true ↔ ∀ i : Fin K.val, ¬ (denote extent marks).legal (up (vert v) {i})) ⦄ := by
  unfold table.reach.dead_at_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => K.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ K.val ∧
      (st.1 = true ↔ ∀ i : Fin K.val, i.val < st.2.val →
        ¬ (denote extent marks).legal (up (vert v) {i})))
    (post := fun r =>
      (r = true ↔ ∀ i : Fin K.val, ¬ (denote extent marks).legal (up (vert v) {i})))
    (body := fun (stuck1, i1) => table.reach.dead_at_loop.body extent marks v stuck1 i1)
    (x := (true, 0#usize))
  · rintro ⟨stuck, i⟩ ⟨hi, hw⟩
    simp only at hi hw
    unfold table.reach.dead_at_loop.body
    dsimp only
    by_cases hik : i < K
    · rw [if_pos hik]
      have hik' : i.val < K.val := hik
      by_cases hs : stuck = true
      · rw [if_pos hs]
        have hK := h.1
        step as ⟨m, hm⟩
        have hm' : m.val = 2 ^ i.val := by rw [hm, if_pos (by omega)]
        have hax : axes K m = {⟨i.val, hik'⟩} := axes_single hm'
        have hlt : m.val < 2 ^ K.val := by
          rw [hm']
          exact Nat.pow_lt_pow_right (by norm_num) hik'
        apply WP.spec_bind (table.above_at_spec extent marks v m h)
        intro b hb
        rw [hax] at hb
        apply WP.spec_bind (Pₘ := fun stuck1 => stuck1 = !b)
        · cases b <;> simp
        · intro stuck1 hst
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hst]
          have hpre := hw.mp hs
          constructor
          · intro hnb j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show j.val < i.val + 1 by omega) with hj | hj
            · exact hpre j hj
            · obtain rfl : j = ⟨i.val, hik'⟩ := Fin.ext hj
              intro hl
              have := hb.mpr ⟨hlt, hl⟩
              simp [this] at hnb
          · intro hall
            have hbf : b = false := by
              cases b
              · rfl
              · exact absurd (hb.mp rfl).2 (hall ⟨i.val, hik'⟩ (show i.val < i2.val by omega))
            simp [hbf]
      · rw [if_neg hs]
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        intro hall
        exact hs (hw.mpr fun j _ => hall j)
    · rw [if_neg hik]
      have hiK : i.val = K.val := by
        have : ¬ i.val < K.val := hik
        omega
      simp only [WP.spec_ok]
      rw [hw]
      exact ⟨fun h j => h j (by omega), fun h j _ => h j⟩
  · simp

/-- On admitted inputs, `dead_at v` decides whether no axis steps from `v`. -/
@[step]
theorem table.reach.dead_at_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (v : Array Usize K) (h : Admitted extent marks) :
    table.reach.dead_at extent marks v ⦃ r =>
      (r = true ↔ ∀ i : Fin K.val, ¬ (denote extent marks).legal (up (vert v) {i})) ⦄ := by
  unfold table.reach.dead_at
  exact table.reach.dead_at_loop_spec extent marks v h

/-- `dead` is total. `Ok b`: admitted inputs, `v` in the box, and `b = true ↔ Dead`. `Err`:
the inputs are not admitted or `v` is outside the box. -/
@[step]
theorem table.reach.dead_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (v : Array Usize K) :
    table.reach.dead extent marks v ⦃ r => match r with
      | .Ok b => Admitted extent marks ∧ InBox extent (vert v) ∧
          (b = true ↔ Dead (denote extent marks) (vert v))
      | .Err _ => ¬ Admitted extent marks ∨ ¬ InBox extent (vert v) ⦄ := by
  unfold table.reach.dead
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step
    simp only [cf_post]
    step as ⟨b, hb⟩
    split_ifs with hb'
    · apply WP.spec_bind (table.reach.dead_at_spec extent marks v hadm)
      intro b1 hb1
      simp only [WP.spec_ok]
      exact ⟨hadm, hb.mp hb', by rw [hb1, dead_iff]⟩
    · simp only [WP.spec_ok]
      exact Or.inr fun h => hb' (hb.mpr h)
  · step*

/-! ## `first_dead` -/

/-- Cell `j` as `first_dead` tests it: true in `seen`, not the last index, its vertex dead. -/
def DeadCell {K : Usize} (extent : Array Usize K) (marks seen : Slice Bool) (j : ℕ) : Prop :=
  seen.val[j]! = true ∧ j + 1 < seen.val.length ∧
    ∀ i : Fin K.val, ¬ (denote extent marks).legal (up (digitsOf extent j) {i})

/-- What `first_dead` returns: the least `DeadCell`, or `none` when there is none. -/
def FirstDeadPost {K : Usize} (extent : Array Usize K) (marks seen : Slice Bool)
    (o : Option Usize) : Prop :=
  match o with
  | some c => c.val < seen.val.length ∧ DeadCell extent marks seen c.val ∧
      ∀ j < c.val, ¬ DeadCell extent marks seen j
  | none => ∀ j < seen.val.length, ¬ DeadCell extent marks seen j

/-- The loop of `first_dead` scans the cells upward and stops after the first `DeadCell`. -/
theorem table.reach.first_dead_loop_spec {K : Usize} (extent : Array Usize K)
    (marks seen : Slice Bool) (h : Admitted extent marks) :
    table.reach.first_dead_loop extent marks seen none false 0#usize ⦃ o =>
      FirstDeadPost extent marks seen o ⦄ := by
  unfold table.reach.first_dead_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Option Usize × Bool × Usize) => seen.val.length - st.2.2.val)
    (inv := fun (st : Option Usize × Bool × Usize) => st.2.2.val ≤ seen.val.length ∧
      (st.2.1 = false → st.1 = none ∧ ∀ j < st.2.2.val, ¬ DeadCell extent marks seen j) ∧
      (st.2.1 = true → ∃ w : Usize, st.1 = some w ∧ w.val + 1 = st.2.2.val ∧
        FirstDeadPost extent marks seen (some w)))
    (post := fun o => FirstDeadPost extent marks seen o)
    (body := fun (found1, stop1, c1) =>
      table.reach.first_dead_loop.body extent marks seen found1 stop1 c1)
    (x := (none, false, 0#usize))
  · rintro ⟨found, stop, c⟩ ⟨hc, hf, ht⟩
    simp only at hc hf ht
    unfold table.reach.first_dead_loop.body
    dsimp only
    by_cases hcl : c < seen.len
    · rw [if_pos hcl]
      have hcl' : c.val < seen.val.length := (lt_len_iff seen c).mp hcl
      by_cases hs : stop = true
      · rw [if_pos hs]
        obtain ⟨w, rfl, _, hw⟩ := ht hs
        simpa using hw
      · rw [if_neg hs]
        obtain ⟨rfl, hpre⟩ := hf (by simpa using hs)
        step as ⟨b, hb⟩
        have hb' : b = seen.val[c.val]! := by rw [hb, getElem!_pos seen.val c.val hcl']
        apply WP.spec_bind (Pₘ := fun (p : Option Usize × Bool) =>
          (p.2 = true → p.1 = some c ∧ DeadCell extent marks seen c.val) ∧
          (p.2 = false → p.1 = none ∧ ¬ DeadCell extent marks seen c.val))
        · by_cases hbt : b = true
          · rw [if_pos hbt]
            step as ⟨i1, hi1⟩
            by_cases hi1l : i1 < seen.len
            · rw [if_pos hi1l]
              have hi1l' : c.val + 1 < seen.val.length := by
                rw [← hi1]
                exact (lt_len_iff seen i1).mp hi1l
              step as ⟨a, ha1, ha2⟩
              apply WP.spec_bind (table.reach.dead_at_spec extent marks a h)
              intro b1 hb1
              rw [ha1] at hb1
              cases b1
              · simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, WP.spec_ok]
                refine ⟨fun h => absurd h (by simp), fun _ => ⟨trivial, ?_⟩⟩
                rintro ⟨_, _, hd⟩
                exact absurd (hb1.mpr hd) (by simp)
              · simp only [↓reduceIte, bind_tc_ok, WP.spec_ok]
                refine ⟨fun _ => ⟨trivial, ?_, hi1l', hb1.mp rfl⟩, fun h => absurd h (by simp)⟩
                rw [← hb']
                exact hbt
            · rw [if_neg hi1l]
              simp only [WP.spec_ok]
              refine ⟨fun h => absurd h (by simp), fun _ => ⟨trivial, ?_⟩⟩
              rintro ⟨_, hlt, _⟩
              apply hi1l
              apply (lt_len_iff seen i1).mpr
              rw [hi1]
              exact hlt
          · rw [if_neg hbt]
            simp only [WP.spec_ok]
            refine ⟨fun h => absurd h (by simp), fun _ => ⟨trivial, ?_⟩⟩
            rintro ⟨hseen, _, _⟩
            exact hbt (hb'.trans hseen)
        · rintro ⟨found1, stop1⟩ ⟨hp1, hp2⟩
          simp only at hp1 hp2
          step as ⟨c1, hc1⟩
          refine ⟨by scalar_tac, fun hs' => ?_, fun hs' => ?_, by scalar_tac⟩
          · obtain ⟨hfo, hns⟩ := hp2 hs'
            refine ⟨hfo, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < c.val + 1 by scalar_tac) with hj | rfl
            · exact hpre j hj
            · exact hns
          · obtain ⟨hfo, hdc⟩ := hp1 hs'
            exact ⟨c, hfo, by scalar_tac, hcl', hdc, hpre⟩
    · rw [if_neg hcl]
      have hcl' : c.val = seen.val.length := by
        have : ¬ c.val < seen.val.length := fun h' => hcl ((lt_len_iff seen c).mpr h')
        omega
      cases stop
      · obtain ⟨rfl, hpre⟩ := hf rfl
        simp only [WP.spec_ok, FirstDeadPost]
        exact fun j hj => hpre j (by omega)
      · obtain ⟨w, rfl, _, hw⟩ := ht rfl
        simpa using hw
  · exact ⟨by simp, fun _ => ⟨rfl, fun j hj => absurd hj (by simp)⟩,
      fun h => absurd h (by simp)⟩

/-- On admitted inputs, `first_dead seen` is the least `DeadCell`, or `none`. -/
@[step]
theorem table.reach.first_dead_spec {K : Usize} (extent : Array Usize K)
    (marks seen : Slice Bool) (h : Admitted extent marks) :
    table.reach.first_dead extent marks seen ⦃ o => FirstDeadPost extent marks seen o ⦄ := by
  unfold table.reach.first_dead
  exact table.reach.first_dead_loop_spec extent marks seen h

/-! ## `deadlock` -/

/-- `deadlock` is total. On `Ok o`: the scratch buffer is the output of `reach_table`, which
answered `Ok`, and `o` is the least `DeadCell` of it. On `Err`: the inputs are not admitted
or the buffer has the wrong length. -/
@[step]
theorem table.reach.deadlock_spec {K : Usize} (extent : Array Usize K)
    (marks scratch : Slice Bool) :
    table.reach.deadlock extent marks scratch ⦃ p => match p.1 with
      | .Ok o => table.reach.reach_table extent marks scratch =
            ok (core.result.Result.Ok (), p.2) ∧
          Admitted extent marks ∧ scratch.val.length = size extent ∧
          p.2.val.length = size extent ∧ (∀ x : Fin K.val → ℕ, InBox extent x →
            (p.2.val[pos extent x]! = true ↔ Reached (denote extent marks) x)) ∧
          FirstDeadPost extent marks p.2 o
      | .Err _ => ¬ Admitted extent marks ∨ scratch.val.length ≠ size extent ⦄ := by
  unfold table.reach.deadlock
  apply WP.spec_bind (spec_with_eq (table.reach.reach_table_spec extent marks scratch))
  rintro ⟨r, scratch1⟩ ⟨hr, hrp⟩
  rcases r with ⟨⟩ | e <;> simp only at hrp
  · obtain ⟨hadm, hl, hl1, hw⟩ := hrp
    step
    simp only [p_post]
    apply WP.spec_bind (table.reach.first_dead_spec extent marks scratch1 hadm)
    intro o ho
    simp only [WP.spec_ok]
    exact ⟨hr, hadm, hl, hl1, hw, ho⟩
  · step*

/-! ## Dead vectors and deadlock against the denoted system -/

/-- `dead` decides whether no axis can step. -/
theorem dead_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (v : Array Usize K) (b : Bool)
    (h : table.reach.dead extent marks v = ok (core.result.Result.Ok b)) :
    Admitted extent marks ∧ InBox extent (vert v) ∧
      (b = true ↔ Dead (denote extent marks) (vert v)) :=
  by have := post_of_ok (table.reach.dead_spec extent marks v) h; exact this

/-- A reached vector is in the box. -/
theorem inBox_of_reached {K : Usize} {extent : Array Usize K} {marks : Slice Bool}
    {x : Fin K.val → ℕ} (hr : Reached (denote extent marks) x) : InBox extent x :=
  ((reached_iff _ x).mp hr).1.1

/-- A reached dead vector of the box other than the top is a `DeadCell` of the reach table. -/
theorem deadCell_of {K : Usize} {extent : Array Usize K} {marks seen : Slice Bool}
    (hl : seen.val.length = size extent)
    (hw : ∀ x : Fin K.val → ℕ, InBox extent x →
      (seen.val[pos extent x]! = true ↔ Reached (denote extent marks) x))
    {y : Fin K.val → ℕ} (hr : Reached (denote extent marks) y)
    (hd : Dead (denote extent marks) y) (hne : y ≠ vert extent) :
    DeadCell extent marks seen (pos extent y) := by
  have hy := inBox_of_reached hr
  refine ⟨(hw y hy).mpr hr, by rw [hl]; exact pos_succ_lt_of_ne_top hy hne, ?_⟩
  rw [digitsOf_pos hy]
  exact (dead_iff _ _).mp hd

/-- No deadlock reported: every reached dead vector is the top. -/
theorem deadlock_none {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (scratch scratch' : Slice Bool)
    (h : table.reach.deadlock extent marks scratch =
      ok (core.result.Result.Ok none, scratch')) :
    ∀ x : Fin K.val → ℕ, Reached (denote extent marks) x → Dead (denote extent marks) x →
      x = vert extent := by
  have hs := post_of_ok (table.reach.deadlock_spec extent marks scratch) h
  simp only at hs
  obtain ⟨_, _, _, hl1, hw, hnone⟩ := hs
  intro x hr hd
  by_contra hne
  have hx := inBox_of_reached hr
  exact hnone _ (by rw [hl1]; exact pos_lt_size hx) (deadCell_of hl1 hw hr hd hne)

/-- A reported deadlock is a reached dead vector other than the top, of least index. -/
theorem deadlock_some {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (scratch scratch' : Slice Bool) (c : Usize)
    (h : table.reach.deadlock extent marks scratch =
      ok (core.result.Result.Ok (some c), scratch')) :
    ∃ x : Fin K.val → ℕ, InBox extent x ∧ pos extent x = c.val ∧
      Reached (denote extent marks) x ∧ Dead (denote extent marks) x ∧ x ≠ vert extent ∧
        ∀ y : Fin K.val → ℕ, Reached (denote extent marks) y → Dead (denote extent marks) y →
          y ≠ vert extent → c.val ≤ pos extent y := by
  have hs := post_of_ok (table.reach.deadlock_spec extent marks scratch) h
  simp only at hs
  obtain ⟨_, _, _, hl1, hw, hc, ⟨hseen, hlast, hdead⟩, hmin⟩ := hs
  have hcs : c.val < size extent := hl1 ▸ hc
  have hx := digitsOf_inBox extent c.val
  have hpx := pos_digitsOf_of_lt hcs
  refine ⟨digitsOf extent c.val, hx, hpx, ?_, (dead_iff _ _).mpr hdead, ?_, ?_⟩
  · rw [← hw _ hx, hpx]
    exact hseen
  · intro htop
    have := pos_top extent
    rw [← htop, hpx] at this
    omega
  · intro y hr hd hne
    by_contra hlt
    exact hmin _ (by omega) (deadCell_of hl1 hw hr hd hne)

/-- The scratch buffer holds the reach table after a verdict. -/
theorem deadlock_scratch {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (scratch scratch' : Slice Bool) (o : Option Usize)
    (h : table.reach.deadlock extent marks scratch = ok (core.result.Result.Ok o, scratch')) :
    table.reach.reach_table extent marks scratch = ok (core.result.Result.Ok (), scratch') :=
  (post_of_ok (table.reach.deadlock_spec extent marks scratch) h).1

/-- Admitted inputs with a buffer of the right length get a verdict. -/
theorem deadlock_ok {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (scratch : Slice Bool) (ha : Admitted extent marks)
    (hl : scratch.val.length = size extent) :
    ∃ o scratch', table.reach.deadlock extent marks scratch =
      ok (core.result.Result.Ok o, scratch') := by
  obtain ⟨⟨r, scratch'⟩, h⟩ := ok_of_spec (table.reach.deadlock_spec extent marks scratch)
  have hs := post_of_ok (table.reach.deadlock_spec extent marks scratch) h
  rcases r with o | e
  · exact ⟨o, scratch', h⟩
  · simp only at hs
    rcases hs with h' | h'
    · exact absurd ha h'
    · exact absurd hl h'

/-- No panic and no divergence, on any input. -/
theorem dead_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (v : Array Usize K) : ∃ r, table.reach.dead extent marks v = ok r :=
  ok_of_spec (table.reach.dead_spec extent marks v)

/-- No panic and no divergence, on any input. -/
theorem deadlock_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (scratch : Slice Bool) : ∃ r, table.reach.deadlock extent marks scratch = ok r :=
  ok_of_spec (table.reach.deadlock_spec extent marks scratch)

end cubical

/-- info: 'cubical.add_vec_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.add_vec_singleton

/-- info: 'cubical.dead_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.dead_iff

/-- info: 'cubical.radixSum_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixSum_self

/-- info: 'cubical.pos_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pos_top

/-- info: 'cubical.inBox_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.inBox_top

/-- info: 'cubical.pos_succ_lt_of_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pos_succ_lt_of_ne_top

/-- info: 'cubical.table.reach.dead_at_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.dead_at_loop_spec

/-- info: 'cubical.table.reach.dead_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.dead_at_spec

/-- info: 'cubical.table.reach.dead_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.dead_spec

/-- info: 'cubical.table.reach.first_dead_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.first_dead_loop_spec

/-- info: 'cubical.table.reach.first_dead_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.first_dead_spec

/-- info: 'cubical.table.reach.deadlock_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.deadlock_spec

/-- info: 'cubical.dead_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.dead_spec

/-- info: 'cubical.inBox_of_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.inBox_of_reached

/-- info: 'cubical.deadCell_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.deadCell_of

/-- info: 'cubical.deadlock_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.deadlock_none

/-- info: 'cubical.deadlock_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.deadlock_some

/-- info: 'cubical.deadlock_scratch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.deadlock_scratch

/-- info: 'cubical.deadlock_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.deadlock_ok

/-- info: 'cubical.dead_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.dead_total

/-- info: 'cubical.deadlock_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.deadlock_total

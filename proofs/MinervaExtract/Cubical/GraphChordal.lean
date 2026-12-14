import Cubical.GraphPair

/-! # The chordality check in the extracted kernel

A total Hoare triple for the generated `table.chordal` (and its loop), and
`chordal_sound`.

What the Rust checks: for every cell `c` below the number of vertices, the vertex `digits c`
is either illegal or `eliminate` succeeds on its pair graph. On success `eliminate_spec` gives
a perfect elimination order of the graph, which is the pair graph of the system seen from that
vertex (`graph_at_spec`), so `chordalAt_of_elimination` makes it chordal. Every legal
vector of the denoted system lies in the box, so it is the vertex of its own cell. The check
is sound only: the triple says nothing on `false`. No input reaches a `fail` branch: the
counter stays below the number of vertices, which fits `usize`. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-- A perfect elimination order of a graph that is the pair graph of `T` makes the pair graph of
`T` chordal. -/
theorem chordalAt_of_perfectOrder {K : Usize} (T : VSys (Fin K.val))
    (adj : Array (Array Bool K) K)
    (hadj : ∀ i j : Fin K.val, ((adj.val[i.val]!).val[j.val]! = true ↔ PairAdj T i j))
    (hp : PerfectOrder adj) : ChordalAt T := by
  obtain ⟨rank, hinj, hpeo⟩ := hp
  refine chordalAt_of_elimination T rank hinj fun v a b hva hvb hra hrb hab => ?_
  rw [← hadj]
  exact hpeo v a b ((hadj v a).mpr hva) ((hadj v b).mpr hvb) hra hrb hab

/-- What `chordal` has checked before cell `n`: every legal vertex of a cell below `n` has a
chordal pair graph. -/
def ChordalBelow {K : Usize} (extent : Array Usize K) (marks : Slice Bool) (n : ℕ) : Prop :=
  ∀ c < n, (denote extent marks).legal (digitsOf extent c) →
    ChordalAt ((denote extent marks).shift (digitsOf extent c))

/-- Checking every cell of the box checks every legal vector. -/
theorem chordal_of_chordalBelow {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (h : ChordalBelow extent marks (size extent)) : Chordal (denote extent marks) := by
  intro x hx
  have hin : InBox extent x := hx.1
  have hc := h (pos extent x) (pos_lt_size hin)
  rw [digitsOf_pos hin] at hc
  exact hc hx

/-- The loop of `chordal` scans the cells upward and stops at the first legal vertex whose
pair graph `eliminate` refuses. -/
theorem table.chordal_loop_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (h : Admitted extent marks) (n : Usize) (hn : n.val = size extent) :
    table.chordal_loop extent marks n true 0#usize ⦃ r =>
      r = true → ChordalBelow extent marks (size extent) ⦄ := by
  unfold table.chordal_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => n.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ n.val ∧
      (st.1 = true → ChordalBelow extent marks st.2.val))
    (post := fun r => r = true → ChordalBelow extent marks (size extent))
    (body := fun (holds1, c1) => table.chordal_loop.body extent marks n holds1 c1)
    (x := (true, 0#usize))
  · rintro ⟨holds, c⟩ ⟨hc, hw⟩
    simp only at hc hw
    unfold table.chordal_loop.body
    dsimp only
    split_ifs with hcn hh
    · step*
      rw [x_post1] at b_post
      apply WP.spec_bind (Pₘ := fun holds1 => holds1 = true →
        (denote extent marks).legal (digitsOf extent c.val) →
          ChordalAt ((denote extent marks).shift (digitsOf extent c.val)))
      · split_ifs with hb
        · step* +splitIte
          intro _ _
          rw [← x_post1]
          exact chordalAt_of_perfectOrder _ a a_post (b1_post ‹_›)
        · simp only [WP.spec_ok]
          exact fun _ hl => absurd (b_post.mpr hl) hb
      · intro holds1 hh1
        step as ⟨c1, hc1⟩
        refine ⟨by scalar_tac, fun ht c' hc' hl => ?_, by scalar_tac⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show c' < c.val + 1 by omega) with hlt | rfl
        · exact hw hh c' hlt hl
        · exact hh1 ht hl
    · simp
    · have hcn' : c.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [← hn, ← hcn']
      exact hw
  · exact ⟨by simp, fun _ c hc => absurd hc (by simp)⟩

/-- `chordal` answers exactly on admitted inputs, and `true` certifies chordal pair graphs at
every legal vector of the denoted system (soundness only). -/
@[step]
theorem table.chordal_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool) :
    table.chordal extent marks ⦃ r => match r with
      | .Ok b => Admitted extent marks ∧ (b = true → Chordal (denote extent marks))
      | .Err _ => ¬ Admitted extent marks ⦄ := by
  unfold table.chordal
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step*
    rename_i hcf
    obtain rfl : n = val := by
      rw [cf_post] at hcf
      simpa using hcf
    apply WP.spec_bind (table.chordal_loop_spec extent marks hadm n hn)
    intro holds hholds
    simp only [WP.spec_ok]
    exact ⟨hadm, fun ht => chordal_of_chordalBelow extent marks (hholds ht)⟩
  · step*

/-- `chordal` certifies chordal pair graphs at every legal vector. -/
theorem chordal_sound {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (h : table.chordal extent marks = ok (core.result.Result.Ok true)) :
    Chordal (denote extent marks) :=
  (post_of_ok (table.chordal_spec extent marks) h).2 rfl

end cubical

/-- info: 'cubical.chordalAt_of_perfectOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.chordalAt_of_perfectOrder

/-- info: 'cubical.chordal_of_chordalBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.chordal_of_chordalBelow

/-- info: 'cubical.table.chordal_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.chordal_loop_spec

/-- info: 'cubical.table.chordal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.chordal_spec

/-- info: 'cubical.chordal_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.chordal_sound

import Cubical.GraphPair

/-! # The diamond check in the extracted kernel

Total Hoare triples for the generated `table.joined`, `table.common_edge`,
`table.diamond_free_from`, `table.diamond_free_graph` and `table.diamond_free` (with their
loops), and `diamond_free_spec`.

What the Rust enumerates, on a graph read row by row: `diamond_free_graph` scans every `a`;
`diamond_free_from a` every `b ≠ a` with `adj[a][b]` false; `common_edge a b` every `c` with
`adj[a][c]` and `adj[b][c]`; `joined a b c` every `d` with `adj[a][d]`, `adj[b][d]` and
`adj[c][d]`. A quadruple found is a diamond: `a ≠ b`, the five edges `ac`, `bc`, `ad`, `bd`,
`cd` read in exactly the orientation of `DiamondFreeAt`, and no edge `ab`. On the pair graph
these entries are `PairAdj` (`graph_at_spec`), so the graph check is `DiamondFreeAt` of the
system seen from the vertex (`diamondFreeGraph_iff`), and the scan over the cells is
`DiamondFree` (`diamondFree_iff_below`), in both directions. No input reaches a `fail`
branch: `joined` and `common_edge` test their indices against `K` before reading, and
`diamond_free_from` reads row `a` only while its flag, which starts as `a < K`, is up. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-! ## Predicates on a graph read row by row -/

/-- Some `d` is adjacent to `a`, `b` and `c` (rows `a`, `b`, `c`), all in range. -/
def Joined {K : Usize} (adj : Array (Array Bool K) K) (a b c : ℕ) : Prop :=
  a < K.val ∧ b < K.val ∧ c < K.val ∧ ∃ d < K.val,
    (adj.val[a]!).val[d]! = true ∧ (adj.val[b]!).val[d]! = true ∧ (adj.val[c]!).val[d]! = true

/-- Some common neighbour `c` of `a` and `b` (rows `a`, `b`) is joined with `a` and `b`. -/
def CommonEdge {K : Usize} (adj : Array (Array Bool K) K) (a b : ℕ) : Prop :=
  a < K.val ∧ b < K.val ∧ ∃ c < K.val,
    (adj.val[a]!).val[c]! = true ∧ (adj.val[b]!).val[c]! = true ∧ Joined adj a b c

/-- `a` is in range and no non-neighbour `b ≠ a` of `a` closes a diamond with it. -/
def DiamondFreeFrom {K : Usize} (adj : Array (Array Bool K) K) (a : ℕ) : Prop :=
  a < K.val ∧ ∀ b < K.val, b ≠ a → (adj.val[a]!).val[b]! = false → ¬ CommonEdge adj a b

/-- No vertex closes a diamond with a non-neighbour. -/
def DiamondFreeGraph {K : Usize} (adj : Array (Array Bool K) K) : Prop :=
  ∀ a < K.val, DiamondFreeFrom adj a

/-! ## `joined` -/

/-- The loop of `joined` scans `d` upward and stops after the first common neighbour. -/
theorem table.joined_loop_spec {K : Usize} (adj : Array (Array Bool K) K) (a b c : Usize) :
    table.joined_loop adj a b c false 0#usize ⦃ r =>
      (r = true ↔ Joined adj a.val b.val c.val) ⦄ := by
  unfold table.joined_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => K.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ K.val ∧
      (st.1 = true ↔ a.val < K.val ∧ b.val < K.val ∧ c.val < K.val ∧ ∃ d < st.2.val,
        (adj.val[a.val]!).val[d]! = true ∧ (adj.val[b.val]!).val[d]! = true ∧
          (adj.val[c.val]!).val[d]! = true))
    (post := fun r => (r = true ↔ Joined adj a.val b.val c.val))
    (body := fun (found1, d1) => table.joined_loop.body adj a b c found1 d1)
    (x := (false, 0#usize))
  · rintro ⟨found, d⟩ ⟨hd, hw⟩
    simp only at hd hw
    unfold table.joined_loop.body
    dsimp only
    by_cases hdk : d < K
    · rw [if_pos hdk]
      by_cases hf : found = true
      · rw [if_pos hf]
        simp only [WP.spec_ok, true_iff]
        obtain ⟨ha, hb, hc, d', hd', h⟩ := hw.mp hf
        exact ⟨ha, hb, hc, d', by scalar_tac, h⟩
      rw [if_neg hf]
      have hdK : d.val < K.val := by scalar_tac
      apply WP.spec_bind (Pₘ := fun found1 => (found1 = true ↔ a.val < K.val ∧ b.val < K.val ∧
        c.val < K.val ∧ (adj.val[a.val]!).val[d.val]! = true ∧
          (adj.val[b.val]!).val[d.val]! = true ∧ (adj.val[c.val]!).val[d.val]! = true))
      · split_ifs with ha hb hc
        · have ha' : a.val < K.val := by scalar_tac
          have hb' : b.val < K.val := by scalar_tac
          have hc' : c.val < K.val := by scalar_tac
          step* +splitIte
          all_goals simp only [elim.getElem_eq_bang] at *
          all_goals grind
        · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
          rintro ⟨-, -, h, -⟩
          exact hc (by scalar_tac)
        · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
          rintro ⟨-, h, -⟩
          exact hb (by scalar_tac)
        · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
          rintro ⟨h, -⟩
          exact ha (by scalar_tac)
      · intro found1 hf1
        step as ⟨d1, hd1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hf1]
        have hnone : ¬ (a.val < K.val ∧ b.val < K.val ∧ c.val < K.val ∧ ∃ d' < d.val,
            (adj.val[a.val]!).val[d']! = true ∧ (adj.val[b.val]!).val[d']! = true ∧
              (adj.val[c.val]!).val[d']! = true) := fun h => hf (hw.mpr h)
        constructor
        · rintro ⟨ha, hb, hc, h⟩
          exact ⟨ha, hb, hc, d.val, by omega, h⟩
        · rintro ⟨ha, hb, hc, d', hd', h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show d' < d.val + 1 by omega) with hlt | rfl
          · exact absurd ⟨ha, hb, hc, d', hlt, h⟩ hnone
          · exact ⟨ha, hb, hc, h⟩
    · rw [if_neg hdk]
      have hdK : d.val = K.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hw, Joined, hdK]
  · refine ⟨by simp, ?_⟩
    simp

/-- `joined adj a b c`: `a`, `b`, `c` are in range and some `d` is adjacent to all three
(rows `a`, `b`, `c`). -/
@[step]
theorem table.joined_spec {K : Usize} (adj : Array (Array Bool K) K) (a b c : Usize) :
    table.joined adj a b c ⦃ r => (r = true ↔ Joined adj a.val b.val c.val) ⦄ := by
  unfold table.joined
  exact table.joined_loop_spec adj a b c

/-! ## `common_edge` -/

/-- The loop of `common_edge` scans `c` upward and stops after the first common neighbour
joined with `a` and `b`. -/
theorem table.common_edge_loop_spec {K : Usize} (adj : Array (Array Bool K) K) (a b : Usize) :
    table.common_edge_loop adj a b false 0#usize ⦃ r =>
      (r = true ↔ CommonEdge adj a.val b.val) ⦄ := by
  unfold table.common_edge_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => K.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ K.val ∧
      (st.1 = true ↔ a.val < K.val ∧ b.val < K.val ∧ ∃ c < st.2.val,
        (adj.val[a.val]!).val[c]! = true ∧ (adj.val[b.val]!).val[c]! = true ∧
          Joined adj a.val b.val c))
    (post := fun r => (r = true ↔ CommonEdge adj a.val b.val))
    (body := fun (found1, c1) => table.common_edge_loop.body adj a b found1 c1)
    (x := (false, 0#usize))
  · rintro ⟨found, c⟩ ⟨hc, hw⟩
    simp only at hc hw
    unfold table.common_edge_loop.body
    dsimp only
    by_cases hck : c < K
    · rw [if_pos hck]
      by_cases hf : found = true
      · rw [if_pos hf]
        simp only [WP.spec_ok, true_iff]
        obtain ⟨ha, hb, c', hc', h⟩ := hw.mp hf
        exact ⟨ha, hb, c', by scalar_tac, h⟩
      rw [if_neg hf]
      have hcK : c.val < K.val := by scalar_tac
      apply WP.spec_bind (Pₘ := fun found1 => (found1 = true ↔ a.val < K.val ∧ b.val < K.val ∧
        (adj.val[a.val]!).val[c.val]! = true ∧ (adj.val[b.val]!).val[c.val]! = true ∧
          Joined adj a.val b.val c.val))
      · split_ifs with ha hb
        · have ha' : a.val < K.val := by scalar_tac
          have hb' : b.val < K.val := by scalar_tac
          step* +splitIte
          all_goals simp only [elim.getElem_eq_bang] at *
          all_goals grind
        · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
          rintro ⟨-, h, -⟩
          exact hb (by scalar_tac)
        · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
          rintro ⟨h, -⟩
          exact ha (by scalar_tac)
      · intro found1 hf1
        step as ⟨c1, hc1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hf1]
        have hnone : ¬ (a.val < K.val ∧ b.val < K.val ∧ ∃ c' < c.val,
            (adj.val[a.val]!).val[c']! = true ∧ (adj.val[b.val]!).val[c']! = true ∧
              Joined adj a.val b.val c') := fun h => hf (hw.mpr h)
        constructor
        · rintro ⟨ha, hb, h⟩
          exact ⟨ha, hb, c.val, by omega, h⟩
        · rintro ⟨ha, hb, c', hc', h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show c' < c.val + 1 by omega) with hlt | rfl
          · exact absurd ⟨ha, hb, c', hlt, h⟩ hnone
          · exact ⟨ha, hb, h⟩
    · rw [if_neg hck]
      have hcK : c.val = K.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hw, CommonEdge, hcK]
  · refine ⟨by simp, ?_⟩
    simp

/-- `common_edge adj a b`: `a`, `b` are in range and some common neighbour `c` of `a` and `b`
(rows `a`, `b`) is joined with them. -/
@[step]
theorem table.common_edge_spec {K : Usize} (adj : Array (Array Bool K) K) (a b : Usize) :
    table.common_edge adj a b ⦃ r => (r = true ↔ CommonEdge adj a.val b.val) ⦄ := by
  unfold table.common_edge
  exact table.common_edge_loop_spec adj a b

/-! ## `diamond_free_from` -/

/-- The loop of `diamond_free_from` scans `b` upward while its flag is up; the flag starts as
`a < K`. -/
theorem table.diamond_free_from_loop_spec {K : Usize} (adj : Array (Array Bool K) K)
    (a : Usize) (holds : Bool) (hholds : holds = true ↔ a.val < K.val) :
    table.diamond_free_from_loop adj a holds 0#usize ⦃ r =>
      (r = true ↔ DiamondFreeFrom adj a.val) ⦄ := by
  unfold table.diamond_free_from_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => K.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ K.val ∧
      (st.1 = true ↔ a.val < K.val ∧ ∀ b < st.2.val, b ≠ a.val →
        (adj.val[a.val]!).val[b]! = false → ¬ CommonEdge adj a.val b))
    (post := fun r => (r = true ↔ DiamondFreeFrom adj a.val))
    (body := fun (holds1, b1) => table.diamond_free_from_loop.body adj a holds1 b1)
    (x := (holds, 0#usize))
  · rintro ⟨holds, b⟩ ⟨hb, hw⟩
    simp only at hb hw
    unfold table.diamond_free_from_loop.body
    dsimp only
    by_cases hbk : b < K
    · rw [if_pos hbk]
      have hbK : b.val < K.val := by scalar_tac
      by_cases hh : holds = true
      · rw [if_pos hh]
        obtain ⟨ha, hpre⟩ := hw.mp hh
        apply WP.spec_bind (Pₘ := fun holds1 => (holds1 = true ↔ (b.val ≠ a.val →
          (adj.val[a.val]!).val[b.val]! = false → ¬ CommonEdge adj a.val b.val)))
        · split_ifs with hba
          · have hba' : b.val ≠ a.val := by simp at hba; scalar_tac
            step* +splitIte
            all_goals simp only [elim.getElem_eq_bang] at *
            all_goals grind
          · have hba' : b.val = a.val := by simp at hba; scalar_tac
            simp [hba']
        · intro holds1 hh1
          step as ⟨b1, hb1⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hh1]
          constructor
          · intro h
            refine ⟨ha, fun b' hb' => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show b' < b.val + 1 by omega) with hlt | rfl
            · exact hpre b' hlt
            · exact h
          · rintro ⟨-, h⟩
            exact h b.val (by omega)
      · rw [if_neg hh]
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨ha, h⟩
        exact hh (hw.mpr ⟨ha, fun b' hb' => h b' (by omega)⟩)
    · rw [if_neg hbk]
      have hbK : b.val = K.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hw, DiamondFreeFrom, hbK]
  · refine ⟨by simp, ?_⟩
    rw [hholds]
    simp

/-- `diamond_free_from adj a`: `a` is in range and no non-neighbour `b ≠ a` of `a` (row `a`)
closes a diamond with it. -/
@[step]
theorem table.diamond_free_from_spec {K : Usize} (adj : Array (Array Bool K) K) (a : Usize) :
    table.diamond_free_from adj a ⦃ r => (r = true ↔ DiamondFreeFrom adj a.val) ⦄ := by
  unfold table.diamond_free_from
  apply table.diamond_free_from_loop_spec
  simp only [decide_eq_true_eq]
  constructor <;> intro h <;> scalar_tac

/-! ## `diamond_free_graph` -/

/-- The loop of `diamond_free_graph` scans `a` upward and stops at the first vertex that
closes a diamond. -/
theorem table.diamond_free_graph_loop_spec {K : Usize} (adj : Array (Array Bool K) K) :
    table.diamond_free_graph_loop adj true 0#usize ⦃ r =>
      (r = true ↔ DiamondFreeGraph adj) ⦄ := by
  unfold table.diamond_free_graph_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => K.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ K.val ∧
      (st.1 = true ↔ ∀ a < st.2.val, DiamondFreeFrom adj a))
    (post := fun r => (r = true ↔ DiamondFreeGraph adj))
    (body := fun (holds1, a1) => table.diamond_free_graph_loop.body adj holds1 a1)
    (x := (true, 0#usize))
  · rintro ⟨holds, a⟩ ⟨ha, hw⟩
    simp only at ha hw
    unfold table.diamond_free_graph_loop.body
    dsimp only
    by_cases hak : a < K
    · rw [if_pos hak]
      by_cases hh : holds = true
      · rw [if_pos hh]
        have hpre := hw.mp hh
        step as ⟨b, b_post⟩
        apply WP.spec_bind (Pₘ := fun holds1 => (holds1 = true ↔ DiamondFreeFrom adj a.val))
        · split_ifs with hb
          · simp only [WP.spec_ok, true_iff]
            exact b_post.mp hb
          · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
            exact fun h => hb (b_post.mpr h)
        · intro holds1 hh1
          step as ⟨a1, ha1⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hh1]
          constructor
          · intro h a' ha'
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show a' < a.val + 1 by omega) with hlt | rfl
            · exact hpre a' hlt
            · exact h
          · intro h
            exact h a.val (by omega)
      · rw [if_neg hh]
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        intro h
        exact hh (hw.mpr fun a' ha' => h a' (by omega))
    · rw [if_neg hak]
      have haK : a.val = K.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hw, DiamondFreeGraph, haK]
  · refine ⟨by simp, ?_⟩
    simp

/-- `diamond_free_graph adj`: no vertex closes a diamond with a non-neighbour. -/
@[step]
theorem table.diamond_free_graph_spec {K : Usize} (adj : Array (Array Bool K) K) :
    table.diamond_free_graph adj ⦃ r => (r = true ↔ DiamondFreeGraph adj) ⦄ := by
  unfold table.diamond_free_graph
  exact table.diamond_free_graph_loop_spec adj

/-! ## Diamonds in the pair graph -/

/-- On a graph that is the pair graph of `T`, the graph check is `DiamondFreeAt T`. -/
theorem diamondFreeGraph_iff {K : Usize} (T : VSys (Fin K.val))
    (adj : Array (Array Bool K) K)
    (hadj : ∀ i j : Fin K.val, ((adj.val[i.val]!).val[j.val]! = true ↔ PairAdj T i j)) :
    DiamondFreeGraph adj ↔ DiamondFreeAt T := by
  constructor
  · intro hG a b c d hab hac had hbc hbd hcd
    by_contra hnab
    have hab' : (adj.val[a.val]!).val[b.val]! = false := by
      cases hx : (adj.val[a.val]!).val[b.val]!
      · rfl
      · exact absurd ((hadj a b).mp hx) hnab
    exact (hG a.val a.isLt).2 b.val b.isLt (fun e => hab (Fin.ext e.symm)) hab'
      ⟨a.isLt, b.isLt, c.val, c.isLt, (hadj a c).mpr hac, (hadj b c).mpr hbc,
        a.isLt, b.isLt, c.isLt, d.val, d.isLt, (hadj a d).mpr had, (hadj b d).mpr hbd,
        (hadj c d).mpr hcd⟩
  · intro hD a ha
    refine ⟨ha, fun b hb hba hab hce => ?_⟩
    obtain ⟨-, -, c, hc, hac, hbc, -, -, -, d, hd, had, hbd, hcd⟩ := hce
    have h := hD ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ (fun e => hba (Fin.mk.inj_iff.mp e).symm)
      ((hadj ⟨a, ha⟩ ⟨c, hc⟩).mp hac) ((hadj ⟨a, ha⟩ ⟨d, hd⟩).mp had)
      ((hadj ⟨b, hb⟩ ⟨c, hc⟩).mp hbc) ((hadj ⟨b, hb⟩ ⟨d, hd⟩).mp hbd)
      ((hadj ⟨c, hc⟩ ⟨d, hd⟩).mp hcd)
    have hab' := (hadj ⟨a, ha⟩ ⟨b, hb⟩).mpr h
    exact absurd (hab.symm.trans hab') (by simp)

/-- What `diamond_free` has checked before cell `n`: every legal vertex of a cell below `n` has
a diamond-free pair graph. -/
def DiamondFreeBelow {K : Usize} (extent : Array Usize K) (marks : Slice Bool) (n : ℕ) :
    Prop :=
  ∀ c < n, (denote extent marks).legal (digitsOf extent c) →
    DiamondFreeAt ((denote extent marks).shift (digitsOf extent c))

/-- Checking every cell of the box is checking every legal vector. -/
theorem diamondFree_iff_below {K : Usize} (extent : Array Usize K) (marks : Slice Bool) :
    DiamondFree (denote extent marks) ↔ DiamondFreeBelow extent marks (size extent) := by
  constructor
  · intro h c _ hl
    exact h _ hl
  · intro h x hx
    have hin : InBox extent x := hx.1
    have hc := h (pos extent x) (pos_lt_size hin)
    rw [digitsOf_pos hin] at hc
    exact hc hx

/-! ## `diamond_free` -/

/-- The loop of `diamond_free` scans the cells upward and stops at the first legal vertex
whose pair graph has a diamond. -/
theorem table.diamond_free_loop_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (h : Admitted extent marks) (n : Usize) (hn : n.val = size extent) :
    table.diamond_free_loop extent marks n true 0#usize ⦃ r =>
      (r = true ↔ DiamondFreeBelow extent marks (size extent)) ⦄ := by
  unfold table.diamond_free_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => n.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ n.val ∧
      (st.1 = true ↔ DiamondFreeBelow extent marks st.2.val))
    (post := fun r => (r = true ↔ DiamondFreeBelow extent marks (size extent)))
    (body := fun (holds1, c1) => table.diamond_free_loop.body extent marks n holds1 c1)
    (x := (true, 0#usize))
  · rintro ⟨holds, c⟩ ⟨hc, hw⟩
    simp only at hc hw
    unfold table.diamond_free_loop.body
    dsimp only
    by_cases hcn : c < n
    · rw [if_pos hcn]
      by_cases hh : holds = true
      · rw [if_pos hh]
        have hpre := hw.mp hh
        step*
        rw [x_post1] at b_post
        apply WP.spec_bind (Pₘ := fun holds1 => (holds1 = true ↔
          ((denote extent marks).legal (digitsOf extent c.val) →
            DiamondFreeAt ((denote extent marks).shift (digitsOf extent c.val)))))
        · split_ifs with hb
          · step* +splitIte
            · rw [x_post1] at a_post
              simp only [true_iff]
              exact fun _ => (diamondFreeGraph_iff _ a a_post).mp (b1_post.mp ‹_›)
            · rw [x_post1] at a_post
              simp only [Bool.false_eq_true, false_iff]
              exact fun h' => ‹¬b1 = true›
                (b1_post.mpr ((diamondFreeGraph_iff _ a a_post).mpr (h' (b_post.mp hb))))
          · simp only [WP.spec_ok, true_iff]
            exact fun hl => absurd (b_post.mpr hl) hb
        · intro holds1 hh1
          step as ⟨c1, hc1⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hh1]
          constructor
          · intro h' c' hc' hl
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show c' < c.val + 1 by omega) with hlt | rfl
            · exact hpre c' hlt hl
            · exact h' hl
          · intro h'
            exact h' c.val (by omega)
      · rw [if_neg hh]
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        intro h'
        exact hh (hw.mpr fun c' hc' => h' c' (by omega))
    · rw [if_neg hcn]
      have hcn' : c.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hw, hcn', hn]
  · refine ⟨by simp, ?_⟩
    simp [DiamondFreeBelow]

/-- `diamond_free` answers exactly on admitted inputs, and then decides whether the denoted
system is diamond-free. -/
@[step]
theorem table.diamond_free_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool) :
    table.diamond_free extent marks ⦃ r => match r with
      | .Ok b => Admitted extent marks ∧ (b = true ↔ DiamondFree (denote extent marks))
      | .Err _ => ¬ Admitted extent marks ⦄ := by
  unfold table.diamond_free
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step*
    rename_i hcf
    obtain rfl : n = val := by
      rw [cf_post] at hcf
      simpa using hcf
    apply WP.spec_bind (table.diamond_free_loop_spec extent marks hadm n hn)
    intro holds hholds
    simp only [WP.spec_ok]
    exact ⟨hadm, hholds.trans (diamondFree_iff_below extent marks).symm⟩
  · step*

/-- `diamond_free` decides the absence of diamonds. -/
theorem diamond_free_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (b : Bool) (h : table.diamond_free extent marks = ok (core.result.Result.Ok b)) :
    b = true ↔ DiamondFree (denote extent marks) :=
  (post_of_ok (table.diamond_free_spec extent marks) h).2

end cubical

/-- info: 'cubical.table.joined_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.joined_loop_spec

/-- info: 'cubical.table.joined_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.joined_spec

/-- info: 'cubical.table.common_edge_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.common_edge_loop_spec

/-- info: 'cubical.table.common_edge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.common_edge_spec

/-- info: 'cubical.table.diamond_free_from_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.diamond_free_from_loop_spec

/-- info: 'cubical.table.diamond_free_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.diamond_free_from_spec

/-- info: 'cubical.table.diamond_free_graph_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.diamond_free_graph_loop_spec

/-- info: 'cubical.table.diamond_free_graph_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.diamond_free_graph_spec

/-- info: 'cubical.diamondFreeGraph_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.diamondFreeGraph_iff

/-- info: 'cubical.diamondFree_iff_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.diamondFree_iff_below

/-- info: 'cubical.table.diamond_free_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.diamond_free_loop_spec

/-- info: 'cubical.table.diamond_free_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.diamond_free_spec

/-- info: 'cubical.diamond_free_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.diamond_free_spec

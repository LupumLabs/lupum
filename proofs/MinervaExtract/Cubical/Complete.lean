import Cubical.Certified
import Minerva.Process.Cubes.Dirac

/-! # The chordality check is complete

`eliminate_complete`, `eliminate_iff`, `chordal_spec`, `certified_table_false_iff`: the checks
decide, and a verdict `Ok false` of `certified_table` refutes a hypothesis.

`eliminate`: Dirac's theorem (`exists_simplicial` in `Minerva.Process.Cubes.Dirac`) on the
remaining vertices gives a remaining simplicial vertex in every round (`hasSimplicial_of_chords`),
so `pick` never answers `none` while a vertex remains, each of the `K` rounds removes one, and
the loop ends with `true` (`eliminate_loop_complete`). With `chord_of_elimination` this
decides perfect elimination orders. `chordal`: on `false` the loop stops at a legal vertex whose
pair graph `eliminate` refuses (`table.chordal_loop_complete`); a pair graph is symmetric and
irreflexive, so by completeness it is not chordal there. `certified_table`: `Ok false` comes
from a failed top-filling axiom or a `false` of `chordal`. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-! ## `eliminate` -/

/-- Every removal array with a vertex left has a remaining simplicial vertex. -/
def HasSimplicial {K : Usize} (adj : Array (Array Bool K) K) : Prop :=
  ∀ removed : Array Bool K, (∃ u, u < K.val ∧ removed.val[u]! = false) →
    ∃ v, v < K.val ∧ removed.val[v]! = false ∧ Simplicial adj removed v

/-- Dirac's theorem on the remaining vertices. -/
theorem hasSimplicial_of_chords {K : Usize} (adj : Array (Array Bool K) K)
    (hsym : ∀ a b : Fin K.val, (adj.val[a.val]!).val[b.val]! = true →
      (adj.val[b.val]!).val[a.val]! = true)
    (hirr : ∀ a : Fin K.val, (adj.val[a.val]!).val[a.val]! = false)
    (hch : ∀ (n : ℕ) (c : Fin (n + 4) → Fin K.val), Function.Injective c →
      (∀ i : Fin (n + 4), (adj.val[(c i).val]!).val[(c (i + 1)).val]! = true) →
        ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧
          (adj.val[(c i).val]!).val[(c j).val]! = true) :
    HasSimplicial adj := by
  classical
  rintro removed ⟨u, hu, hru⟩
  obtain ⟨v, hv, hs⟩ := exists_simplicial
    (R := fun a b : Fin K.val => (adj.val[a.val]!).val[b.val]! = true) hsym
    (fun a h => Bool.false_ne_true ((hirr a).symm.trans h)) hch
    (Finset.univ.filter fun a : Fin K.val => removed.val[a.val]! = false)
    ⟨⟨u, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru⟩⟩
  rw [Finset.mem_filter] at hv
  refine ⟨v.val, v.isLt, hv.2, v.isLt, fun a b ha hb _ _ hab hra hrb hva hvb => ?_⟩
  exact hs ⟨a, ha⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hra⟩) ⟨b, hb⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb⟩) hva hvb
    fun e => hab (Fin.mk.inj_iff.mp e)

/-- Fewer than `K` removals leave a vertex. -/
theorem exists_remaining {K : Usize} (removed : Array Bool K)
    (h : removedCount removed < K.val) : ∃ u, u < K.val ∧ removed.val[u]! = false := by
  refine Classical.byContradiction fun hn => ?_
  have hall : ∀ x ∈ Finset.range K.val, removed.val[x]! = true := fun x hx => by
    cases e : removed.val[x]!
    · exact absurd ⟨x, Finset.mem_range.mp hx, e⟩ hn
    · rfl
  have hc : removedCount removed = K.val := by
    unfold removedCount
    rw [Finset.filter_true_of_mem hall, Finset.card_range]
  omega

/-- When every round has a remaining simplicial vertex, each round removes one and the loop of
`eliminate` ends with `true`. -/
theorem eliminate_loop_complete {K : Usize} (adj : Array (Array Bool K) K)
    (hs : HasSimplicial adj) :
    table.eliminate_loop adj (Array.repeat K false) true 0#usize ⦃ r => r = true ⦄ := by
  unfold table.eliminate_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Array Bool K × Bool × Usize) => K.val - st.2.2.val)
    (inv := fun (st : Array Bool K × Bool × Usize) => st.2.2.val ≤ K.val ∧
      st.2.1 = true ∧ removedCount st.1 = st.2.2.val)
    (post := fun r => r = true)
    (body := fun (removed1, ok2, round1) => table.eliminate_loop.body adj removed1 ok2 round1)
    (x := (Array.repeat K false, true, 0#usize))
  · rintro ⟨removed, ok1, round⟩ ⟨hr, hok, hc⟩
    simp only at hr hok hc
    unfold table.eliminate_loop.body
    step* +splitIte +splitMatch
    · obtain ⟨v, hv, hrv, hsv⟩ := hs removed (exists_remaining removed (by scalar_tac))
      exact absurd hsv (o_post.2 ‹o = none› v hv hrv)
    · obtain ⟨hvk, hrv, _, _⟩ := o_post.1 v ‹o = some v›
      subst a_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      simp only [removedCount, Array.set_val_eq]
      rw [removedCount_set removed v.val hvk hrv, hc, round1_post]
    · exact absurd (o_post.1 v ‹o = some v›).1 (by scalar_tac)
  · refine ⟨by simp, rfl, ?_⟩
    simp [removedCount]

/-- `eliminate` accepts every chordal graph. -/
theorem eliminate_complete {K : Usize} (adj : Array (Array Bool K) K)
    (hsym : ∀ a b : Fin K.val, (adj.val[a.val]!).val[b.val]! = true →
      (adj.val[b.val]!).val[a.val]! = true)
    (hirr : ∀ a : Fin K.val, (adj.val[a.val]!).val[a.val]! = false)
    (hch : ∀ (n : ℕ) (c : Fin (n + 4) → Fin K.val), Function.Injective c →
      (∀ i : Fin (n + 4), (adj.val[(c i).val]!).val[(c (i + 1)).val]! = true) →
        ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧
          (adj.val[(c i).val]!).val[(c j).val]! = true) :
    table.eliminate adj = ok true := by
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists
    (eliminate_loop_complete adj (hasSimplicial_of_chords adj hsym hirr hch))
  exact hr

/-- `eliminate` decides the existence of a perfect elimination order of a symmetric
irreflexive matrix. -/
theorem eliminate_iff {K : Usize} (adj : Array (Array Bool K) K)
    (hsym : ∀ a b : Fin K.val, (adj.val[a.val]!).val[b.val]! = true →
      (adj.val[b.val]!).val[a.val]! = true)
    (hirr : ∀ a : Fin K.val, (adj.val[a.val]!).val[a.val]! = false) :
    table.eliminate adj = ok true ↔
      ∃ rank : Fin K.val → ℕ, Function.Injective rank ∧
        ∀ v a b : Fin K.val, (adj.val[v.val]!).val[a.val]! = true →
          (adj.val[v.val]!).val[b.val]! = true → rank v < rank a → rank v < rank b → a ≠ b →
            (adj.val[a.val]!).val[b.val]! = true := by
  refine ⟨eliminate_sound adj, fun ⟨rank, hinj, hpeo⟩ => ?_⟩
  exact eliminate_complete adj hsym hirr fun n c hc hadj =>
    chord_of_elimination (R := fun a b : Fin K.val => (adj.val[a.val]!).val[b.val]! = true)
      rank hinj hpeo n c hc hadj hsym

/-! ## `chordal` -/

/-- A matrix that reads the pair graph of a chordal `T` is accepted by `eliminate`. -/
theorem eliminate_of_chordalAt {K : Usize} (T : VSys (Fin K.val))
    (adj : Array (Array Bool K) K)
    (hadj : ∀ i j : Fin K.val, ((adj.val[i.val]!).val[j.val]! = true ↔ PairAdj T i j))
    (h : ChordalAt T) : table.eliminate adj = ok true := by
  refine eliminate_complete adj
    (fun a b hab => (hadj b a).mpr (pairAdj_symm ((hadj a b).mp hab))) (fun a => ?_)
    (fun n c hc hcyc => ?_)
  · cases e : (adj.val[a.val]!).val[a.val]!
    · rfl
    · exact absurd rfl ((hadj a a).mp e).1
  · obtain ⟨i, j, h1, h2, h3, h4⟩ := h n c hc fun i => (hadj _ _).mp (hcyc i)
    exact ⟨i, j, h1, h2, h3, (hadj _ _).mpr h4⟩

/-- Some legal vertex of a cell below `n` has a pair graph that is not chordal. -/
def RefutedBelow {K : Usize} (extent : Array Usize K) (marks : Slice Bool) (n : ℕ) : Prop :=
  ∃ c < n, (denote extent marks).legal (digitsOf extent c) ∧
    ¬ ChordalAt ((denote extent marks).shift (digitsOf extent c))

/-- The loop of `chordal`, both ways: `true` checks every cell, `false` stops at a legal vertex
whose pair graph is not chordal. -/
theorem table.chordal_loop_complete {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (h : Admitted extent marks) (n : Usize) (hn : n.val = size extent) :
    table.chordal_loop extent marks n true 0#usize ⦃ r =>
      (r = true → ChordalBelow extent marks (size extent)) ∧
        (r = false → RefutedBelow extent marks (size extent)) ⦄ := by
  unfold table.chordal_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => n.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ n.val ∧
      (st.1 = true → ChordalBelow extent marks st.2.val) ∧
      (st.1 = false → RefutedBelow extent marks st.2.val))
    (post := fun r => (r = true → ChordalBelow extent marks (size extent)) ∧
      (r = false → RefutedBelow extent marks (size extent)))
    (body := fun (holds1, c1) => table.chordal_loop.body extent marks n holds1 c1)
    (x := (true, 0#usize))
  · rintro ⟨holds, c⟩ ⟨hc, hw, hf⟩
    simp only at hc hw hf
    unfold table.chordal_loop.body
    dsimp only
    split_ifs with hcn hh
    · step*
      rw [x_post1] at b_post
      apply WP.spec_bind (Pₘ := fun holds1 =>
        (holds1 = true → (denote extent marks).legal (digitsOf extent c.val) →
          ChordalAt ((denote extent marks).shift (digitsOf extent c.val))) ∧
        (holds1 = false → (denote extent marks).legal (digitsOf extent c.val) ∧
          ¬ ChordalAt ((denote extent marks).shift (digitsOf extent c.val))))
      · split_ifs with hb
        · step
          rw [x_post1] at a_post
          apply WP.spec_bind (spec_with_eq (eliminate_spec a))
          rintro b1 ⟨he, hpo⟩
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            refine ⟨fun h => absurd h (by simp), fun _ => ⟨b_post.mp hb, fun hch => ?_⟩⟩
            have ht := eliminate_of_chordalAt _ a a_post hch
            rw [he] at ht
            cases ht
          · simp only [↓reduceIte, WP.spec_ok]
            exact ⟨fun _ _ => chordalAt_of_perfectOrder _ a a_post (hpo rfl),
              fun h => absurd h (by simp)⟩
        · simp only [WP.spec_ok]
          exact ⟨fun _ hl => absurd (b_post.mpr hl) hb, fun h => absurd h (by simp)⟩
      · rintro holds1 ⟨hh1, hf1⟩
        step as ⟨c1, hc1⟩
        refine ⟨by scalar_tac, fun ht c' hc' hl => ?_, fun ht => ?_, by scalar_tac⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (show c' < c.val + 1 by omega) with hlt | rfl
          · exact hw hh c' hlt hl
          · exact hh1 ht hl
        · exact ⟨c.val, by omega, hf1 ht⟩
    · simp only [WP.spec_ok]
      refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
      obtain ⟨c', hc', h'⟩ := hf (by simpa using hh)
      exact ⟨c', by omega, h'⟩
    · have hcn' : c.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [← hn, ← hcn']
      exact ⟨hw, hf⟩
  · exact ⟨by simp, fun _ c hc => absurd hc (by simp), fun h => absurd h (by simp)⟩

/-- `chordal` answers exactly on admitted inputs, and then decides `Chordal` of the denoted
system. -/
theorem table.chordal_complete_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool) :
    table.chordal extent marks ⦃ r => match r with
      | .Ok b => Admitted extent marks ∧ (b = true ↔ Chordal (denote extent marks))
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
    apply WP.spec_bind (table.chordal_loop_complete extent marks hadm n hn)
    rintro holds ⟨ht, hf⟩
    simp only [WP.spec_ok]
    refine ⟨hadm, fun h => chordal_of_chordalBelow extent marks (ht h), fun hC => ?_⟩
    cases holds
    · obtain ⟨c, _, hl, hnc⟩ := hf rfl
      exact absurd (hC _ hl) hnc
    · rfl
  · step*

/-- `chordal` decides chordality of the pair graphs at every legal vector. -/
theorem chordal_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool) (b : Bool)
    (h : table.chordal extent marks = ok (core.result.Result.Ok b)) :
    b = true ↔ Chordal (denote extent marks) :=
  (post_of_ok (table.chordal_complete_spec extent marks) h).2

/-! ## `certified_table` -/

/-- When `certified_table` returns `Ok b`, `b` is false exactly when the system is not
top-filling or some pair graph is not chordal. -/
theorem certified_table_false_iff {K : Usize} (extent : Array Usize K)
    (marks : Slice Bool) (out out' : Slice I64) (b : Bool)
    (h : table.certified_table extent marks out = ok (core.result.Result.Ok b, out')) :
    b = true ↔ CubeAxiom (denote extent marks) ∧ Chordal (denote extent marks) := by
  have hs := post_of_ok (table.certified_table_spec extent marks out) h
  cases b <;> simp only at hs
  · obtain ⟨_, _, _, hor⟩ := hs
    refine ⟨fun h => absurd h (by simp), fun ⟨hc, hC⟩ => ?_⟩
    rcases hor with hn | ⟨_, hch⟩
    · exact absurd hc hn
    · exact (chordal_spec extent marks false hch).mpr hC
  · exact ⟨fun _ => ⟨hs.2.2.1, hs.2.2.2.1⟩, fun _ => rfl⟩

end cubical

/-- info: 'cubical.hasSimplicial_of_chords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.hasSimplicial_of_chords

/-- info: 'cubical.exists_remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.exists_remaining

/-- info: 'cubical.eliminate_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.eliminate_loop_complete

/-- info: 'cubical.eliminate_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.eliminate_complete

/-- info: 'cubical.eliminate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.eliminate_iff

/-- info: 'cubical.eliminate_of_chordalAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.eliminate_of_chordalAt

/-- info: 'cubical.table.chordal_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.chordal_loop_complete

/-- info: 'cubical.table.chordal_complete_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.chordal_complete_spec

/-- info: 'cubical.chordal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.chordal_spec

/-- info: 'cubical.certified_table_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.certified_table_false_iff

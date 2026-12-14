import Cubical.Foundations
import Cubical.Eliminate
import Cubical.Filling
import Cubical.Graph
import Cubical.Count
import Minerva.Process.Cubes.JoinsAtoms

/-! # The certified table of the extracted kernel

The `@[step]` triple for the generated `table.certified_table`, total on every input, and the
five statements about the certified table and the three checks (`certified_table_total`,
`certified_table_admitted`, `certified_table_sound`, `certified_table_false`,
`hasJoins_of_checks`). Import this file. Names are in namespace `cubical`.

What the Rust does: `admit` (refusing `Axes`, `Size` or `Length` on the marks), the buffer
length against the number of vertices (`Length`), then `top_filling` and `chordal`; if either
says false the answer is `Ok false` with the buffer untouched, otherwise `euler_table` fills
the buffer, and `Ok true`. The errors of `top_filling` and `chordal` cannot occur after a
successful `admit` (their triples give `¬ Admitted` on `Err`), and those of `euler_table`
other than `Overflow` cannot occur after both checks.

Soundness: on `Ok true` the triple gives `CubeAxiom` (from `top_filling_spec` through
`forall_inBox_cubeAt_iff`), `Chordal` (from `chordal_spec`) and `TableBelow .. (size extent)`
of the buffer (from `euler_table_spec`); `isEulerTable_of_tableBelow` turns the last into
`IsEulerTable` of the buffer extended by zero, and `eulerTable_eq_classes_of_chordal`
gives the class count at every vector of the box.

The last section lists the total triple of every public function of the kernel, derives from
each an `ok` equation, and collects them in `kernel_never_panics`. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-- A triple that also records the equation of the call. -/
theorem spec_with_eq {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    m ⦃ r => m = ok r ∧ P r ⦄ := by
  obtain ⟨y, hy, hp⟩ := WP.spec_imp_exists h
  rw [hy, WP.spec_ok]
  exact ⟨rfl, hp⟩

/-- A triple gives an `ok` result: no panic, no divergence. -/
theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : ∃ r, m = ok r := by
  obtain ⟨y, hy, _⟩ := WP.spec_imp_exists h
  exact ⟨y, hy⟩

/-! ## The triple -/

/-- `certified_table` is total. On `Ok true`: admitted inputs, a buffer of `size` cells, the
top-filling axiom and chordality of the denoted system, and an output of `size` cells holding
the count recursion at every vector of the box. On `Ok false`: admitted inputs, a buffer of
`size` cells, the buffer unchanged, and either the top-filling axiom fails or it holds and
`chordal` answers false. On `Err`: either `admit` refused (the inputs are not admitted, the
error is the first failed check, the buffer unchanged), or the buffer has the wrong length
(`Length`, buffer unchanged), or both checks passed and the recursion overflowed `i64`
(`Overflow`, with `Refused`: the cells below the refused one written, the rest untouched). -/
@[step]
theorem table.certified_table_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice I64) :
    table.certified_table extent marks out ⦃ p => match p.1 with
      | .Ok true => Admitted extent marks ∧ out.val.length = size extent ∧
          CubeAxiom (denote extent marks) ∧ Chordal (denote extent marks) ∧
          p.2.val.length = size extent ∧ TableBelow extent marks p.2 (size extent)
      | .Ok false => Admitted extent marks ∧ out.val.length = size extent ∧ p.2 = out ∧
          (¬ CubeAxiom (denote extent marks) ∨ (CubeAxiom (denote extent marks) ∧
            table.chordal extent marks = ok (core.result.Result.Ok false)))
      | .Err e => (¬ Admitted extent marks ∧ p.2 = out ∧ ((16 < K.val ∧ e = .Axes) ∨
            (K.val ≤ 16 ∧ Usize.max < size extent ∧ e = .Size) ∨
            (K.val ≤ 16 ∧ size extent ≤ Usize.max ∧ marks.val.length ≠ size extent ∧
              e = .Length))) ∨
          (Admitted extent marks ∧ out.val.length ≠ size extent ∧ e = .Length ∧ p.2 = out) ∨
          (Admitted extent marks ∧ out.val.length = size extent ∧
            CubeAxiom (denote extent marks) ∧ Chordal (denote extent marks) ∧
            e = .Overflow ∧ p.2.val.length = size extent ∧ Refused extent marks out p.2) ⦄ := by
  unfold table.certified_table
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step
    simp only [cf_post]
    by_cases hlen : out.val.length = size extent
    · have hb : (out.len != n) = false := by
        rw [bne_eq_false_iff_eq, UScalar.eq_equiv, Slice.len_val]
        exact hlen.trans hn.symm
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      step
      rcases r1 with b1 | e1 <;> simp only at r1_post
      swap
      · exact absurd hadm r1_post
      step
      simp only [cf1_post]
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨hadm, hlen, trivial, Or.inl fun h => ?_⟩
        exact Bool.false_ne_true (r1_post.2.mpr ((forall_inBox_cubeAt_iff extent marks).mpr h))
      · simp only [↓reduceIte]
        have hcube : CubeAxiom (denote extent marks) :=
          (forall_inBox_cubeAt_iff extent marks).mp (r1_post.2.mp rfl)
        apply WP.spec_bind (spec_with_eq (table.chordal_spec extent marks))
        rintro r2 ⟨hr2, hrp2⟩
        rcases r2 with b2 | e2 <;> simp only at hrp2
        swap
        · exact absurd hadm hrp2
        step
        simp only [cf2_post]
        cases b2
        · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact ⟨hadm, hlen, trivial, Or.inr ⟨hcube, hr2⟩⟩
        · simp only [↓reduceIte]
          have hch := hrp2.2 rfl
          step
          rcases r3 with u | e3 <;> simp only at r3_post
          · step
            simp only [cf3_post, WP.spec_ok]
            obtain ⟨_, _, hl1, htab⟩ := r3_post
            exact ⟨hadm, hlen, hcube, hch, hl1, htab⟩
          · step
            simp only [cf3_post]
            apply WP.spec_bind
              (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual_Err.spec
                Bool (core.convert.FromSame KernelError) e3 e3 rfl)
            intro r4 hr4
            simp only [hr4, WP.spec_ok]
            rcases r3_post with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, he, hl1, href⟩
            · exact absurd hadm h
            · exact absurd hlen h
            · exact Or.inr (Or.inr ⟨hadm, hlen, hcube, hch, he, hl1, href⟩)
    · have hb : (out.len != n) = true := by
        rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val]
        exact fun h => hlen (h.trans hn)
      simp only [hb, ↓reduceIte, WP.spec_ok]
      exact Or.inr (Or.inl ⟨hadm, hlen, trivial, trivial⟩)
  · step*

/-! ## The certified table against vector systems -/

/-- No panic and no divergence, on any input. -/
theorem certified_table_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice I64) : ∃ r out', table.certified_table extent marks out = ok (r, out') := by
  obtain ⟨⟨r, out'⟩, h⟩ := ok_of_spec (table.certified_table_spec extent marks out)
  exact ⟨r, out', h⟩

/-- A verdict is given only on admitted inputs with a buffer of the right length. -/
theorem certified_table_admitted {K : Usize} (extent : Array Usize K)
    (marks : Slice Bool) (out : Slice I64) :
    (∃ b out', table.certified_table extent marks out = ok (core.result.Result.Ok b, out')) →
      Admitted extent marks ∧ out.val.length = size extent := by
  rintro ⟨b, out', h⟩
  have hs := post_of_ok (table.certified_table_spec extent marks out) h
  cases b <;> simp only at hs
  · exact ⟨hs.1, hs.2.1⟩
  · exact ⟨hs.1, hs.2.1⟩

/-- On `Ok true` the buffer has `size` cells and holds the number of run classes of the denoted
system at every vector of the box. -/
theorem certified_table_sound {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out out' : Slice I64)
    (h : table.certified_table extent marks out = ok (core.result.Result.Ok true, out')) :
    out'.val.length = size extent ∧ ∀ t : Fin K.val → ℕ, InBox extent t →
      (out'.val[pos extent t]!).val = (classes (denote extent marks) t : ℤ) := by
  classical
  have hs := post_of_ok (table.certified_table_spec extent marks out) h
  simp only at hs
  obtain ⟨_, _, hcube, hch, hlen', htab⟩ := hs
  refine ⟨hlen', fun t ht => ?_⟩
  have hc := eulerTable_eq_classes_of_chordal (denote extent marks) hcube hch
    (isEulerTable_of_tableBelow extent marks out' htab) t
  simpa only [if_pos ht, cellValue] using hc

/-- A refusal by the checks leaves the buffer as it was. -/
theorem certified_table_false {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out out' : Slice I64)
    (h : table.certified_table extent marks out = ok (core.result.Result.Ok false, out')) :
    out' = out := by
  have hs := post_of_ok (table.certified_table_spec extent marks out) h
  simp only at hs
  exact hs.2.2.1

/-- The three checks together give least common extensions of run classes. -/
theorem hasJoins_of_checks {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (h1 : table.top_filling extent marks = ok (core.result.Result.Ok true))
    (h2 : table.chordal extent marks = ok (core.result.Result.Ok true))
    (h3 : table.diamond_free extent marks = ok (core.result.Result.Ok true)) :
    HasJoins (denote extent marks) :=
  hasJoins_of_block (denote extent marks)
    ((top_filling_spec extent marks true h1).mp rfl)
    (chordal_sound extent marks h2)
    ((diamond_free_spec extent marks true h3).mp rfl)

/-! ## What is proved

The kernel has eighteen public functions. Each has a total `@[step]` triple: a Hoare triple
`f args ⦃ P ⦄` of `Aeneas.Std.WP.spec`, which holds only of an `ok` result, so it states that
`f` neither panics (`fail`) nor diverges (`div`) on the inputs it quantifies over. None of the
eighteen has a precondition: each triple quantifies over all arguments of the function.

| function | total triple | precondition |
| --- | --- | --- |
| `cells` | `cubical.table.cells_spec` (`Cubical.FoundationsIndex`) | none |
| `inside` | `cubical.table.inside_spec` (`Cubical.FoundationsIndex`) | none |
| `index` | `cubical.table.index_spec` (`Cubical.FoundationsIndex`) | none |
| `decode` | `cubical.table.decode_spec` (`Cubical.FoundationsIndex`) | none |
| `legal` | `cubical.table.legal_spec` (`Cubical.FoundationsIndex`) | none |
| `below` | `cubical.table.below_spec` (`Cubical.FoundationsMask`) | none |
| `above` | `cubical.table.above_spec` (`Cubical.FoundationsMask`) | none |
| `cube_below` | `cubical.table.cube_below_spec` (`Cubical.CountCube`) | none |
| `card` | `cubical.table.card_spec` (`Cubical.FoundationsMask`) | none |
| `odd` | `cubical.table.odd_spec` (`Cubical.FoundationsMask`) | none |
| `euler_at` | `cubical.table.euler_at_spec` (`Cubical.CountSum`) | none |
| `euler_table` | `cubical.table.euler_table_spec` (`Cubical.CountTable`) | none |
| `top_filling` | `cubical.table.top_filling_spec` (`Cubical.Filling`) | none |
| `pair_graph` | `cubical.table.pair_graph_spec` (`Cubical.GraphPair`) | none |
| `eliminate` | `cubical.eliminate_spec` (`Cubical.Eliminate`) | none |
| `chordal` | `cubical.table.chordal_spec` (`Cubical.GraphChordal`) | none |
| `diamond_free` | `cubical.table.diamond_free_spec` (`Cubical.GraphDiamond`) | none |
| `certified_table` | `cubical.table.certified_table_spec` (this file) | none |

The preconditions of the group files sit on private helpers only (`legal_at`, `below_at`,
`above_at`, `cube_at`, `euler_sum`, `euler_value`, `squares_at`, `filling_at`, `row_at`,
`graph_at`: `Admitted extent marks`, and for the two sums also the buffer length; `row_at`
also `i < K`), and every public caller establishes them from its own `admit` and checks.

Below, `ok_of_spec` reads each triple as an `ok` equation, `cubical.table.<f>_total`, and
`kernel_never_panics` is their conjunction: every public function returns `ok` on every
input. `eliminate_spec` is in namespace `cubical`, not `cubical.table`, as its file has it. -/

theorem table.cells_total {K : Usize} (extent : Array Usize K) :
    ∃ r, table.cells extent = ok r := ok_of_spec (table.cells_spec extent)

theorem table.inside_total {K : Usize} (extent v : Array Usize K) :
    ∃ r, table.inside extent v = ok r := ok_of_spec (table.inside_spec extent v)

theorem table.index_total {K : Usize} (extent v : Array Usize K) :
    ∃ r, table.index extent v = ok r := ok_of_spec (table.index_spec extent v)

theorem table.decode_total {K : Usize} (extent : Array Usize K) (c : Usize) :
    ∃ r, table.decode extent c = ok r := ok_of_spec (table.decode_spec extent c)

theorem table.legal_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (v : Array Usize K) :
    ∃ r, table.legal extent marks v = ok r := ok_of_spec (table.legal_spec extent marks v)

theorem table.below_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (t : Array Usize K) (mask : U32) : ∃ r, table.below extent marks t mask = ok r :=
  ok_of_spec (table.below_spec extent marks t mask)

theorem table.above_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (mask : U32) : ∃ r, table.above extent marks x mask = ok r :=
  ok_of_spec (table.above_spec extent marks x mask)

theorem table.cube_below_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (t : Array Usize K) (a : U32) : ∃ r, table.cube_below extent marks t a = ok r :=
  ok_of_spec (table.cube_below_spec extent marks t a)

theorem table.card_total (a : U32) : ∃ r, table.card a = ok r := ok_of_spec (table.card_spec a)

theorem table.odd_total (a : U32) : ∃ r, table.odd a = ok r := ok_of_spec (table.odd_spec a)

theorem table.euler_at_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice I64) (t : Array Usize K) : ∃ r, table.euler_at extent marks out t = ok r :=
  ok_of_spec (table.euler_at_spec extent marks out t)

theorem table.euler_table_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice I64) : ∃ r, table.euler_table extent marks out = ok r :=
  ok_of_spec (table.euler_table_spec extent marks out)

theorem table.top_filling_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool) :
    ∃ r, table.top_filling extent marks = ok r := ok_of_spec (table.top_filling_spec extent marks)

theorem table.pair_graph_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) : ∃ r, table.pair_graph extent marks x = ok r :=
  ok_of_spec (table.pair_graph_spec extent marks x)

theorem table.eliminate_total {K : Usize} (adj : Array (Array Bool K) K) :
    ∃ r, table.eliminate adj = ok r := ok_of_spec (eliminate_spec adj)

theorem table.chordal_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool) :
    ∃ r, table.chordal extent marks = ok r := ok_of_spec (table.chordal_spec extent marks)

theorem table.diamond_free_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool) :
    ∃ r, table.diamond_free extent marks = ok r :=
  ok_of_spec (table.diamond_free_spec extent marks)

theorem table.certified_table_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice I64) : ∃ r, table.certified_table extent marks out = ok r :=
  ok_of_spec (table.certified_table_spec extent marks out)

/-- The kernel never panics: every public function returns `ok` on every input. -/
theorem kernel_never_panics :
    (∀ (K : Usize) (extent : Array Usize K), ∃ r, table.cells extent = ok r) ∧
    (∀ (K : Usize) (extent v : Array Usize K), ∃ r, table.inside extent v = ok r) ∧
    (∀ (K : Usize) (extent v : Array Usize K), ∃ r, table.index extent v = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (c : Usize), ∃ r, table.decode extent c = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks : Slice Bool) (v : Array Usize K),
      ∃ r, table.legal extent marks v = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks : Slice Bool) (t : Array Usize K)
      (mask : U32), ∃ r, table.below extent marks t mask = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks : Slice Bool) (x : Array Usize K)
      (mask : U32), ∃ r, table.above extent marks x mask = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks : Slice Bool) (t : Array Usize K)
      (a : U32), ∃ r, table.cube_below extent marks t a = ok r) ∧
    (∀ a : U32, ∃ r, table.card a = ok r) ∧
    (∀ a : U32, ∃ r, table.odd a = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks : Slice Bool) (out : Slice I64)
      (t : Array Usize K), ∃ r, table.euler_at extent marks out t = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks : Slice Bool) (out : Slice I64),
      ∃ r, table.euler_table extent marks out = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks : Slice Bool),
      ∃ r, table.top_filling extent marks = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks : Slice Bool) (x : Array Usize K),
      ∃ r, table.pair_graph extent marks x = ok r) ∧
    (∀ (K : Usize) (adj : Array (Array Bool K) K), ∃ r, table.eliminate adj = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks : Slice Bool),
      ∃ r, table.chordal extent marks = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks : Slice Bool),
      ∃ r, table.diamond_free extent marks = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks : Slice Bool) (out : Slice I64),
      ∃ r, table.certified_table extent marks out = ok r) :=
  ⟨fun _ => table.cells_total, fun _ => table.inside_total, fun _ => table.index_total,
    fun _ => table.decode_total, fun _ => table.legal_total, fun _ => table.below_total,
    fun _ => table.above_total, fun _ => table.cube_below_total, table.card_total,
    table.odd_total, fun _ => table.euler_at_total, fun _ => table.euler_table_total,
    fun _ => table.top_filling_total, fun _ => table.pair_graph_total,
    fun _ => table.eliminate_total, fun _ => table.chordal_total,
    fun _ => table.diamond_free_total, fun _ => table.certified_table_total⟩

end cubical

/-- info: 'cubical.spec_with_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.spec_with_eq

/-- info: 'cubical.ok_of_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.ok_of_spec

/-- info: 'cubical.table.certified_table_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.certified_table_spec

/-- info: 'cubical.certified_table_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.certified_table_total

/-- info: 'cubical.certified_table_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.certified_table_admitted

/-- info: 'cubical.certified_table_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.certified_table_sound

/-- info: 'cubical.certified_table_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.certified_table_false

/-- info: 'cubical.hasJoins_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.hasJoins_of_checks

/-- info: 'cubical.table.cells_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.cells_total

/-- info: 'cubical.table.inside_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.inside_total

/-- info: 'cubical.table.index_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.index_total

/-- info: 'cubical.table.decode_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.decode_total

/-- info: 'cubical.table.legal_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.legal_total

/-- info: 'cubical.table.below_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.below_total

/-- info: 'cubical.table.above_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.above_total

/-- info: 'cubical.table.cube_below_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.cube_below_total

/-- info: 'cubical.table.card_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.card_total

/-- info: 'cubical.table.odd_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.odd_total

/-- info: 'cubical.table.euler_at_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.euler_at_total

/-- info: 'cubical.table.euler_table_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.euler_table_total

/-- info: 'cubical.table.top_filling_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.top_filling_total

/-- info: 'cubical.table.pair_graph_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.pair_graph_total

/-- info: 'cubical.table.eliminate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.eliminate_total

/-- info: 'cubical.table.chordal_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.chordal_total

/-- info: 'cubical.table.diamond_free_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.diamond_free_total

/-- info: 'cubical.table.certified_table_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.certified_table_total

/-- info: 'cubical.kernel_never_panics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.kernel_never_panics

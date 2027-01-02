import Anna.Growth

/-! A line ends at its first LF. With no LF the first byte past
    the ceiling, and only that byte, establishes an overlong line. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.line Anna.Routes

namespace Anna.Lines

abbrev Bytes := List Std.U8
abbrev lf := 10#u8
def Clear (xs : Bytes) : Prop := lf ∉ xs

inductive Search (xs : Bytes) (budget : Nat) : Option Std.Usize → Prop where
  | miss (clear : Clear (xs.take budget)) : Search xs budget none
  | hit (i : Std.Usize) (within : i.val < budget) (present : i.val < xs.length)
      (clear : Clear (xs.take i.val))
      (split : xs.take i.val ++ lf :: xs.drop (i.val + 1) = xs) :
      Search xs budget (some i)

/-- The loop terminates within the offered bytes and budget. A hit
    fixes both the line contents and the untouched suffix. -/
theorem newline_exact (input : Slice Std.U8) (budget : Std.Usize) :
    ∃ found, newline input budget = ok found ∧ Search input.val budget.val found := by
  obtain ⟨last, endRun, bound⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec input.len budget)
  have endVal : last.val = min input.val.length budget.val := by simp [bound]
  let inv := fun i : Std.Usize => i.val ≤ last.val ∧ Clear (input.val.take i.val)
  have run : newline_loop input last 0#usize ⦃ found => Search input.val budget.val found ⦄ := by
    unfold newline_loop
    apply loop.spec_decr_nat (inv := inv) (measure := fun i => last.val - i.val)
    · rintro i ⟨le, clear⟩
      simp only [newline_loop.body]
      by_cases more : i < last
      · have lt := (UScalar.lt_equiv _ _).mp more
        have present : i.val < input.val.length := by omega
        obtain ⟨b, read, bv⟩ := spec_imp_exists (input.index_usize_spec i present)
        simp only [more, ite_true, read, bind_tc_ok]
        by_cases hit : b = lf
        · simp only [lf] at hit
          simp only [hit, ite_true, spec_ok]
          refine .hit i (by omega) present clear ?_
          have split := List.take_append_drop i.val input.val
          rwa [List.drop_eq_getElem_cons present, ← bv, hit] at split
        · have ne : b ≠ 10#u8 := hit
          obtain ⟨j, inc, value⟩ := spec_imp_exists
            (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          have succ : j.val = i.val + 1 := by simpa using value
          simp only [if_neg ne, inc, bind_tc_ok, spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [succ, List.take_succ_eq_append_getElem present, ← bv]
          simp [Clear, show lf ∉ input.val.take i.val from clear, Ne.symm hit]
      · have stop := mt (UScalar.lt_equiv _ _).mpr more
        simp only [more, ite_false, spec_ok]
        apply Search.miss
        by_cases fits : budget.val ≤ input.val.length
        · rwa [show budget.val = i.val by omega]
        · rwa [List.take_of_length_le (by omega : input.val.length ≤ budget.val),
            ← List.take_of_length_le (by omega : input.val.length ≤ i.val)]
    · simp [inv, Clear]
  simpa only [newline, endRun, bind_tc_ok] using spec_imp_exists run

/-- info: 'Anna.Lines.newline_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms newline_exact

inductive Boundary (held max : Nat) (xs : Bytes) : Cut → Prop where
  | more (fits : held + xs.length ≤ max) (clear : Clear xs) : Boundary held max xs .More
  | line (i : Std.Usize) (fits : held + i.val ≤ max) (present : i.val < xs.length)
      (clear : Clear (xs.take i.val))
      (split : xs.take i.val ++ lf :: xs.drop (i.val + 1) = xs) :
      Boundary held max xs (.Line i)
  | over (n : Std.Usize) (first : held + n.val = max + 1) (present : n.val ≤ xs.length)
      (clear : Clear (xs.take n.val)) : Boundary held max xs (.Over n)

theorem room_for_lf (max : Std.Usize) (bounded : max.val ≤ sliceMax.val) :
    max.val + 1 ≤ UScalar.max .Usize := by
  rw [slice_max] at bounded
  rw [UScalar.max, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq <;> simp [*] at * <;> omega

/-- info: 'Anna.Lines.room_for_lf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms room_for_lf

theorem read_exact (held max : Std.Usize) (input : Slice Std.U8)
    (fits : held.val ≤ max.val) (bounded : max.val ≤ sliceMax.val) :
    ∃ cut, anna.line.read held max input = ok cut ∧ Boundary held.val max.val input.val cut := by
  have safe := room_for_lf max bounded
  obtain ⟨room, sub, rv, _⟩ := spec_imp_exists (UScalar.sub_spec (x := max) (y := held) fits)
  obtain ⟨width, add, wv⟩ := spec_imp_exists
    (UScalar.add_spec (x := room) (y := 1#usize) (by
      rw [show (1#usize).val = 1 from rfl]; omega))
  rw [show (1#usize).val = 1 from rfl] at wv
  obtain ⟨found, scan, first⟩ := newline_exact input width
  simp only [anna.line.read, sub, add, scan, bind_tc_ok]
  cases first with
  | hit i within present clear split =>
    exact ⟨_, rfl, .line i (by omega) present clear split⟩
  | miss clear =>
    by_cases short : input.len < width
    · have lt : input.val.length < width.val := by simpa using short
      rw [List.take_of_length_le lt.le] at clear
      exact ⟨.More, by simp only [short, ite_true], .more (by omega) clear⟩
    · have le : width.val ≤ input.val.length := by simpa using short
      exact ⟨.Over width, by simp only [short, ite_false], .over _ (by omega) le clear⟩

/-- info: 'Anna.Lines.read_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read_exact

/-- A newline-delimited prefix cannot lie inside a clear prefix. -/
theorem before {xs body data : Bytes} (delim : body ++ [lf] <+: xs)
    (pre : data <+: xs) (clear : Clear data) : data.length ≤ body.length := by
  apply Nat.le_of_not_gt
  intro longer
  have within := List.prefix_of_prefix_length_le delim pre (by
    rw [List.length_append, List.length_singleton]; exact longer)
  exact clear (within.subset (by simp))

/-- info: 'Anna.Lines.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms before

private theorem upper {xs : Bytes} {i j : Nat}
    (split : xs.take i ++ lf :: xs.drop (i + 1) = xs)
    (fits : j ≤ xs.length) (clear : Clear (xs.take j)) : j ≤ i := by
  have delim : xs.take i ++ [lf] <+: xs := ⟨xs.drop (i + 1), by simpa using split⟩
  have le := before delim (List.take_prefix j xs) clear
  simp only [List.length_take] at le
  omega

theorem unique {held max : Nat} {xs : Bytes} {a b : Cut}
    (ha : Boundary held max xs a) (hb : Boundary held max xs b) : a = b := by
  cases ha with
  | more fits clear =>
    cases hb with
    | more => rfl
    | line i _ _ _ split => exact (clear (by rw [← split]; simp)).elim
    | over => omega
  | line i fits present clear split =>
    cases hb with
    | more _ clean => exact (clean (by rw [← split]; simp)).elim
    | line j _ found clean sep =>
      have := upper split found.le clean
      have := upper sep present.le clear
      exact congrArg Cut.Line ((UScalar.eq_equiv _ _).mpr (by omega))
    | over n _ enough clean => have := upper split enough clean; omega
  | over n first present clear =>
    cases hb with
    | more => omega
    | line i _ _ _ split => have := upper split present clear; omega
    | over m => exact congrArg Cut.Over ((UScalar.eq_equiv _ _).mpr (by omega))

/-- info: 'Anna.Lines.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unique

theorem read_iff (held max : Std.Usize) (input : Slice Std.U8)
    (fits : held.val ≤ max.val) (bounded : max.val ≤ sliceMax.val) (cut : Cut) :
    anna.line.read held max input = ok cut ↔ Boundary held.val max.val input.val cut := by
  obtain ⟨answer, run, valid⟩ := read_exact held max input fits bounded
  rw [run, Result.ok.injEq]
  exact ⟨fun h => h ▸ valid, unique valid⟩

/-- info: 'Anna.Lines.read_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read_iff

end Anna.Lines

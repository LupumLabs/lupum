import Anna.Prefixes

/-! Compact JSON escapes, without the opening backslash. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.json anna.prefix Anna.Paths Anna.Search

namespace Anna.Escapes

def Short (b : Std.U8) : Prop :=
  b.val = 34 ∨ b.val = 92 ∨ b.val = 98 ∨ b.val = 102 ∨
  b.val = 110 ∨ b.val = 114 ∨ b.val = 116

def High (b : Std.U8) : Prop := b.val = 48 ∨ b.val = 49

def Hex (b : Std.U8) : Prop :=
  (48 ≤ b.val ∧ b.val ≤ 57) ∨ (97 ≤ b.val ∧ b.val ≤ 102)

/-- Among controls, five characters have shorter spellings. -/
def Numeric (hi lo : Std.U8) : Prop :=
  let low := if lo.val ≤ 57 then lo.val - 48 else lo.val - 87
  let code := 16 * (hi.val - 48) + low
  High hi ∧ Hex lo ∧ code < 32 ∧ code ≠ 8 ∧ code ≠ 9 ∧ code ≠ 10 ∧ code ≠ 12 ∧ code ≠ 13

inductive Escape : Language
  | short {b : Std.U8} : Short b → Escape [b]
  | control {h l : Std.U8} : Numeric h l → Escape [117#u8, 48#u8, 48#u8, h, l]

private theorem short (b : Std.U8) :
    ∃ v, short_escape b = ok v ∧ (v = true ↔ Short b) := by
  have num (n : Nat) : (⟨BitVec.ofNat 8 n⟩ : Std.U8).val = n % 256 := rfl
  unfold short_escape
  split <;> refine ⟨_, rfl, ?_⟩
  all_goals simp [Short, UScalar.eq_equiv, num] at * <;> omega

private theorem low (h l : Std.U8) (high : High h) :
    ∃ v, control_digit h l = ok v ∧ (v = true ↔ Numeric h l) := by
  have num (n : Nat) : (⟨BitVec.ofNat 8 n⟩ : Std.U8).val = n % 256 := rfl
  unfold control_digit
  split_ifs
  all_goals try split
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals
    simp [Numeric, High, Hex, UScalar.le_equiv, UScalar.eq_equiv, num] at *
  all_goals try split_ifs
  all_goals omega

private theorem not_u : ¬ Short (117#u8) := by simp [Short]

theorem prefix_free {x y : Bytes} (ex : Escape x) (ey : Escape y) (pre : x <+: y) :
    x = y := by
  cases ex <;> cases ey <;> simp only [List.cons_prefix_cons] at pre
  · rw [pre.1]
  · rename_i b hb h l _
    rw [pre.1] at hb
    exact False.elim (not_u hb)
  · rename_i h l _ b hb
    rw [← pre.1] at hb
    exact False.elim (not_u hb)
  · simp_all

/-- info: 'Anna.Escapes.prefix_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_free

private def Overlap (a b : Bytes) : Prop := a <+: b ∨ b <+: a

private theorem mismatch {xs : Bytes} (none : ∀ ys, Escape ys → ¬Overlap xs ys) :
    Reads Escape xs (.Err .Foreign) := by
  constructor
  · rintro ⟨ys, h, p⟩
    exact none ys h (.inl p)
  · rintro ⟨ys, h, p⟩
    exact none ys h (.inr p)

private def start : Bytes := [117#u8, 48#u8, 48#u8]

private theorem bad_start {b : Std.U8} {ys : Bytes} (long : ¬Short b)
    (bad : Reads (fun xs => xs = start) (b :: ys) (.Err .Foreign)) :
    Reads Escape (b :: ys) (.Err .Foreign) := by
  apply mismatch
  intro xs word comparable
  cases word with
  | short h =>
    rcases comparable with pre | pre
    · exact long ((List.cons_prefix_cons.mp pre).1.symm ▸ h)
    · exact long ((List.cons_prefix_cons.mp pre).1 ▸ h)
  | @control h l _ =>
    have pre : start <+: [117#u8, 48#u8, 48#u8, h, l] := ⟨[h, l], rfl⟩
    rcases comparable with input | input
    · rcases List.prefix_or_prefix_of_prefix input pre with p | p
      · exact bad.1 ⟨_, rfl, p⟩
      · exact bad.2 ⟨_, rfl, p⟩
    · exact bad.2 ⟨_, rfl, pre.trans input⟩

private theorem bad_pair {xs : Bytes}
    (none : ∀ h l, Numeric h l → ¬Overlap xs [h, l]) :
    Reads Escape (start ++ xs) (.Err .Foreign) := by
  apply mismatch
  intro ys word overlap
  cases word with
  | short h =>
    simp [start, Overlap] at overlap
    subst_vars
    exact not_u h
  | @control h l ok =>
    apply none h l ok
    simpa [start, Overlap] using overlap

private theorem zero_low (h : Std.U8) (high : High h) : Numeric h 48#u8 := by
  simp [High, Numeric, Hex] at *
  omega

private theorem pair_reject {h : Std.U8} {xs : Bytes} (wrong : ¬High h) :
    Reads Escape (start ++ h :: xs) (.Err .Foreign) := by
  apply bad_pair
  intro a b valid comp
  have same : h = a := by
    rcases comp with p | p
    · exact (List.cons_prefix_cons.mp p).1
    · exact (List.cons_prefix_cons.mp p).1.symm
  exact wrong (same.symm ▸ valid.1)

private theorem low_reject {h l : Std.U8} {xs : Bytes} (wrong : ¬Numeric h l) :
    Reads Escape (start ++ h :: l :: xs) (.Err .Foreign) := by
  apply bad_pair
  intro a b valid comp
  rcases comp with p | p
  · simp only [List.cons_prefix_cons] at p
    exact wrong (p.1.symm ▸ p.2.1.symm ▸ valid)
  · simp only [List.cons_prefix_cons] at p
    exact wrong (p.1 ▸ p.2.1 ▸ valid)

private theorem enough (h : Std.U8) (high : High h) :
    Reads Escape (start ++ [h]) (.Err .Cut) :=
  ⟨_, .control (zero_low h high), ⟨[48#u8], rfl⟩, by simp [start]⟩

private theorem initial {xs : Bytes} (pre : xs <+: start) : Reads Escape xs (.Err .Cut) := by
  have length := pre.length_le
  have len : start.length = 3 := rfl
  have p : start <+: [117#u8, 48#u8, 48#u8, 48#u8, 48#u8] := ⟨[48#u8, 48#u8], rfl⟩
  exact ⟨_, .control (zero_low _ (.inl rfl)), pre.trans p, by simp; omega⟩

private theorem byte_at (input : Slice Std.U8) (i : Std.Usize) (b : Std.U8)
    (v : input.val[i.val]? = some b) : input.index_usize i = ok b := by
  have len : i.val < input.val.length := (List.getElem?_eq_some_iff.mp v).choose
  obtain ⟨x, run, val⟩ := spec_imp_exists (input.index_usize_spec i len)
  rw [List.getElem?_eq_getElem len, ← val] at v
  cases v
  exact run

open core.result.Result.Insts

theorem escape_exact (input : Slice Std.U8) :
    ∃ r, escape input = ok r ∧ Reads Escape input.val r := by
  simp only [escape, core.slice.Slice.is_empty, bind_tc_ok, decide_eq_true_eq]
  cases inputEq : input.val with
  | nil =>
    have empty : input.length = 0 := by simp [Slice.length, inputEq]
    simp only [empty, ite_true]
    exact ⟨_, rfl, initial List.nil_prefix⟩
  | cons b xs =>
    have first := byte_at input 0#usize b (by rw [inputEq]; rfl)
    have ne : input.length ≠ 0 := by simp [Slice.length, inputEq]
    obtain ⟨yes, run, test⟩ := short b
    simp only [ne, ite_false, first, run, bind_tc_ok]
    cases yes with
    | true => exact ⟨_, rfl, [b], .short (test.mp rfl), ⟨xs, rfl⟩, rfl⟩
    | false =>
      let word := Aeneas.Std.Array.to_slice
        (Aeneas.Std.Array.make 3#usize [117#u8, 48#u8, 48#u8])
      obtain ⟨r, call, match_⟩ := Prefixes.literal_read word input
      have bytesEq : word.val = start := by rfl
      rw [bytesEq] at match_
      simp only [Bool.false_eq_true, ite_false, lift, bind_tc_ok]
      unfold word at call
      simp only [call, bind_tc_ok]
      cases r with
      | Err e =>
        simp only [CoreOpsTry.branch, CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        refine ⟨_, rfl, ?_⟩
        rw [inputEq] at match_
        cases e with
        | Cut =>
          obtain ⟨_, rfl, pre, _⟩ := match_
          exact initial pre
        | Foreign => exact bad_start (fun h => by cases test.mpr h) match_
      | Ok n =>
        obtain ⟨_, rfl, ⟨rest, eq⟩, _⟩ := match_
        rw [← inputEq, ← eq]
        simp only [CoreOpsTry.branch, bind_tc_ok]
        cases rest with
        | nil =>
          have len : input.len = 3#usize := by
            rw [UScalar.eq_equiv, Slice.len_val]
            change input.val.length = 3
            rw [← eq]
            rfl
          simp only [len, ite_true]
          exact ⟨_, rfl, initial (by simp)⟩
        | cons h tail =>
          have len : input.len ≠ 3#usize := by simp [← eq, start]
          have hi := byte_at input 3#usize h (by rw [← eq]; rfl)
          simp only [len, ite_false, hi, bind_tc_ok]
          by_cases valid : High h
          · have high : h = 48#u8 ∨ h = 49#u8 := by
              simpa [High, UScalar.eq_equiv] using valid
            cases tail with
            | nil =>
              have four : input.len = 4#usize := by
                rw [UScalar.eq_equiv, Slice.len_val]
                change input.val.length = 4
                rw [← eq]
                rfl
              rcases high with rfl | rfl <;> simp [four] <;> exact enough _ valid
            | cons l more =>
              have four : input.len ≠ 4#usize := by simp [← eq, start]
              have lo := byte_at input 4#usize l (by rw [← eq]; rfl)
              obtain ⟨okLow, read, testLow⟩ := low h l valid
              have decision : Reads Escape (start ++ h :: l :: more)
                  (if okLow then .Ok 5#usize else .Err .Foreign) := by
                cases okLow with
                | true => exact ⟨_, .control (testLow.mp rfl), ⟨more, rfl⟩, rfl⟩
                | false => exact low_reject (fun p => by cases testLow.mpr p)
              rcases high with rfl | rfl <;> cases okLow <;>
                simp [four, lo, read] <;> exact decision
          · have zero : (h != 48#u8) = true := by simp [High, UScalar.eq_equiv] at *; tauto
            have one : (h != 49#u8) = true := by simp [High, UScalar.eq_equiv] at *; tauto
            simp only [zero, one, ite_true]
            exact ⟨_, rfl, pair_reject valid⟩

/-- info: 'Anna.Escapes.escape_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms escape_exact

end Anna.Escapes

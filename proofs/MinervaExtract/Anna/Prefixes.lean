import Anna.Search

/-! Prefix recognition on a wire word, lifted to finite languages. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result ControlFlow WP
open anna.prefix

namespace Anna.Prefixes

abbrev Bytes := Slice Std.U8

def check (word input : Bytes) : Result Prefix := do
  let read ← literal word input
  finish read input.len

private def Correct (word input : Bytes) : Prefix → Prop
  | .Whole => input = word
  | .Cut => input.val <+: word.val ∧ input ≠ word
  | .Foreign => ¬ input.val <+: word.val

private theorem prior {input word : Bytes}
    (h : ∀ j : Nat, j < input.val.length → input.val[j]? = word.val[j]?) :
    input.val <+: word.val := by
  apply List.prefix_iff_getElem?.mpr
  intro j hj
  rw [← h j hj, List.getElem?_eq_getElem hj]

/-- Field reads may leave a suffix for the next field. -/
theorem literal_read (word input : Bytes) :
    ∃ read, literal word input = ok read ∧
      Search.Reads (fun xs => xs = word.val) input.val read := by
  let inv := fun i : Std.Usize =>
    i.val ≤ input.val.length ∧ i.val ≤ word.val.length ∧
      ∀ j : Nat, j < i.val → input.val[j]? = word.val[j]?
  suffices run : literal word input ⦃ r => Search.Reads (fun xs => xs = word.val) input.val r ⦄
      from spec_imp_exists run
  unfold literal literal_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun i => word.val.length - i.val)
  · rintro i ⟨hin, hw, seen⟩
    rw [literal_loop.body]
    by_cases lt : i.val < word.val.length
    · have lt' : i < word.len := by simpa using lt
      simp only [lt', ite_true]
      by_cases endInput : i = input.len
      · have done : i.val = input.val.length := by simp [endInput]
        simp only [endInput, ite_true, spec_ok]
        exact ⟨word.val, rfl, prior (fun j hj => seen j (by omega)), by omega⟩
      · have room : i.val < input.val.length := by
          rw [UScalar.eq_equiv, Slice.len_val] at endInput
          change i.val ≠ input.val.length at endInput
          omega
        simp only [endInput, ite_false]
        obtain ⟨x, hx, xv⟩ := spec_imp_exists (Slice.index_usize_spec word i lt)
        obtain ⟨y, hy, yv⟩ := spec_imp_exists (Slice.index_usize_spec input i room)
        rw [hx, bind_tc_ok, hy, bind_tc_ok]
        by_cases eq : x = y
        · obtain ⟨next, hn, nv⟩ := spec_imp_exists (Std.Usize.add_spec (x := i) (y := 1#usize)
            (by have := Slice.length_ineq word; scalar_tac))
          have succ : next.val = i.val + 1 := by simpa using nv
          simp only [eq, bne_self_eq_false, Bool.false_eq_true, ite_false, hn, bind_tc_ok, spec_ok]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          intro j hj
          by_cases before : j < i.val
          · exact seen j before
          · have : j = i.val := by omega
            subst j
            rw [List.getElem?_eq_getElem room, List.getElem?_eq_getElem lt, ← xv, ← yv, eq]
        · have diff : (x != y) = true := by simpa using eq
          simp only [diff, ite_true, spec_ok]
          constructor
          · rintro ⟨xs, rfl, pref⟩
            exact eq (xv.trans ((pref.getElem room).symm.trans yv.symm))
          · rintro ⟨xs, rfl, pref⟩
            exact eq (xv.trans ((pref.getElem lt).trans yv.symm))
    · have endWord : ¬ i < word.len := by simpa using lt
      have done : i.val = word.val.length := by omega
      simp only [endWord, ite_false, spec_ok]
      refine ⟨word.val, rfl, prior ?_, done.symm⟩
      intro j hj
      exact (seen j (by omega)).symm
  · simp [inv]

/-- info: 'Anna.Prefixes.literal_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_read

private theorem total (word input : Bytes) :
    ∃ state, check word input = ok state ∧ Correct word input state := by
  obtain ⟨read, run, good⟩ := literal_read word input
  simp only [check, run, bind_tc_ok]
  cases read with
  | Err stop =>
    cases stop with
    | Cut =>
      obtain ⟨xs, rfl, pre, lt⟩ := good
      refine ⟨.Cut, rfl, pre, ?_⟩
      rintro rfl
      omega
    | Foreign =>
      exact ⟨.Foreign, rfl, fun pre => good.1 ⟨word.val, rfl, pre⟩⟩
  | Ok n =>
    obtain ⟨xs, rfl, pre, len⟩ := good
    by_cases eq : n = input.len
    · have same := pre.eq_of_length (len.trans (by simp [eq]))
      exact ⟨.Whole, by simp [finish, eq], Subtype.ext same.symm⟩
    · refine ⟨.Foreign, by simp [finish, eq], ?_⟩
      intro pref
      apply eq
      rw [UScalar.eq_equiv, Slice.len_val, ← len]
      exact Nat.le_antisymm pre.length_le pref.length_le

/-- A mismatch includes a whole word with trailing bytes. -/
theorem check_exact (word input : Bytes) :
    (check word input = ok .Whole ↔ input = word) ∧
    (check word input = ok .Cut ↔ input.val <+: word.val ∧ input ≠ word) ∧
    (check word input = ok .Foreign ↔ ¬ input.val <+: word.val) := by
  obtain ⟨s, run, h⟩ := total word input
  rw [run]
  cases s with
  | Whole =>
    change input = word at h
    simp [h]
  | Cut =>
    obtain ⟨pref, ne⟩ := h
    simp [pref, ne]
  | Foreign =>
    change ¬ input.val <+: word.val at h
    have ne : input ≠ word := by intro eq; simp [eq] at h
    simp [h, ne]

/-- Opaque fixed-width fields are unrestricted apart from their byte count. -/
def opaqueField (width : Std.Usize) (input : Bytes) : Result Prefix := do
  let read ← anna.prefix.take width input
  finish read input.len

theorem opaque_exact (width : Std.Usize) (input : Bytes) :
    (opaqueField width input = ok .Whole ↔ input.val.length = width.val) ∧
    (opaqueField width input = ok .Cut ↔ input.val.length < width.val) ∧
    (opaqueField width input = ok .Foreign ↔ width.val < input.val.length) := by
  simp [opaqueField, anna.prefix.take, finish, UScalar.lt_equiv, UScalar.eq_equiv]
  split
  · simp; omega
  · simp; split <;> simp <;> omega

/-- Every strict prefix of an opaque field has a concrete extension to its width. -/
theorem opaque_cut (width : Std.Usize) (input : Bytes) :
    opaqueField width input = ok .Cut ↔
    ∃ word : Bytes, word.val.length = width.val ∧ input.val <+: word.val ∧ input ≠ word := by
  rw [(opaque_exact width input).2.1]
  constructor
  · intro short
    let tail := List.replicate (width.val - input.val.length) (0#u8)
    have len : (input.val ++ tail).length = width.val := by
      simp only [tail, List.length_append, List.length_replicate]
      omega
    have bound : (input.val ++ tail).length ≤ Usize.max := by
      rw [len, ← UScalar.max_USize_eq, ← UScalar.rMax_eq_max]
      exact width.hrBounds
    refine ⟨⟨input.val ++ tail, bound⟩, len, ⟨tail, rfl⟩, ?_⟩
    intro eq
    have same := congrArg (fun u : Bytes => u.val.length) eq
    change input.val.length = (input.val ++ tail).length at same
    omega
  · rintro ⟨word, len, pref, ne⟩
    have bound := pref.length_le
    by_contra! larger
    exact ne (Subtype.ext (pref.eq_of_length (by omega)))

/-- A schema denotes its language of complete byte words. -/
abbrev Schema := List Bytes

def Pref (schema : Schema) (input : Bytes) : Prop :=
  ∃ word ∈ schema, input.val <+: word.val

def PrefixFree (schema : Schema) : Prop :=
  ∀ x ∈ schema, ∀ y ∈ schema, x.val <+: y.val → x = y

def Matches (schema : Schema) (input : Bytes) (s : Prefix) : Prop :=
  ∃ word ∈ schema, check word input = ok s

/-- Every strict prefix has a cut witness, and every such witness extends. -/
theorem cut_exact (schema : Schema) (input : Bytes) :
    Matches schema input .Cut ↔ ∃ word ∈ schema, input.val <+: word.val ∧ input ≠ word := by
  simp only [Matches, fun word => (check_exact word input).2.1]

theorem whole_exact (schema : Schema) (input : Bytes) :
    Matches schema input .Whole ↔ input ∈ schema := by
  simp [Matches, fun word => (check_exact word input).1]

/-- Distinct witnesses cannot make a prefix-free input both whole and torn. -/
theorem whole_not_cut (schema : Schema) (free : PrefixFree schema) (input : Bytes)
    (whole : Matches schema input .Whole) : ¬ Matches schema input .Cut := by
  rw [whole_exact] at whole
  rw [cut_exact]
  rintro ⟨word, mem, pref, ne⟩
  exact ne (free input whole word mem pref)

def accepts (schema : Schema) (input : Bytes) : Bool :=
  schema.any fun word => match check word input with
    | .ok .Whole | .ok .Cut => true
    | _ => false

theorem accepts_iff (schema : Schema) (input : Bytes) :
    accepts schema input = true ↔ Pref schema input := by
  rw [accepts, List.any_eq_true, Pref]
  apply exists_congr
  intro word
  apply and_congr_right
  intro _
  obtain ⟨s, run, h⟩ := total word input
  rw [run]
  cases s with
  | Whole =>
    change input = word at h
    simp [h]
  | Cut => exact iff_of_true rfl h.1
  | Foreign => exact iff_of_false (by decide) h

/-- Four exclusive and exhaustive outcomes, including whole words and overlapping schemas. -/
theorem partition_exact (a b : Schema) (input : Bytes) :
    ∃ verdict, partition (accepts a input) (accepts b input) = ok verdict ∧
      (verdict = .OnlyFirst ↔ Pref a input ∧ ¬ Pref b input) ∧
      (verdict = .OnlySecond ↔ ¬ Pref a input ∧ Pref b input) ∧
      (verdict = .Ambiguous ↔ Pref a input ∧ Pref b input) ∧
      (verdict = .Neither ↔ ¬ Pref a input ∧ ¬ Pref b input) := by
  simp only [← accepts_iff]
  cases accepts a input <;> cases accepts b input <;> simp [partition]

/-- info: 'Anna.Prefixes.check_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_exact

/-- info: 'Anna.Prefixes.whole_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms whole_exact

/-- info: 'Anna.Prefixes.cut_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cut_exact

/-- info: 'Anna.Prefixes.whole_not_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms whole_not_cut

/-- info: 'Anna.Prefixes.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accepts_iff

/-- info: 'Anna.Prefixes.partition_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms partition_exact

/-- info: 'Anna.Prefixes.opaque_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opaque_exact

/-- info: 'Anna.Prefixes.opaque_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opaque_cut

end Anna.Prefixes

import Anna.UnionReads

/-! Plain names are literal UTF-8 bytes between quotes. Compare just
    the common length, leaving the value and all following bytes intact. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.prefix (Stop)
open anna.spelling Anna.Paths Anna.Spellings Anna.Quoted
open Anna.Integers (Input Reply)
open Anna.Search (Language comparable)

namespace Anna.Keys

abbrev Strip := core.result.Result Input Stop
abbrev Selection := core.result.Result Key Stop

def Compatible (word xs : Bytes) : Prop := word <+: xs ∨ xs <+: word

def Strips (word xs : Bytes) : Strip → Prop
  | .Ok rest => word ++ rest.val = xs
  | .Err .Cut => xs <+: word ∧ xs.length < word.length
  | .Err .Foreign => ¬Compatible word xs

private theorem take (x : Input) (n : Std.Usize) (le : n.val ≤ x.val.length) :
    ∃ t, core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := n } x = ok t ∧
      t.val = x.val.take n.val := by
  rw [core.slice.index.SliceIndexRangeToUsizeSlice.index, if_pos le]
  refine ⟨_, rfl, ?_⟩
  simp [List.slice]

private theorem overlap {x y : Bytes} (le : x.length ≤ y.length) :
    Compatible x y ↔ y.take x.length = x := by
  constructor
  · rintro (⟨zs, rfl⟩ | rev)
    · simp
    · rw [rev.eq_of_length (Nat.le_antisymm rev.length_le le)]
      simp
  · intro h
    exact .inl (by simpa only [h] using List.take_prefix x.length y)

private theorem compare_bytes (x y : Input) :
    ∃ same, core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y = ok same ∧
      (same ↔ x.val = y.val) := by
  obtain ⟨same, run, exact_⟩ := spec_imp_exists
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 x y (by
      intro a b
      simp [liftFun2]))
  exact ⟨_, run, by simpa [Slice.eq_iff] using exact_⟩

theorem strip_exact (word input : Input) :
    ∃ r, strip word input = ok r ∧ Strips word.val input.val r := by
  simp only [strip, core.slice.index.Slice.index]
  by_cases short : input.len < word.len
  · have lt : input.val.length < word.val.length := by simpa using short
    obtain ⟨x, get, front⟩ := take word input.len (by simpa using lt.le)
    obtain ⟨same, cmp, spec⟩ := compare_bytes x input
    rw [front, Slice.len_val, ← overlap lt.le] at spec
    simp only [short, ite_true, get, bind_tc_ok, cmp]
    cases same with
    | true =>
      have pre := (spec.mp rfl).resolve_right (fun rev => lt.not_ge rev.length_le)
      exact ⟨.Err .Cut, rfl, pre, lt⟩
    | false =>
      exact ⟨.Err .Foreign, rfl, fun h => Bool.false_ne_true (spec.mpr (Or.symm h))⟩
  · have le : word.val.length ≤ input.val.length := by simpa using short
    obtain ⟨x, get, front⟩ := take input word.len (by simpa using le)
    obtain ⟨same, cmp, spec⟩ := compare_bytes x word
    rw [front, Slice.len_val] at spec
    simp only [short, ite_false, get, bind_tc_ok, cmp]
    cases same with
    | true =>
      refine ⟨.Ok (input.drop word.len), ?_, ?_⟩
      · simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index, le]
      · change word.val ++ input.val.drop word.len.val = input.val
        have eq := List.take_append_drop word.val.length input.val
        rw [spec.mp rfl] at eq
        simpa
    | false =>
      exact ⟨.Err .Foreign, rfl, fun h => Bool.false_ne_true (spec.mpr ((overlap le).mp h))⟩

/-- info: 'Anna.Keys.strip_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strip_exact

private theorem before {a b xs : Bytes} {stop : Stop} (h : Strips a xs (.Err stop)) :
    Strips (a ++ b) xs (.Err stop) := by
  cases stop with
  | Cut =>
    exact ⟨h.1.trans (List.prefix_append a b), lt_of_lt_of_le h.2 (List.prefix_append a b).length_le⟩
  | Foreign =>
    rintro (p | p)
    · exact h (.inl ((List.prefix_append _ _).trans p))
    · exact h (comparable (List.prefix_append a b) p)

private theorem after {b ys : Bytes} {r : Strip} (a : Bytes) (h : Strips b ys r) :
    Strips (a ++ b) (a ++ ys) r := by
  cases r with
  | Ok tail =>
    change b ++ tail.val = ys at h
    change (a ++ b) ++ tail.val = a ++ ys
    rw [List.append_assoc, h]
  | Err stop =>
    cases stop with
    | Cut => exact ⟨Anna.Search.append_left a h.1, by simpa using h.2⟩
    | Foreign =>
      rintro (p | p)
      · exact h (.inl ((List.prefix_append_right_inj _).mp p))
      · exact h (.inr ((List.prefix_append_right_inj _).mp p))

open core.result.Result.Insts

/-- Compose two exact reads through Rust's early return on either stop. -/
private theorem chain {a b : Bytes} {p q : Input → Result Strip}
    (left : ∀ input, ∃ r, p input = ok r ∧ Strips a input.val r)
    (right : ∀ input, ∃ r, q input = ok r ∧ Strips b input.val r) (input : Input) :
    ∃ r, (do
      let read ← p input
      let cf ← CoreOpsTry.branch read
      match cf with
      | core.ops.control_flow.ControlFlow.Continue tail => q tail
      | core.ops.control_flow.ControlFlow.Break stop =>
        CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Input (core.convert.FromSame Stop) stop) = ok r ∧ Strips (a ++ b) input.val r := by
  obtain ⟨s, run, head⟩ := left input
  cases s with
  | Err stop =>
    exact ⟨.Err stop, by rw [run]; rfl, before head⟩
  | Ok tail =>
    obtain ⟨r, got, good⟩ := right tail
    change a ++ tail.val = input.val at head
    exact ⟨r, by rw [run]; exact got, by rw [← head]; exact after a good⟩

private def byte (b : Std.U8) : Input := Array.to_slice (Array.make 1#usize [b])

private theorem quoted_exact (label input : Input) :
    ∃ r, quoted label input = ok r ∧ Strips (wrap label.val) input.val r :=
  chain (strip_exact (byte quote))
    (chain (strip_exact label) (strip_exact (byte quote))) input

def header (label : Bytes) (comma : Bool) :=
  (if comma then [44#u8] else []) ++ wrap label ++ [58#u8]

private theorem member_exact (comma : Bool) (label input : Input) :
    ∃ r, member comma label input = ok r ∧ Strips (header label.val comma) input.val r := by
  cases comma with
  | false => exact chain (quoted_exact label) (strip_exact (byte 58#u8)) input
  | true =>
    exact chain (strip_exact (byte 44#u8))
      (chain (quoted_exact label) (strip_exact (byte 58#u8))) input

def Decision (required : Bool) (word xs : Bytes) : Selection → Prop
  | .Ok .Skip => required = false ∧ ¬Compatible word xs
  | .Ok (.Value start) => word ++ start.val = xs
  | .Err .Cut => xs <+: word ∧ xs.length < word.length
  | .Err .Foreign => required = true ∧ ¬Compatible word xs

theorem key_exact (comma required : Bool) (label input : Input) :
    ∃ r, key comma required label input = ok r ∧
      Decision required (header label.val comma) input.val r := by
  obtain ⟨r, run, head⟩ := member_exact comma label input
  simp only [key, run, bind_tc_ok]
  cases r with
  | Ok value => exact ⟨_, rfl, head⟩
  | Err stop =>
    cases stop with
    | Cut => exact ⟨_, rfl, head⟩
    | Foreign =>
      cases required <;> exact ⟨_, rfl, rfl, head⟩

/-- info: 'Anna.Keys.key_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms key_exact

private theorem report {w xs : Bytes} {r : Strip} (h : Strips w xs r)
    (plain : ¬ShapeReads.Numeric w) :
    ∃ result, reply r = ok result ∧ ShapeReads.Reads (fun x => x = w) xs result := by
  cases r with
  | Ok rest =>
    change w ++ rest.val = xs at h
    subst xs
    refine ⟨.Ok (some rest), rfl, ?_⟩
    rintro (_ | t)
    · simp [ShapeReads.Hit, ShapeReads.Match]
    · simp [ShapeReads.Hit, ShapeReads.Match, plain, Slice.eq_iff, eq_comm]
  | Err stop =>
    cases stop with
    | Cut =>
      obtain ⟨pre, lt⟩ := h
      refine ⟨.Ok none, rfl, ?_⟩
      rintro (_ | t)
      · simp [ShapeReads.Hit, ShapeReads.Match, plain, pre, lt]
      · apply iff_of_false (by simp)
        rintro ⟨_, rfl, eq, _⟩
        rw [← eq, List.length_append] at lt
        omega
    | Foreign =>
      refine ⟨.Err (), rfl, ?_⟩
      intro t
      apply iff_of_false (by simp)
      rintro ⟨_, rfl, m⟩
      cases t with
      | none => exact h (.inr m.1)
      | some tail => exact h (.inl ⟨_, m.1⟩)

theorem word_exact (literal input : Input) (plain : ¬ShapeReads.Numeric literal.val) :
    ∃ r, word literal input = ok r ∧
      ShapeReads.Reads (fun w => w = literal.val) input.val r := by
  obtain ⟨s, run, valid⟩ := strip_exact literal input
  simp only [word, run, bind_tc_ok]
  exact report valid plain

/-- info: 'Anna.Keys.word_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms word_exact

theorem named_exact (label input : Input) :
    ∃ r, named label input = ok r ∧
      ShapeReads.Reads (Names.Name label.val) input.val r := by
  obtain ⟨s, run, valid⟩ := quoted_exact label input
  simp only [named, run, bind_tc_ok]
  exact report valid (by simp [ShapeReads.Numeric, wrap, quote, Numbers.Digit])

/-- info: 'Anna.Keys.named_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms named_exact

theorem names_exact {S F : Type} {src : Source S F} {s : S} {names : Slice Str}
    (limits : Writers.Limits src) (built : Built src s)
    (kind : src.kind s = .Name names) (input : Input) :
    ∃ r, UnionReads.choose names (fun label => named label input) = ok r ∧
      ShapeReads.Reads (src.writes s) input.val r :=
  UnionReads.one_of limits built kind _ _ (fun label _ => named_exact label input)

/-- info: 'Anna.Keys.names_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms names_exact

end Anna.Keys

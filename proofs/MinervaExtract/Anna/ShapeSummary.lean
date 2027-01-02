import Anna.Spellings
import Anna.TextBound
import Anna.Limits

/-! Widths describe the writer after saturation. A real Rust slice is
    always shorter than the saturation sentinel. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.shape_summary Anna.Overlap Anna.Paths Anna.Search Anna.Spellings
open Anna.Quoted (wrap StringOf Hex)

namespace Anna.ShapeSummary

structure Measures (w : Width) (a : Language) : Prop where
  positive : 0 < w.longest.val
  upper : ∀ ⦃x⦄, a x → sat x.length ≤ w.longest.val
  peak : ∃ x, a x ∧ sat x.length = w.longest.val
  fixed : w.fixed = true → ∀ ⦃x⦄, a x → sat x.length = w.longest.val

variable {w v : Width} {a b : Language}

theorem bounds (h : Measures w a) {xs : Slice Std.U8} (value : a xs.val) :
    xs.val.length ≤ w.longest.val ∧ (w.fixed = true → xs.val.length = w.longest.val) := by
  have exact_ : sat xs.val.length = xs.val.length := by simpa using sat_val xs.len
  exact ⟨exact_ ▸ h.upper value, fun fixed => exact_ ▸ h.fixed fixed value⟩

/-- info: 'Anna.ShapeSummary.bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bounds

private theorem capped {n : Nat} (small : n ≤ 20) : sat n = n := by
  rw [sat, min_eq_right]
  scalar_tac

theorem boolean : Measures Width.BOOL Numerals.BoolWord := by
  unfold Width.BOOL
  refine ⟨by decide, ?_, ⟨_, .inr rfl, capped (by decide)⟩, by simp⟩
  rintro _ (rfl | rfl) <;> exact (min_le_right _ _).trans (by decide)

/-- info: 'Anna.ShapeSummary.boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boolean

theorem integer (signed : Bool) : Measures Width.INTEGER (Numerals.Integer signed) := by
  unfold Width.INTEGER
  have h := Numerals.integer_max signed
  obtain ⟨xs, pair, len⟩ := h.common rfl
  refine ⟨by decide, ?_, ⟨xs, pair.1, by rw [len, capped (by decide)]; rfl⟩, by simp⟩
  intro x value
  exact (min_le_right _ _).trans (h.upper ⟨value, value⟩ (List.prefix_refl x) (List.prefix_refl x))

/-- info: 'Anna.ShapeSummary.integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integer

private theorem positive {n : Nat} (pos : 0 < n) : 0 < sat n := by
  rw [sat, lt_min_iff]
  exact ⟨by scalar_tac, pos⟩

theorem text (n : Std.Usize) : ∃ out, Width.text n = ok out ∧ Measures out (StringOf n.val) := by
  obtain ⟨len, run, exact_⟩ := repeated_exact (m := 6) (sat_val 6#usize).symm (sat_val n).symm
  have computed : repeated 6#usize n = ok len := run
  have val := add exact_ sat_two
  obtain ⟨xs, written, size⟩ := Quoted.longest_text n.val
  simp only [Width.text, computed, bind_tc_ok, lift]
  refine ⟨_, rfl, ⟨by dsimp; rw [val]; exact positive (by omega), ?_,
    ⟨xs, written, by rw [size]; exact val.symm⟩, ?_⟩⟩
  · intro x s
    simp only [val]
    exact min_le_min_left _ (Quoted.length_bound s)
  · intro fixed x h
    have zero : n.val = 0 := by simpa [UScalar.eq_equiv] using fixed
    rw [zero] at h val
    cases x with
    | nil => cases h
    | cons b ys =>
      cases h.2 with
      | close => exact val.symm
      | more room => exact (room rfl).elim

/-- info: 'Anna.ShapeSummary.text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms text

private theorem quoted (n : Std.Usize) (live : ∃ x, a x)
    (size : ∀ x, a x → x.length = n.val + 2) :
    ∃ out, Width.quoted n = ok out ∧ Measures out a := by
  have val := add (sat_val n).symm sat_two
  obtain ⟨x, h⟩ := live
  simp only [Width.quoted, lift, bind_tc_ok]
  exact ⟨_, rfl, ⟨by dsimp; rw [val]; exact positive (by omega),
    fun y hy => le_of_eq (by rw [size y hy]; exact val.symm),
    ⟨x, h, by rw [size x h]; exact val.symm⟩, fun _ y hy => by rw [size y hy]; exact val.symm⟩⟩

theorem hex (n : Std.Usize) : ∃ out, Width.quoted n = ok out ∧ Measures out (Hex n.val) := by
  apply quoted
  · refine ⟨_, List.replicate n.val 48#u8, ?_, List.length_replicate, rfl⟩
    intro d mem
    rw [(List.mem_replicate.mp mem).2]
    exact .inl (by decide)
  · rintro _ ⟨ds, _, len, rfl⟩
    simp [wrap, len]

/-- info: 'Anna.ShapeSummary.hex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hex

theorem name_width (key : Str) :
    ∃ out, Width.quoted (Slice.len key) = ok out ∧ Measures out (Names.Name (raw key)) := by
  refine quoted _ ⟨_, rfl⟩ ?_
  intro x h
  rw [Names.Name] at h
  simp [h, wrap, raw]

/-- info: 'Anna.ShapeSummary.name_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms name_width

private theorem choice_step (w v : Width) :
    ∃ out, w.choice v = ok out ∧ out.longest.val = max w.longest.val v.longest.val ∧
      (out.fixed = true ↔ w.fixed = true ∧ v.fixed = true ∧
        (w.longest.val = 0 ∨ w.longest = v.longest)) := by
  simp only [Width.choice, longer, gt_iff_lt, UScalar.lt_equiv, UScalar.eq_equiv,
    show (0#usize).val = 0 by rfl]
  cases w.fixed <;> cases v.fixed <;> split_ifs <;> simp_all <;> omega

theorem choice (left : Measures w a) (right : Measures v b) :
    ∃ out, w.choice v = ok out ∧ Measures out (fun x => a x ∨ b x) := by
  obtain ⟨out, run, size, same⟩ := choice_step w v
  refine ⟨out, run, ⟨by have := left.positive; omega, ?_, ?_, ?_⟩⟩
  · rintro x (h | h)
    · exact (left.upper h).trans (by omega)
    · exact (right.upper h).trans (by omega)
  · rcases le_total w.longest.val v.longest.val with le | le
    · obtain ⟨x, h, len⟩ := right.peak
      exact ⟨x, .inr h, by omega⟩
    · obtain ⟨x, h, len⟩ := left.peak
      exact ⟨x, .inl h, by omega⟩
  · intro fixed x value
    obtain ⟨l, r, eq⟩ := same.mp fixed
    have equal := eq.resolve_left left.positive.ne'
    rw [size, equal, max_self]
    exact value.elim (fun h => (left.fixed l h).trans (by rw [equal])) (fun h => right.fixed r h)

/-- info: 'Anna.ShapeSummary.choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms choice

theorem nullable (child : Measures w a) :
    ∃ out, w.nullable = ok out ∧
      Measures out (fun x => x = [110#u8,117#u8,108#u8,108#u8] ∨ a x) := by
  have null : Measures ⟨4#usize, true⟩ (fun x => x = [110#u8,117#u8,108#u8,108#u8]) := by
    exact ⟨by decide, by rintro _ rfl; exact (capped (by decide)).le,
      ⟨_, rfl, capped (by decide)⟩, by rintro _ _ rfl; exact capped (by decide)⟩
  obtain ⟨out, run, h⟩ := choice child null
  exact ⟨out, run, by simpa only [or_comm] using h⟩

/-- info: 'Anna.ShapeSummary.nullable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nullable

variable {T : Type}

def choices (read : T → Result Width) (acc : Width) : List T → Result Width
  | [] => ok acc
  | x :: xs => do
    let item ← read x
    let next ← acc.choice item
    choices read next xs

def many (read : T → Result Width) (xs : List T) : Result Width := do
  let init ← Width.empty
  choices read init xs

theorem many_exact {read : T → Result Width} {lang : T → Language} {xs : List T}
    (live : xs ≠ []) (each : ∀ x ∈ xs, ∃ item, read x = ok item ∧ Measures item (lang x)) :
    ∃ out, many read xs = ok out ∧ Measures out (fun word => ∃ x ∈ xs, lang x word) := by
  have rest {ys : List T} (okEach : ∀ x ∈ ys, ∃ item, read x = ok item ∧ Measures item (lang x))
      {acc : Width} {prev : Language} (good : Measures acc prev) :
      ∃ out, choices read acc ys = ok out ∧
        Measures out (fun word => prev word ∨ ∃ x ∈ ys, lang x word) := by
    induction ys generalizing acc prev with
    | nil => exact ⟨acc, rfl, by simpa⟩
    | cons y ys ih =>
      obtain ⟨head, tail⟩ := List.forall_mem_cons.mp okEach
      obtain ⟨item, run, valid⟩ := head
      obtain ⟨next, step, h⟩ := choice good valid
      obtain ⟨out, finish, result⟩ := ih tail h
      exact ⟨out, by simp only [choices, run, step, bind_tc_ok, finish],
        by simpa only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc] using result⟩
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp each
    obtain ⟨item, run, h⟩ := head
    obtain ⟨out, finish, good⟩ := rest tail h
    have init : Width.choice ⟨0#usize, true⟩ item = ok item := by
      obtain ⟨len, fixed⟩ := item
      cases fixed <;> simp [Width.choice, longer, gt_iff_lt, UScalar.lt_equiv]
    exact ⟨out, by simp only [many, Width.empty, choices, run, init, bind_tc_ok, finish],
      by simpa only [List.mem_cons, or_and_right, exists_or, exists_eq_left] using good⟩

/-- info: 'Anna.ShapeSummary.many_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms many_exact

def names (xs : List Str) : Result Width := do
  let out ← many (fun k : Str => Width.quoted (Slice.len k)) xs
  out.names

theorem names_exact (xs : List Str) :
    Limits.Checked (names xs) (xs ≠ [])
      (fun out => Measures out (fun word => ∃ k ∈ xs, Names.Name (raw k) word)) := by
  by_cases live : xs ≠ []
  · obtain ⟨out, run, good⟩ := many_exact (lang := fun k => Names.Name (raw k))
      live (fun k _ => name_width k)
    have ne : out.longest ≠ 0#usize := fun eq => good.positive.ne' (congrArg UScalar.val eq)
    refine .inl ⟨live, out, ?_, good⟩
    rw [names, run, bind_tc_ok]
    simp only [Width.names, massert, bne_iff_ne, ne_eq, ne, not_false_eq_true, ite_true, bind_tc_ok]
  · rw [not_ne_iff.mp live]
    exact .inr ⟨by simp, by simp [names, many, Width.empty, choices, Width.names, massert]⟩

/-- info: 'Anna.ShapeSummary.names_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms names_exact

/-- A union first computes the maximum, then tests fixed widths only
    until the first mismatch. -/
def maximum (width : T → Width) (hi : Std.Usize) : List T → Result Std.Usize
  | [] => ok hi
  | x :: xs => do
    let next ← longer hi (width x).longest
    maximum width next xs

def uniform (width : T → Width) (hi : Std.Usize) : List T → Result Bool
  | [] => ok true
  | x :: xs => do
    let step ← (width x).fixed_at hi
    if step then uniform width hi xs else ok false

def alternatives (width : T → Width) (xs : List T) : Result Width := do
  let hi ← maximum width 0#usize xs
  let fixed ← uniform width hi xs
  ok ⟨hi, fixed⟩

private theorem highest (width : T → Width) (hi : Std.Usize) (xs : List T) :
    ∃ n, maximum width hi xs = ok n ∧ hi.val ≤ n.val ∧
      (∀ x ∈ xs, (width x).longest.val ≤ n.val) ∧
      (n = hi ∨ ∃ x ∈ xs, (width x).longest = n) := by
  induction xs generalizing hi with
  | nil => exact ⟨hi, rfl, le_rfl, by simp, .inl rfl⟩
  | cons x xs ih =>
    have step : ∃ k, longer hi (width x).longest = ok k ∧ hi.val ≤ k.val ∧
        (width x).longest.val ≤ k.val ∧ (k = hi ∨ k = (width x).longest) := by
      simp only [longer, gt_iff_lt, UScalar.lt_equiv]
      split <;> exact ⟨_, rfl, by omega, by omega, by simp⟩
    obtain ⟨k, incr, le, bound, origin⟩ := step
    obtain ⟨n, done, increase, rest, source⟩ := ih k
    refine ⟨n, by simp only [maximum, incr, bind_tc_ok, done], le.trans increase,
      List.forall_mem_cons.mpr ⟨bound.trans increase, rest⟩, ?_⟩
    rcases source with rfl | ⟨y, mem, eq⟩
    · exact origin.elim Or.inl fun eq => .inr ⟨x, List.mem_cons_self, eq.symm⟩
    · exact .inr ⟨y, List.mem_cons_of_mem _ mem, eq⟩

private theorem check (width : T → Width) (hi : Std.Usize) (xs : List T) :
    ∃ v, uniform width hi xs = ok v ∧
      (v = true ↔ ∀ x ∈ xs, (width x).fixed = true ∧ (width x).longest = hi) := by
  induction xs with
  | nil => exact ⟨true, rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨v, done, exact_⟩ := ih
    have step : ∃ b, (width x).fixed_at hi = ok b ∧
        (b = true ↔ (width x).fixed = true ∧ (width x).longest = hi) := by
      cases eq : (width x).fixed <;> simp only [Width.fixed_at, eq, Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨_, rfl, by simp⟩
    obtain ⟨b, test, val⟩ := step
    simp only [uniform, test, bind_tc_ok, List.forall_mem_cons, ← val, ← exact_]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, done] <;> exact ⟨_, rfl, by simp⟩

theorem alternatives_exact {width : T → Width} {lang : T → Language} {xs : List T}
    (live : xs ≠ []) (each : ∀ x ∈ xs, Measures (width x) (lang x)) :
    ∃ out, alternatives width xs = ok out ∧
      Measures out (fun word => ∃ x ∈ xs, lang x word) := by
  obtain ⟨n, run, _, upper, atMax⟩ := highest width 0#usize xs
  obtain ⟨v, done, fixed⟩ := check width n xs
  obtain ⟨x, mem⟩ := List.exists_mem_of_ne_nil xs live
  have pos := lt_of_lt_of_le (each x mem).positive (upper x mem)
  refine ⟨⟨n, v⟩, by simp only [alternatives, run, done, bind_tc_ok], ⟨pos, ?_, ?_, ?_⟩⟩
  · rintro w ⟨y, h, good⟩
    exact ((each y h).upper good).trans (upper y h)
  · obtain ⟨y, h, eq⟩ := atMax.resolve_left (fun eq => pos.ne' (congrArg UScalar.val eq))
    obtain ⟨word, written, size⟩ := (each y h).peak
    exact ⟨_, ⟨y, h, written⟩, by rw [size, eq]⟩
  · rintro same w ⟨y, h, good⟩
    obtain ⟨yes, eq⟩ := fixed.mp same y h
    exact ((each y h).fixed yes good).trans (congrArg UScalar.val eq)

/-- info: 'Anna.ShapeSummary.alternatives_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alternatives_exact

def opening (stored : T → Std.U8) : anna.kind.Opening T → Result Std.U8
  | .Known mask => ok mask
  | .Nullable mask v => merge mask (stored v)
  | .Alternatives vs => vs.val.foldlM (fun m v => merge m (stored v)) 0#u8

theorem opening_exact (stored : T → Std.U8) (o : anna.kind.Opening T) :
    opening stored o = ok (Tokens.resolve stored o) := by
  cases o with
  | Known | Nullable => rfl
  | Alternatives vs =>
    suffices ∀ (xs : List T) (acc : Std.U8),
        xs.foldlM (fun m v => merge m (stored v)) acc =
          ok (xs.foldl (fun m v => m ||| stored v) acc) from this vs.val _
    intro xs acc
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih => exact ih _

/-- info: 'Anna.ShapeSummary.opening_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opening_exact

end Anna.ShapeSummary

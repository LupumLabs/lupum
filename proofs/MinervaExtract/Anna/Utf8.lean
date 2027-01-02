import Anna.Ascii

/-! RFC 3629, section 4. All bounds below are inclusive. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result ControlFlow WP
open anna.utf8 anna.prefix

namespace Anna.Utf8

abbrev Byte := Std.U8
abbrev Bytes := List Byte

abbrev Between (lo hi : Nat) (x : Byte) : Prop := lo ≤ x.val ∧ x.val ≤ hi
abbrev Trail := Between 0x80 0xbf

def Three (a b : Byte) : Prop :=
  (a.val = 0xe0 ∧ Between 0xa0 0xbf b) ∨
  (Between 0xe1 0xec a ∧ Trail b) ∨
  (a.val = 0xed ∧ Between 0x80 0x9f b) ∨
  (Between 0xee 0xef a ∧ Trail b)

def Four (a b : Byte) : Prop :=
  (a.val = 0xf0 ∧ Between 0x90 0xbf b) ∨
  (Between 0xf1 0xf3 a ∧ Trail b) ∨
  (a.val = 0xf4 ∧ Between 0x80 0x8f b)

/-- Concatenation of whole scalar encodings. -/
inductive Text : Bytes → Prop
  | empty : Text []
  | one {a : Byte} {xs : Bytes} : a.val ≤ 0x7f → Text xs → Text (a :: xs)
  | two {a b : Byte} {xs : Bytes} : Between 0xc2 0xdf a → Trail b → Text xs →
      Text (a :: b :: xs)
  | three {a b c : Byte} {xs : Bytes} : Three a b → Trail c → Text xs →
      Text (a :: b :: c :: xs)
  | four {a b c d : Byte} {xs : Bytes} : Four a b → Trail c → Trail d → Text xs →
      Text (a :: b :: c :: d :: xs)

private def one : Bytes → Prop
  | [] => False
  | b :: xs => Trail b ∧ Text xs

private def two (lo hi : Nat) : Bytes → Prop
  | [] => False
  | b :: xs => Between lo hi b ∧ one xs

private def three (lo hi : Nat) : Bytes → Prop
  | [] => False
  | b :: xs => Between lo hi b ∧ two 0x80 0xbf xs

/-- The suffixes that discharge the outstanding scalar and give whole text. -/
def Residual : Tail → Bytes → Prop
  | .Ready => Text
  | .One => one
  | .Two => two 0x80 0xbf
  | .Three => three 0x80 0xbf
  | .AfterE0 => two 0xa0 0xbf
  | .AfterEd => two 0x80 0x9f
  | .AfterF0 => three 0x90 0xbf
  | .AfterF4 => three 0x80 0x8f

private theorem head (a : Byte) (xs : Bytes) : Text (a :: xs) ↔
    (a.val ≤ 0x7f ∧ Text xs) ∨
    (Between 0xc2 0xdf a ∧ one xs) ∨
    (a.val = 0xe0 ∧ two 0xa0 0xbf xs) ∨
    (Between 0xe1 0xec a ∧ two 0x80 0xbf xs) ∨
    (a.val = 0xed ∧ two 0x80 0x9f xs) ∨
    (Between 0xee 0xef a ∧ two 0x80 0xbf xs) ∨
    (a.val = 0xf0 ∧ three 0x90 0xbf xs) ∨
    (Between 0xf1 0xf3 a ∧ three 0x80 0xbf xs) ∨
    (a.val = 0xf4 ∧ three 0x80 0x8f xs) := by
  constructor
  · intro h
    cases h with
    | one bound text => exact .inl ⟨bound, text⟩
    | two bound trail text => exact .inr (.inl ⟨bound, trail, text⟩)
    | three start trail text =>
      refine .inr (.inr ?_)
      rcases start with h | h | h | h
      · exact .inl ⟨h.1, h.2, trail, text⟩
      · exact .inr (.inl ⟨h.1, h.2, trail, text⟩)
      · exact .inr (.inr (.inl ⟨h.1, h.2, trail, text⟩))
      · exact .inr (.inr (.inr (.inl ⟨h.1, h.2, trail, text⟩)))
    | four start t u text =>
      refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
      rcases start with h | h | h
      · exact .inl ⟨h.1, h.2, t, u, text⟩
      · exact .inr (.inl ⟨h.1, h.2, t, u, text⟩)
      · exact .inr (.inr ⟨h.1, h.2, t, u, text⟩)
  · have make3 (lo hi : Nat) (p : ∀ b, Between lo hi b → Three a b)
        (t : two lo hi xs) : Text (a :: xs) := by
      match xs with
      | [] => exact False.elim t
      | [_] => exact False.elim t.2
      | _ :: _ :: _ => exact .three (p _ t.1) t.2.1 t.2.2
    have make4 (lo hi : Nat) (p : ∀ b, Between lo hi b → Four a b)
        (t : three lo hi xs) : Text (a :: xs) := by
      match xs with
      | [] => exact False.elim t
      | [_] => exact False.elim t.2
      | [_, _] => exact False.elim t.2.2
      | _ :: _ :: _ :: _ => exact .four (p _ t.1) t.2.1 t.2.2.1 t.2.2.2
    rintro (⟨h, t⟩ | ⟨h, t⟩ | ⟨h, t⟩ | ⟨h, t⟩ | ⟨h, t⟩ | ⟨h, t⟩ |
      ⟨h, t⟩ | ⟨h, t⟩ | ⟨h, t⟩)
    · exact .one h t
    · match xs with
      | [] => exact False.elim t
      | b :: ys => exact .two h t.1 t.2
    · exact make3 _ _ (fun _ p => .inl ⟨h, p⟩) t
    · exact make3 _ _ (fun _ p => .inr (.inl ⟨h, p⟩)) t
    · exact make3 _ _ (fun _ p => .inr (.inr (.inl ⟨h, p⟩))) t
    · exact make3 _ _ (fun _ p => .inr (.inr (.inr ⟨h, p⟩))) t
    · exact make4 _ _ (fun _ p => .inl ⟨h, p⟩) t
    · exact make4 _ _ (fun _ p => .inr (.inl ⟨h, p⟩)) t
    · exact make4 _ _ (fun _ p => .inr (.inr ⟨h, p⟩)) t

private theorem padding (n : Nat) : Text (List.replicate n (0#u8)) := by
  induction n with
  | zero => exact .empty
  | succ n ih => rw [List.replicate_succ]; exact .one (by decide) ih

def need : Tail → Nat
  | .Ready => 0
  | .One => 1
  | .Two | .AfterE0 | .AfterEd => 2
  | .Three | .AfterF0 | .AfterF4 => 3

private theorem oneRoom (xs : Bytes) (h : one xs) : 1 ≤ xs.length := by
  cases xs with
  | nil => exact False.elim h
  | cons b xs => simp

private theorem twoRoom (lo hi : Nat) (xs : Bytes) (h : two lo hi xs) : 2 ≤ xs.length := by
  cases xs with
  | nil => exact False.elim h
  | cons b xs => exact Nat.succ_le_succ (oneRoom _ h.2)

private theorem threeRoom (lo hi : Nat) (xs : Bytes) (h : three lo hi xs) : 3 ≤ xs.length := by
  cases xs with
  | nil => exact False.elim h
  | cons b xs => exact Nat.succ_le_succ (twoRoom _ _ _ h.2)

private theorem minimum (s : Tail) (xs : Bytes) (h : Residual s xs) : need s ≤ xs.length := by
  cases s <;> first | exact Nat.zero_le _ | exact oneRoom _ h | exact twoRoom _ _ _ h |
    exact threeRoom _ _ _ h

theorem complete (s : Tail) (n : Nat) (room : need s ≤ n) :
    ∃ xs, xs.length = n ∧ Residual s xs := by
  let rest := List.replicate (n - need s) (0#u8)
  have len : rest.length = n - need s := List.length_replicate
  have text : Text rest := padding _
  have oneOk : one ((128#u8) :: rest) := ⟨by decide, text⟩
  have twoOk : two 0x80 0xbf ((128#u8) :: (128#u8) :: rest) := ⟨by decide, oneOk⟩
  cases s <;> simp only [need] at len room
  · exact ⟨rest, by omega, text⟩
  · exact ⟨128#u8 :: rest, by simp [len]; omega, oneOk⟩
  · exact ⟨128#u8 :: 128#u8 :: rest, by simp [len]; omega, twoOk⟩
  · exact ⟨128#u8 :: 128#u8 :: 128#u8 :: rest, by simp [len]; omega, by decide, twoOk⟩
  · exact ⟨160#u8 :: 128#u8 :: rest, by simp [len]; omega, by decide, oneOk⟩
  · exact ⟨128#u8 :: 128#u8 :: rest, by simp [len]; omega, by decide, oneOk⟩
  · exact ⟨144#u8 :: 128#u8 :: 128#u8 :: rest, by simp [len]; omega, by decide, twoOk⟩
  · exact ⟨128#u8 :: 128#u8 :: 128#u8 :: rest, by simp [len]; omega, by decide, twoOk⟩

/-- info: 'Anna.Utf8.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms complete

theorem room_exact (s : Tail) (room : Nat) :
    ∃ k, Tail.missing s = ok k ∧ (k.val ≤ room ↔
      ∃ xs, xs.length = room ∧ Residual s xs) := by
  obtain ⟨k, run, val⟩ : ∃ k, Tail.missing s = ok k ∧ k.val = need s := by
    cases s <;> simp [Tail.missing, need]
  refine ⟨_, run, ?_⟩
  rw [val]
  constructor
  · exact complete _ _
  · rintro ⟨xs, rfl, done⟩
    exact minimum _ _ done


/-- info: 'Anna.Utf8.room_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms room_exact

def Follows : Option Tail → Bytes → Prop
  | none => fun _ => False
  | some s => Residual s

private theorem lead (b : Byte) :
    ∃ q, Tail.lead b = ok q ∧ ∀ xs, Text (b :: xs) ↔ Follows q xs := by
  unfold Tail.lead
  simp only [UScalar.eq_equiv, UScalar.le_equiv, UScalar.lt_equiv]
  split_ifs <;> refine ⟨_, rfl, ?_⟩ <;> intro xs
  all_goals
    rw [head]
    simp [Follows, Residual, Between] at *
    grind only

/-- A rejected byte has no valid continuation, even with unlimited room. -/
theorem step_exact (s : Tail) (b : Byte) :
    ∃ q, s.step b = ok q ∧ ∀ xs, Residual s (b :: xs) ↔ Follows q xs := by
  cases s with
  | Ready => exact lead b
  | _ =>
    simp only [Tail.step, UScalar.le_equiv]
    split_ifs <;> refine ⟨_, rfl, ?_⟩ <;> intro xs
    all_goals
      simp [Residual, Follows, three, two, one, Trail, Between] at *
      grind only

/-- info: 'Anna.Utf8.step_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_exact

private theorem skip {xs : Bytes} (ascii : Ascii.All xs) (ys : Bytes) :
    Text (xs ++ ys) ↔ Text ys := by
  induction xs with
  | nil => exact Iff.rfl
  | cons b xs ih =>
    have low := ascii b List.mem_cons_self
    have rest : Ascii.All xs := fun x hx => ascii x (List.mem_cons_of_mem _ hx)
    rw [List.cons_append, head, ← ih rest]
    unfold Between
    grind only

private theorem walk (initial : Tail) (bytes : Slice Byte) :
    ∃ q, initial.through_loop bytes 0#usize = ok q ∧
      ∀ xs, Residual initial (bytes.val ++ xs) ↔ Follows q xs := by
  let inv := fun (st : Tail × Std.Usize) =>
    st.2.val ≤ bytes.val.length ∧ ∀ xs, Residual initial (bytes.val ++ xs) ↔
      Residual st.1 (bytes.val.drop st.2.val ++ xs)
  suffices run : initial.through_loop bytes 0#usize
      ⦃ q => ∀ xs, Residual initial (bytes.val ++ xs) ↔ Follows q xs ⦄ from spec_imp_exists run
  unfold Tail.through_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun s => bytes.val.length - s.2.val)
  · rintro ⟨s, i⟩ ⟨le, residual⟩
    change i.val ≤ bytes.val.length at le
    change ∀ xs, Residual initial (bytes.val ++ xs) ↔
      Residual s (bytes.val.drop i.val ++ xs) at residual
    simp only [Tail.through_loop.body]
    by_cases more : i < bytes.len
    · have lt : i.val < bytes.val.length := by simpa using more
      obtain ⟨b, read, bv⟩ := spec_imp_exists (bytes.index_usize_spec i lt)
      obtain ⟨q, step, transition⟩ := step_exact s b
      have rest (xs : Bytes) : Residual initial (bytes.val ++ xs) ↔
          Follows q (bytes.val.drop (i.val + 1) ++ xs) := by
        rw [residual, List.drop_eq_getElem_cons lt, ← bv, List.cons_append, transition]
      simp only [more, ite_true, read, step, bind_tc_ok]
      cases q with
      | none =>
        simp only [spec_ok]
        exact rest
      | some next =>
        obtain ⟨j, inc, value⟩ := spec_imp_exists
          (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have succ : j.val = i.val + 1 := by simpa using value
        simp only [inc, bind_tc_ok, spec_ok]
        refine ⟨⟨by change j.val ≤ bytes.val.length; omega, ?_⟩, by omega⟩
        change ∀ xs, Residual initial (bytes.val ++ xs) ↔ Residual next (bytes.val.drop j.val ++ xs)
        rw [succ]
        exact rest
    · have last : bytes.val.length ≤ i.val := by simpa using more
      simp only [more, ite_false, spec_ok]
      simpa only [List.drop_eq_nil_of_le last, List.nil_append, Follows] using residual
  · simp [inv]

/-- A block may begin or end inside a scalar. The state carries exactly
    the constraints on every possible continuation, even across ASCII. -/
theorem through_exact (s : Tail) (bytes : Slice Byte) :
    ∃ q, s.through bytes = ok q ∧ ∀ xs, Residual s (bytes.val ++ xs) ↔ Follows q xs := by
  obtain ⟨q, run, next⟩ := walk s bytes
  cases s with
  | Ready =>
    obtain ⟨b, look, all⟩ := Ascii.block_exact bytes
    cases b with
    | false => exact ⟨q, by simp [Tail.through, look, run], next⟩
    | true => exact ⟨some .Ready, by simp [Tail.through, look], skip (all.mp rfl)⟩
  | _ => exact ⟨q, by simp [Tail.through, run], next⟩

/-- info: 'Anna.Utf8.through_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms through_exact

def Classification (bytes : Bytes) (room : Nat) (p : Prefix) : Prop :=
  (p = .Whole ↔ Text bytes) ∧
  (p ≠ .Foreign ↔ ∃ xs, xs.length = room ∧ Text (bytes ++ xs))

/-- A whole text has no pending bytes. An unfinished final scalar can
    only be a cut when enough space remains to finish the scalar. -/
theorem classify_exact (bytes : Slice Byte) (room : Std.Usize) :
    ∃ p, classify bytes room = ok p ∧ Classification bytes.val room.val p := by
  let inv := fun (st : Tail × Std.Usize) =>
    st.2.val ≤ bytes.val.length ∧ ∀ xs, Text (bytes.val ++ xs) ↔
      Residual st.1 (bytes.val.drop st.2.val ++ xs)
  suffices run : classify bytes room ⦃ p => Classification bytes.val room.val p ⦄
    from spec_imp_exists run
  unfold classify classify_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun s => bytes.val.length - s.2.val)
  · rintro ⟨s, i⟩ ⟨le, residual⟩
    change i.val ≤ bytes.val.length at le
    change ∀ xs, Text (bytes.val ++ xs) ↔ Residual s (bytes.val.drop i.val ++ xs) at residual
    simp only [classify_loop.body]
    by_cases more : i < bytes.len
    · have lt : i.val < bytes.val.length := by simpa using more
      obtain ⟨j, slice, bound, get, val, _, split, _⟩ := Ascii.next_block bytes i lt
      obtain ⟨q, run, transition⟩ := through_exact s slice
      have rest (xs : Bytes) : Text (bytes.val ++ xs) ↔
          Follows q (bytes.val.drop j.val ++ xs) := by
        rw [residual, split, List.append_assoc, transition]
      simp only [more, ite_true, bound, get, run, bind_tc_ok]
      cases q with
      | none =>
        simp only [spec_ok]
        have never (xs : Bytes) : ¬Text (bytes.val ++ xs) := fun h => (rest xs).mp h
        have bad : ¬Text bytes.val := by simpa using never []
        simp [Classification, never, bad]
      | some next =>
        simp only [spec_ok]
        exact ⟨⟨by change j.val ≤ bytes.val.length; omega, rest⟩, by omega⟩
    · have last : i.val = bytes.val.length := by
        have : bytes.val.length ≤ i.val := by simpa using more
        omega
      obtain ⟨k, missing, fit⟩ := room_exact s room.val
      obtain ⟨j, jRun, zero⟩ := room_exact s 0
      rw [missing] at jRun
      cases jRun
      simp only [last, List.drop_length, List.nil_append] at residual
      have whole : k = 0#usize ↔ Text bytes.val := by
        rw [UScalar.eq_equiv]
        simpa [← residual] using zero
      have fits : k ≤ room ↔ ∃ xs, xs.length = room.val ∧ Text (bytes.val ++ xs) := by
        rw [UScalar.le_equiv]
        simpa only [residual] using fit
      simp only [more, ite_false, missing, bind_tc_ok]
      by_cases done : k = 0#usize
      · have le : k ≤ room := by simp [done]
        simp [done, Classification, whole.mp done, fits.mp le]
      · by_cases roomLeft : k ≤ room <;>
          simp [done, roomLeft, Classification, ← whole, ← fits]
  · simp [inv, Residual]

/-- info: 'Anna.Utf8.classify_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classify_exact

/-- A byte prefix is accepted precisely when it extends to a complete
    sequence of RFC 3629 scalars of the prescribed byte length. -/
theorem accepts_exact (bytes : Slice Byte) (room : Std.Usize) :
    ∃ accepted, accepts bytes room = ok accepted ∧
      (accepted = true ↔ ∃ xs, xs.length = room.val ∧ Text (bytes.val ++ xs)) := by
  obtain ⟨p, run, _, fit⟩ := classify_exact bytes room
  cases p <;> simp [accepts, run, ← fit]

/-- info: 'Anna.Utf8.accepts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accepts_exact

private theorem residual_of (bytes : Bytes) (s : Tail) :
    ∃ q, ∀ xs, Residual s (bytes ++ xs) ↔ Follows q xs := by
  induction bytes generalizing s with
  | nil => exact ⟨some s, fun _ => Iff.rfl⟩
  | cons b bytes ih =>
    obtain ⟨q, _, transition⟩ := step_exact s b
    cases q with
    | none => exact ⟨none, fun xs => transition (bytes ++ xs)⟩
    | some next =>
      obtain ⟨last, eq⟩ := ih next
      exact ⟨last, fun xs => (transition (bytes ++ xs)).trans (eq xs)⟩

/-- Three spare bytes suffice exactly when some continuation exists. -/
theorem prefix_exact (bytes : Slice Byte) :
    ∃ b, accepts bytes 3#usize = ok b ∧ (b = true ↔ ∃ xs, Text (bytes.val ++ xs)) := by
  obtain ⟨b, run, exactRoom⟩ := accepts_exact bytes 3#usize
  refine ⟨b, run, exactRoom.trans ⟨fun ⟨xs, _, h⟩ => ⟨xs, h⟩, ?_⟩⟩
  rintro ⟨xs, valid⟩
  obtain ⟨q, eq⟩ := residual_of bytes.val .Ready
  cases q with
  | none => exact False.elim ((eq xs).mp valid)
  | some s =>
    obtain ⟨ys, len, done⟩ := complete s 3 (by cases s <;> decide)
    exact ⟨ys, len, (eq ys).mpr done⟩

/-- info: 'Anna.Utf8.prefix_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_exact

/-- JSON preflight. Only malformed input lacks a continuation. -/
theorem classify_text (bytes : Slice Byte) :
    ∃ p, classify bytes 3#usize = ok p ∧
      (p = .Whole ↔ Text bytes.val) ∧
      (p = .Cut ↔ ¬Text bytes.val ∧ ∃ xs, Text (bytes.val ++ xs)) ∧
      (p = .Foreign ↔ ¬∃ xs, Text (bytes.val ++ xs)) := by
  obtain ⟨p, run, whole, fit⟩ := classify_exact bytes 3#usize
  obtain ⟨b, hb, bounded⟩ := accepts_exact bytes 3#usize
  obtain ⟨c, hc, any⟩ := prefix_exact bytes
  rw [hb] at hc
  cases hc
  have extension := fit.trans (bounded.symm.trans any)
  refine ⟨p, run, whole, ?_⟩
  rw [← whole, ← extension]
  cases p <;> simp

/-- info: 'Anna.Utf8.classify_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms classify_text

/-- With no spare byte the input itself must be complete. -/
theorem whole_exact (bytes : Slice Byte) :
    ∃ b, accepts bytes 0#usize = ok b ∧ (b = true ↔ Text bytes.val) := by
  obtain ⟨b, run, eq⟩ := accepts_exact bytes 0#usize
  exact ⟨b, run, by simpa using eq⟩

/-- info: 'Anna.Utf8.whole_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms whole_exact

/-- Byte count of the scalar beginning with a valid lead byte. -/
def width (a : Byte) : Nat :=
  if a.val ≤ 0x7f then 1 else if a.val ≤ 0xdf then 2 else if a.val ≤ 0xef then 3 else 4

private theorem width_two {a : Byte} (bound : Between 0xc2 0xdf a) : width a = 2 := by
  unfold Between at bound
  unfold width
  split_ifs <;> omega

private theorem width_three {a b : Byte} (bound : Three a b) : width a = 3 := by
  unfold Three Trail Between at bound
  unfold width
  split_ifs <;> omega

private theorem width_four {a b : Byte} (bound : Four a b) : width a = 4 := by
  unfold Four Trail Between at bound
  unfold width
  split_ifs <;> omega

private theorem first_scalar {a : Byte} {ys : Bytes} (h : Text (a :: ys)) :
    width a ≤ 1 + ys.length ∧ Text (ys.drop (width a - 1)) ∧
    ∀ zs, Text zs → Text (a :: (ys.take (width a - 1) ++ zs)) := by
  cases h with
  | one bound text =>
    simp only [width, if_pos bound]
    exact ⟨by omega, text, fun _ valid => .one bound valid⟩
  | two bound trail text =>
    have count := width_two bound
    rw [count]
    exact ⟨by simp; omega, text, fun _ valid => .two bound trail valid⟩
  | three bound trail text =>
    have count := width_three bound
    rw [count]
    exact ⟨by simp; omega, text, fun _ valid => .three bound trail valid⟩
  | four bound trail other text =>
    have count := width_four bound
    rw [count]
    exact ⟨by simp; omega, text, fun _ valid => .four bound trail other valid⟩

/-- Splitting at a scalar boundary leaves two independent texts. -/
theorem text_append {xs : Bytes} (good : Text xs) (ys : Bytes) :
    Text (xs ++ ys) ↔ Text ys := by
  induction good with
  | empty => exact Iff.rfl
  | @one a xs bound text ih =>
    have count : width a = 1 := if_pos bound
    exact ⟨fun h => ih.mp (by simpa [count] using (first_scalar h).2.1),
      fun h => .one bound (ih.mpr h)⟩
  | @two a b xs bound trail text ih =>
    have count := width_two bound
    exact ⟨fun h => ih.mp (by simpa [count] using (first_scalar h).2.1),
      fun h => .two bound trail (ih.mpr h)⟩
  | @three a b c xs bound trail text ih =>
    have count := width_three bound
    exact ⟨fun h => ih.mp (by simpa [count] using (first_scalar h).2.1),
      fun h => .three bound trail (ih.mpr h)⟩
  | @four a b c d xs bound trail other text ih =>
    have count := width_four bound
    exact ⟨fun h => ih.mp (by simpa [count] using (first_scalar h).2.1),
      fun h => .four bound trail other (ih.mpr h)⟩

/-- info: 'Anna.Utf8.text_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms text_append

/-- The last partial scalar starts immediately after `done`. The visible
    part must itself be valid, independently of the field length. -/
theorem width_exact (bytes : Slice Byte) (limit : Std.Usize) (done : Bytes)
    (a : Byte) (part : Bytes) (split : bytes.val = done ++ a :: part)
    (valid : Text done) (possible : ∃ xs, Text (a :: (part ++ xs)))
    (partialScalar : 1 + part.length < width a) (fits : bytes.val.length ≤ limit.val) :
    ∃ room b, limit - bytes.len = ok room ∧ accepts bytes room = ok b ∧
      (b = true ↔ width a ≤ limit.val - done.length) := by
  obtain ⟨room, sub, count, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := limit) (y := bytes.len) (by simpa using fits))
  have n : room.val = limit.val - bytes.val.length := by simpa using count
  obtain ⟨b, run, eq⟩ := accepts_exact bytes room
  refine ⟨room, b, sub, run, eq.trans ?_⟩
  have len : bytes.val.length = done.length + (part.length + 1) := by simp [split]
  simp only [split, List.append_assoc, text_append valid, List.cons_append]
  constructor
  · rintro ⟨xs, size, text⟩
    have bound := (first_scalar text).1
    rw [List.length_append] at bound
    omega
  · intro enough
    obtain ⟨xs, h⟩ := possible
    obtain ⟨bound, _, join⟩ := first_scalar h
    rw [List.length_append] at bound
    let k := width a - 1 - part.length
    have take : (part ++ xs).take (width a - 1) = part ++ xs.take k := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    have result := join _ (padding (room.val - k))
    rw [take, List.append_assoc] at result
    refine ⟨_, ?_, result⟩
    simp [k]
    omega

/-- info: 'Anna.Utf8.width_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms width_exact

end Anna.Utf8

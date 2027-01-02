import Anna.TextBound

/-! Lowercase hex strings use exactly one byte per character.
    No multibyte character or escape can match a hex digit. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.common Anna.Paths Anna.Pairs Anna.Overlap
open Anna.Characters Anna.Strings

namespace Anna.Quoted

def Digits (xs : Bytes) : Prop := ∀ d ∈ xs, Escapes.Hex d

def Hex (n : Nat) (xs : Bytes) : Prop :=
  ∃ ds, Digits ds ∧ ds.length = n ∧ wrap ds = xs

theorem hex_char {d : Std.U8} (h : Escapes.Hex d) : Character [d] := by
  unfold Escapes.Hex at h
  have ascii : d.val ≤ 127 := by omega
  exact .inl ⟨by unfold Raw; omega, .one ascii .empty, d, [], rfl,
    by simp [Utf8.width, ascii]⟩

/-- info: 'Anna.Quoted.hex_char' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hex_char

theorem digits_cons {d : Std.U8} {ds : Bytes} :
    Digits (d :: ds) ↔ Escapes.Hex d ∧ Digits ds := by
  simp [Digits]

/-- info: 'Anna.Quoted.digits_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms digits_cons

theorem hex_string {ds : Bytes} {m : Nat} (h : Digits ds) (fits : ds.length ≤ m) :
    StringOf m (wrap ds) := by
  refine ⟨rfl, ?_⟩
  induction ds generalizing m with
  | nil => exact .close
  | cons d ds ih =>
    obtain ⟨head, rest⟩ := digits_cons.mp h
    cases m with
    | zero => simp at fits
    | succ m =>
      exact Body.more (cap := some (m + 1)) (x := [d]) (xs := ds ++ [quote])
        (by simp) (hex_char head) (ih rest (Nat.le_of_succ_le_succ fits))

/-- info: 'Anna.Quoted.hex_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hex_string

private theorem short {m : Nat} {ds xs z : Bytes} (h : Digits ds)
    (longer : m < ds.length) (text : Body (some m) xs)
    (l : z <+: xs) (k : z <+: ds ++ [quote]) : z.length ≤ m := by
  induction ds generalizing m xs z with
  | nil => simp at longer
  | cons d ds ih =>
    obtain ⟨digit, rest⟩ := digits_cons.mp h
    cases z with
    | nil => simp
    | cons b z =>
      obtain ⟨rfl, tail⟩ := List.cons_prefix_cons.mp k
      cases text with
      | close =>
        have eq := (List.cons_prefix_cons.mp l).1
        rw [eq] at digit
        simp [Escapes.Hex] at digit
      | @more _ piece xs room char body =>
        have pre : [b] <+: piece := by
          obtain ⟨f, more, rfl, _⟩ := Characters.starts char
          exact List.singleton_prefix_cons_iff.mpr (List.cons_prefix_cons.mp l).1
        have eq := Characters.prefix_free (hex_char digit) char pre
        subst piece
        cases m with
        | zero => exact (room rfl).elim
        | succ m =>
          exact Nat.succ_le_succ (ih rest (Nat.lt_of_succ_lt_succ longer)
            body (List.cons_prefix_cons.mp l).2 tail)

theorem short_bound {m n : Nat} (lt : m < n) {a b z : Bytes}
    (left : StringOf m a) (right : Hex n b) (l : z <+: a) (k : z <+: b) :
    z.length ≤ m + 1 := by
  obtain ⟨ds, digits, rfl, rfl⟩ := right
  cases z with
  | nil => simp
  | cons h z =>
    cases a with
    | nil => cases left
    | cons _ _ => exact Nat.succ_le_succ (short digits lt left.2
        (List.cons_prefix_cons.mp l).2 (List.cons_prefix_cons.mp k).2)

/-- info: 'Anna.Quoted.short_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms short_bound

private def hexZeros (n : Nat) : Bytes := List.replicate n 48#u8

private theorem zeros_hex (n : Nat) : Hex n (wrap (hexZeros n)) := by
  refine ⟨hexZeros n, ?_, by simp [hexZeros], rfl⟩
  intro d h
  have eq := (List.mem_replicate.mp h).2
  subst d
  simp [Escapes.Hex]

private theorem zeros_pre {m n : Nat} (le : m ≤ n) :
    quote :: hexZeros m <+: wrap (hexZeros n) := by
  have pre : hexZeros m <+: hexZeros n := by
    refine ⟨hexZeros (n - m), ?_⟩
    rw [hexZeros, hexZeros, hexZeros, ← List.replicate_add, Nat.add_sub_of_le le]
  exact List.cons_prefix_cons.mpr ⟨rfl, pre.trans (List.prefix_append _ _)⟩

theorem hex_length {n : Nat} {xs : Bytes} (h : Hex n xs) : xs.length = n + 2 := by
  obtain ⟨ds, _, rfl, rfl⟩ := h
  simp [wrap]

/-- info: 'Anna.Quoted.hex_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hex_length

private theorem short_exact {m n : Nat} (lt : m < n) {language : Bytes → Prop}
    (subset : ∀ a, language a → StringOf m a) (witness : language (wrap (hexZeros m))) :
    Exact (both language (Hex n)) (.different (m + 1)) := by
  apply Exact.different
  · exact fun pair => short_bound lt (subset _ pair.1) pair.2
  · exact ⟨_, _, quote :: hexZeros m, ⟨witness, zeros_hex n⟩,
      zeros_pre le_rfl, zeros_pre lt.le, by simp [hexZeros]⟩
  · intro a pair
    have le := short_bound lt (subset _ pair.1) pair.2 (List.prefix_refl _) (List.prefix_refl _)
    rw [hex_length pair.2] at le
    omega

private theorem equal_hex {n : Nat} {language : Bytes → Prop}
    (witness : language (wrap (hexZeros n))) :
    Exact (both language (Hex n)) (.same (n + 2)) := by
  apply Exact.same
  · exact fun pair _ pre => pre.length_le.trans (hex_length pair.2).le
  · exact ⟨_, ⟨witness, zeros_hex n⟩, hex_length (zeros_hex n)⟩

private theorem as_text {n : Nat} (a : Bytes) (h : Hex n a) : StringOf n a := by
  obtain ⟨_, ds, rfl, rfl⟩ := h
  exact hex_string ds le_rfl

theorem hexes (m n : Std.Usize) :
    ∃ c, Common.hexes m n = ok c ∧ Implements (both (Hex m.val) (Hex n.val)) c := by
  by_cases eq : m = n
  · subst n
    obtain ⟨c, run, stores⟩ := equal_exact (add (sat_val m).symm sat_two)
    exact ⟨c, by simp [Common.hexes, lift, run], _, stores, equal_hex (zeros_hex _)⟩
  obtain ⟨k, count, kv⟩ := min_exact m n
  obtain ⟨c, run, stores⟩ := diverge_exact (add kv sat_one)
  refine ⟨c, by simp only [Common.hexes, if_neg eq, count, lift, bind_tc_ok, run], _, stores, ?_⟩
  rcases lt_or_gt_of_ne (mt (UScalar.eq_equiv _ _).mpr eq) with lt | lt
  · rw [min_eq_left lt.le]
    exact short_exact lt as_text (zeros_hex _)
  · rw [min_eq_right lt.le]
    exact (short_exact lt as_text (zeros_hex _)).symm.congr fun _ _ => and_comm

/-- info: 'Anna.Quoted.hexes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hexes

theorem text_hex (m n : Std.Usize) :
    ∃ c, Common.text_hex m n = ok c ∧ Implements (both (StringOf m.val) (Hex n.val)) c := by
  simp only [Common.text_hex, ge_iff_le, UScalar.le_equiv]
  by_cases le : n.val ≤ m.val
  · obtain ⟨c, run, stores⟩ := equal_exact (add (sat_val n).symm sat_two)
    refine ⟨c, by simp [le, lift, run], _, stores, equal_hex ?_⟩
    obtain ⟨ds, h, len, eq⟩ := zeros_hex n.val
    rw [← eq]
    exact hex_string h (len.trans_le le)
  · obtain ⟨c, run, stores⟩ := diverge_exact (add (sat_val m).symm sat_one)
    have lt := Nat.lt_of_not_ge le
    exact ⟨c, by simp [le, lift, run], _, stores,
      short_exact lt (fun _ h => h) (as_text _ (zeros_hex _))⟩

/-- info: 'Anna.Quoted.text_hex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms text_hex

end Anna.Quoted

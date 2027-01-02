import Anna.Characters

/-! Quoted compact strings. A bound counts Unicode characters, including escapes. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open core.result.Result.Insts
open anna.json anna.prefix Anna.Paths Anna.Search Anna.Characters

namespace Anna.Strings

/-- No limit for the object grammar. A text shape has a finite limit. -/
inductive Body : Option Nat → Language
  | close {cap : Option Nat} : Body cap [34#u8]
  | more {cap : Option Nat} {x xs : Bytes} :
      cap ≠ some 0 → Character x → Body (cap.map Nat.pred) xs → Body cap (x ++ xs)

def Quoted (cap : Option Nat) : Language
  | [] => False
  | b :: xs => b = 34#u8 ∧ Body cap xs

private theorem chars_free : Free Character := fun _ _ => Characters.prefix_free

private theorem not_close {x : Bytes} (a : Character x) (xs : Bytes) :
    ¬ [34#u8] <+: x ++ xs ∧ ¬ x ++ xs <+: [34#u8] := by
  obtain ⟨b, ys, rfl, ne⟩ := starts a
  simp [ne, Ne.symm ne]

private theorem body_free {cap : Option Nat} : Free (Body cap) := by
  intro x y h g pre
  induction h generalizing y with
  | close =>
    cases g with
    | close => rfl
    | more _ c _ => exact False.elim ((not_close c _).1 pre)
  | more room c h ih =>
    cases g with
    | close => exact False.elim ((not_close c _).2 pre)
    | more _ d g =>
      obtain ⟨rfl, p⟩ := split_left chars_free c d pre
      rw [ih _ g p]

theorem prefix_free (cap : Option Nat) : Free (Quoted cap) := by
  intro x y a b p
  cases x with
  | nil => cases a
  | cons h xs =>
    cases y with
    | nil => cases b
    | cons k ys =>
      obtain ⟨rfl, pre⟩ := List.cons_prefix_cons.mp p
      rw [body_free _ _ a.2 b.2 pre]

/-- info: 'Anna.Strings.prefix_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_free

private theorem advance {cap : Option Nat} {x : Bytes} (room : cap ≠ some 0)
    (c : Character x) (xs : Bytes) : Body cap (x ++ xs) ↔ Body (cap.map Nat.pred) xs := by
  refine ⟨?_, .more room c⟩
  intro h
  generalize eq : x ++ xs = ys at h
  cases h with
  | close => exact False.elim ((not_close c xs).2 (by rw [eq]))
  | more _ d g =>
    obtain ⟨rfl, _⟩ := split_left chars_free c d (by rw [eq] : x ++ xs <+: _)
    exact List.append_cancel_left eq ▸ g

private theorem invalid {cap : Option Nat} {b : Std.U8} {xs : Bytes} (ne : b ≠ 34#u8)
    (bad : cap = some 0 ∨ Reads Character (b :: xs) (.Err .Foreign)) :
    Reads (Body cap) (b :: xs) (.Err .Foreign) := by
  constructor
  · rintro ⟨_, word, p⟩
    cases word with
    | close => exact ne (List.cons_prefix_cons.mp p).1
    | @more _ x ys room h _ =>
      have no := bad.resolve_left room
      rcases comparable p (show x <+: x ++ ys from ⟨ys, rfl⟩) with q | q
      · exact no.1 ⟨_, h, q⟩
      · exact no.2 ⟨_, h, q⟩
  · rintro ⟨_, word, p⟩
    cases word with
    | close => exact ne (List.cons_prefix_cons.mp p).1.symm
    | @more _ x ys room h _ =>
      exact (bad.resolve_left room).2 ⟨_, h, (show x <+: x ++ ys from ⟨ys, rfl⟩).trans p⟩

private theorem incomplete {cap : Option Nat} {xs : Bytes} (room : cap ≠ some 0)
    (h : Strict Character xs) : Strict (Body cap) xs := by
  obtain ⟨x, good, p, lt⟩ := h
  exact ⟨_, .more room good .close, p.trans ⟨[34#u8], rfl⟩, by simp; omega⟩

private def At (w : Language) (input : Bytes) (i : Nat) (cap : Option Nat) :=
  ∀ xs, w (input.take i ++ xs) ↔ Body cap xs

private theorem more_at {w : Language} {input x : Bytes} {i : Nat} {cap : Option Nat}
    (at_ : At w input i cap) (room : cap ≠ some 0) (c : Character x)
    (pre : x <+: input.drop i) : At w input (i + x.length) (cap.map Nat.pred) := by
  intro xs
  have eq := List.prefix_iff_eq_take.mp pre
  rw [List.take_add, ← eq, List.append_assoc, at_, advance room c]

private theorem reject {w : Language} {input : Bytes} {i : Nat} {cap : Option Nat}
    (free : Free w) (at_ : At w input i cap)
    (bad : Reads (Body cap) (input.drop i) (.Err .Foreign)) :
    Reads w input (.Err .Foreign) := by
  have live := (at_ _).mpr Body.close
  have split := List.take_append_drop i input
  constructor
  · rintro ⟨_, good, ys, rfl⟩
    rw [← split, List.append_assoc, at_] at good
    exact bad.1 ⟨_, good, ⟨ys, rfl⟩⟩
  · rintro ⟨xs, good, p⟩
    rcases comparable p (List.take_prefix i input) with h | h
    · have eq := free _ _ good live (h.trans ⟨[34#u8], rfl⟩)
      have := h.length_le
      rw [eq, List.length_append, List.length_singleton] at this
      omega
    · obtain ⟨ys, rfl⟩ := h
      obtain ⟨zs, q⟩ := p
      rw [List.append_assoc] at q
      exact bad.2 ⟨_, (at_ ys).mp good, ⟨zs, List.append_cancel_left (q.trans split.symm)⟩⟩

private theorem cut {w : Language} {input : Bytes} {i : Nat} {cap : Option Nat}
    (at_ : At w input i cap) (partial_ : Strict (Body cap) (input.drop i)) :
    Reads w input (.Err .Cut) := by
  obtain ⟨ys, good, p, lt⟩ := partial_
  refine ⟨_, (at_ ys).mpr good, ?_, ?_⟩
  · simpa using append_left (input.take i) p
  · simp at lt ⊢; omega

private def Fits (cap : Option Nat) (most n : Nat) :=
  cap = some most ∨ (cap = none ∧ n ≤ most)

private theorem tick {cap : Option Nat} {most remaining width : Nat}
    (bound : Fits cap most remaining) (pos : 0 < most) (len : 0 < width) :
    cap ≠ some 0 ∧ Fits (cap.map Nat.pred) (most - 1) (remaining - width) := by
  rcases bound with rfl | ⟨rfl, le⟩
  · exact ⟨by simp [pos.ne'], .inl rfl⟩
  · exact ⟨by simp, .inr ⟨rfl, by omega⟩⟩

private theorem scan (input : Slice Std.U8) (most i : Std.Usize) (w : Language) (free : Free w)
    (bound : i.val ≤ input.val.length) (cap : Option Nat) (at_ : At w input.val i.val cap)
    (fit : Fits cap most.val (input.val.length - i.val)) :
    ∃ r, after_string_loop input most i = ok r ∧ Reads w input.val r := by
  let inv := fun st : Std.Usize × Std.Usize =>
    st.2.val ≤ input.val.length ∧ ∃ k, At w input.val st.2.val k ∧
      Fits k st.1.val (input.val.length - st.2.val)
  suffices run : after_string_loop input most i ⦃ r => Reads w input.val r ⦄
      from spec_imp_exists run
  unfold after_string_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun st => input.val.length - st.2.val)
  · rintro ⟨n, j⟩ ⟨le, k, seen, fits⟩
    change j.val ≤ input.val.length at le
    change At w input.val j.val k at seen
    change Fits k n.val (input.val.length - j.val) at fits
    simp only [after_string_loop.body]
    by_cases more : j < input.len
    · have lt : j.val < input.val.length := by simpa using more
      obtain ⟨b, read, val⟩ := spec_imp_exists (input.index_usize_spec j lt)
      have head := List.drop_eq_getElem_cons lt
      rw [← val] at head
      simp only [more, ite_true, read, bind_tc_ok]
      by_cases quote : b = 34#u8
      · obtain ⟨p, inc, pv⟩ := spec_imp_exists
          (UScalar.add_spec (x := j) (y := 1#usize) (by scalar_tac))
        simp only [quote, ite_true, inc, bind_tc_ok, spec_ok]
        have okWord := (seen _).mpr Body.close
        rw [← quote, val, ← List.take_succ_eq_append_getElem lt] at okWord
        exact ⟨_, okWord, List.take_prefix _ _, by simp [pv, Nat.min_eq_left lt]⟩
      simp only [quote, ite_false]
      by_cases full : n = 0#usize
      · have no : k = some 0 := by
          rcases fits with h | ⟨_, h⟩
          · simpa [full] using h
          · simp [full] at h; omega
        simp only [full, ite_true, spec_ok]
        apply reject free seen
        rw [head]
        exact invalid quote (.inl no)
      have pos : 0 < n.val := by simp [UScalar.eq_equiv] at full; omega
      have room := (tick fits pos (show 0 < 1 by decide)).1
      obtain ⟨sub, slice, rest⟩ := remaining input j le
      obtain ⟨r, call, result⟩ := character_exact sub
      rw [rest] at result
      simp only [full, ite_false, slice, bind_tc_ok, call]
      cases r with
      | Err e =>
        simp only [CoreOpsTry.branch, bind_tc_ok, spec_ok,
          CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
        cases e with
        | Cut => exact cut seen (incomplete room result)
        | Foreign =>
          apply reject free seen
          rw [head] at result ⊢
          exact invalid quote (.inr result)
      | Ok m =>
        obtain ⟨x, good, pre, size⟩ := result
        have nonzero : 0 < x.length := by
          obtain ⟨b, tail, rfl, _⟩ := starts good
          simp
        have len := pre.length_le
        rw [List.length_drop] at len
        have safe : j.val + m.val ≤ input.val.length := by omega
        obtain ⟨p, inc, pv⟩ := spec_imp_exists
          (UScalar.add_spec (x := j) (y := m) (by scalar_tac))
        obtain ⟨q, sub, qv, _⟩ := spec_imp_exists
          (UScalar.sub_spec (x := n) (y := 1#usize) pos)
        have dec : q.val = n.val - 1 := by simpa using qv
        simp only [CoreOpsTry.branch, inc, sub, bind_tc_ok, spec_ok]
        refine ⟨⟨by change p.val ≤ input.val.length; omega, k.map Nat.pred, ?_, ?_⟩, by omega⟩
        · change At w input.val p.val _
          rw [pv, ← size]
          exact more_at seen room good pre
        · change Fits _ q.val (input.val.length - p.val)
          rw [dec, pv, ← size, ← Nat.sub_sub]
          exact (tick fits pos nonzero).2
    · have last : input.val.length ≤ j.val := by simpa using more
      simp only [more, ite_false, spec_ok]
      apply cut seen
      rw [List.drop_eq_nil_of_le last]
      exact ⟨_, .close, List.nil_prefix, by simp⟩
  · exact ⟨bound, cap, at_, fit⟩

/-- The input length suffices as an unlimited character budget, since
    even the first byte of an unfinished character consumes one slot. -/
theorem after_string_exact (input : Slice Std.U8) (most : Std.Usize) (cap : Option Nat)
    (limit : cap = some most.val ∨ cap = none ∧ input.val.length ≤ most.val) :
    ∃ r, after_string input most = ok r ∧ Reads (Quoted cap) input.val r := by
  simp only [after_string, core.slice.Slice.is_empty, bind_tc_ok, decide_eq_true_eq]
  cases eq : input.val with
  | nil =>
    have empty : input.length = 0 := by simp [Slice.length, eq]
    simp only [empty, ite_true]
    exact ⟨_, rfl, [34#u8, 34#u8], ⟨rfl, .close⟩, List.nil_prefix, by simp⟩
  | cons b xs =>
    have ne : input.length ≠ 0 := by simp [Slice.length, eq]
    have pos : 0 < input.val.length := by simp [eq]
    obtain ⟨a, read, val⟩ := spec_imp_exists (input.index_usize_spec 0#usize pos)
    have same : a = b := by simp [val, eq]
    rw [same] at read
    simp only [ne, ite_false, read, bind_tc_ok, bne_iff_ne]
    by_cases quote : b = 34#u8
    · simp only [quote, ne_eq, not_true_eq_false, ite_false]
      have init : At (Quoted cap) input.val 1 cap := by
        intro ys
        simp [eq, quote, Quoted]
      have bound : Fits cap most.val (input.val.length - 1) := by
        rcases limit with h | ⟨h, le⟩
        · exact .inl h
        · exact .inr ⟨h, by omega⟩
      rw [← quote, ← eq]
      exact scan input most 1#usize _ (prefix_free cap) pos cap init bound
    simp only [if_pos quote]
    refine ⟨_, rfl, ?_, ?_⟩
    · rintro ⟨(_ | ⟨h, ys⟩), good, p⟩
      · cases good
      exact quote ((List.cons_prefix_cons.mp p).1.trans good.1)
    · rintro ⟨(_ | ⟨h, ys⟩), good, p⟩
      · cases good
      exact quote ((List.cons_prefix_cons.mp p).1.symm.trans good.1)

/-- info: 'Anna.Strings.after_string_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms after_string_exact

end Anna.Strings
